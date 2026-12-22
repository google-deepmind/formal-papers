module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic

/-!
# Picard and Weakly Picard Operators

This module develops the general theory of Picard operators, weakly Picard operators, and
orbitally continuous self-maps on topological and metric spaces (Rus 1979, 2001, 2002;
Wang–Zhou–Medved 2012), verified under standard Lean axioms.

## Main declarations

- `Metric.IsPicardOperator`, `Metric.IsWeaklyPicardOperator`, `Metric.weaklyPicardLimit`,
  `Metric.IsOrbitallyContinuous`: core predicates, the asymptotic retraction `T^∞`, and orbital
  continuity.
- `Metric.isPicardOperator_of_contractingWith`, `Metric.isWeaklyPicardOperator_of_contractingWith`:
  Banach contractions on nonempty complete metric spaces are Picard operators.
- `Metric.isWeaklyPicardOperator_iff_exists_partition`,
  `Metric.isWeaklyPicardOperator_iff_exists_setPartition`: Rus's partition characterization of
  weakly Picard operators on Hausdorff spaces into `T`-invariant Picard fibers.
- `Metric.dist_fixedPoint_le_of_contractingWith`,
  `Metric.dist_fixedPoint_le_of_contractingWith_complete`: data dependence for fixed points of
  contractions.
- `Metric.isWeaklyPicardOperator_of_dist_iterate_two_le`,
  `Metric.dist_weaklyPicardLimit_le_of_dist_iterate_two_le`,
  `Metric.hausdorffEDist_fixedPoints_le_of_dist_iterate_two_le`,
  `Metric.hausdorffDist_fixedPoints_le_of_dist_iterate_two_le`: graphic contractions are weakly
  Picard with quantitative retraction estimates and Pompeiu–Hausdorff data dependence.
- `Metric.isPicardOperator_half_real`, `Metric.isWeaklyPicardOperator_id_real`,
  `Metric.not_isPicardOperator_id_real`,
  `Metric.not_isWeaklyPicardOperator_discontinuous_graphic_contraction`: sharpness and
  separating witnesses.

## References

* Sagar T. Sutar, Kishor D. Kucche, *Implicit Fractional Differential Equations in Banach Spaces
  via Picard and Weakly Picard Operator Theory*, arXiv:2007.09139 (2020) (source licensed under
  CC BY 4.0).
-/

public section

universe u

namespace Metric

open Filter Function Set
open scoped Topology NNReal

/-! ### Core definitions: Picard, weakly Picard, asymptotic retraction, orbital continuity -/

/-- A self-map `T : X → X` on a topological space is a *Picard operator* if it has a unique
fixed point `x` and every Picard orbit `n ↦ T^[n] x₀` converges to `x`. -/
@[expose]
def IsPicardOperator {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  ∃ x : X, Function.fixedPoints T = {x} ∧
    ∀ x₀ : X, Filter.Tendsto (fun n ↦ T^[n] x₀) Filter.atTop (𝓝 x)

/-- Definitional equation for `IsPicardOperator`. -/
theorem isPicardOperator_def {X : Type*} [TopologicalSpace X] :
    (IsPicardOperator (X := X)) = fun T ↦
      ∃ x : X, Function.fixedPoints T = {x} ∧
        ∀ x₀ : X, Filter.Tendsto (fun n ↦ T^[n] x₀) Filter.atTop (𝓝 x) := by
  rfl

/-- Unfolding characterization of `IsPicardOperator T`. -/
theorem isPicardOperator_iff {X : Type*} [TopologicalSpace X] {T : X → X} :
    IsPicardOperator T ↔
      ∃ x : X, Function.fixedPoints T = {x} ∧
        ∀ x₀ : X, Filter.Tendsto (fun n ↦ T^[n] x₀) Filter.atTop (𝓝 x) :=
  Iff.rfl

/-- A Picard operator has a unique fixed point. -/
theorem IsPicardOperator.exists_unique_fixedPoint {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsPicardOperator T) : ∃! x : X, Function.IsFixedPt T x := by
  rcases hT with ⟨x, hfix, -⟩
  refine ⟨x, ?_, fun y hy ↦ ?_⟩
  · change x ∈ Function.fixedPoints T
    rw [hfix]
    exact Set.mem_singleton x
  · have hy' : y ∈ Function.fixedPoints T := hy
    rw [hfix] at hy'
    exact Set.mem_singleton_iff.mp hy'

/-- The unique fixed point of a Picard operator. -/
@[expose]
noncomputable def IsPicardOperator.fixedPoint {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsPicardOperator T) : X :=
  hT.exists_unique_fixedPoint.choose

/-- The set of fixed points of a Picard operator is the singleton `{hT.fixedPoint}`. -/
theorem IsPicardOperator.fixedPoints_eq_singleton {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsPicardOperator T) : Function.fixedPoints T = {hT.fixedPoint} := by
  ext y
  exact ⟨fun hy ↦ hT.exists_unique_fixedPoint.choose_spec.2 y hy,
    fun hy ↦ hy ▸ hT.exists_unique_fixedPoint.choose_spec.1⟩

/-- `hT.fixedPoint` is a fixed point of `T`. -/
theorem IsPicardOperator.isFixedPt_fixedPoint {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsPicardOperator T) : Function.IsFixedPt T hT.fixedPoint :=
  hT.exists_unique_fixedPoint.choose_spec.1

/-- Any fixed point of a Picard operator equals `hT.fixedPoint`. -/
theorem IsPicardOperator.eq_fixedPoint_of_isFixedPt {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsPicardOperator T) {y : X} (hy : Function.IsFixedPt T y) : y = hT.fixedPoint :=
  hT.exists_unique_fixedPoint.choose_spec.2 y hy

/-- Every Picard orbit of a Picard operator converges to `hT.fixedPoint`. -/
theorem IsPicardOperator.tendsto_iterate {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsPicardOperator T) (x₀ : X) :
    Filter.Tendsto (fun n ↦ T^[n] x₀) Filter.atTop (𝓝 hT.fixedPoint) := by
  have hT' := hT
  rcases hT' with ⟨x, hfix, htend⟩
  have hx : x = hT.fixedPoint := by
    apply hT.eq_fixedPoint_of_isFixedPt
    change x ∈ Function.fixedPoints T
    rw [hfix]
    exact Set.mem_singleton x
  simpa only [hx] using htend x₀

/-- A self-map `T : X → X` on a topological space is a *weakly Picard operator* if every Picard
orbit `n ↦ T^[n] x₀` converges to a fixed point of `T` (which may depend on `x₀`). -/
def IsWeaklyPicardOperator {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  ∀ x₀ : X, ∃ x : X, Function.IsFixedPt T x ∧
    Filter.Tendsto (fun n ↦ T^[n] x₀) Filter.atTop (𝓝 x)

/-- Definitional equation for `IsWeaklyPicardOperator`. -/
theorem isWeaklyPicardOperator_def {X : Type*} [TopologicalSpace X] :
    (IsWeaklyPicardOperator (X := X)) = fun T ↦
      ∀ x₀ : X, ∃ x : X, Function.IsFixedPt T x ∧
        Filter.Tendsto (fun n ↦ T^[n] x₀) Filter.atTop (𝓝 x) := by
  rfl

/-- Unfolding characterization of `IsWeaklyPicardOperator T`. -/
theorem isWeaklyPicardOperator_iff {X : Type*} [TopologicalSpace X] {T : X → X} :
    IsWeaklyPicardOperator T ↔
      ∀ x₀ : X, ∃ x : X, Function.IsFixedPt T x ∧
        Filter.Tendsto (fun n ↦ T^[n] x₀) Filter.atTop (𝓝 x) :=
  Iff.rfl

/-- Every Picard operator is a weakly Picard operator. -/
theorem IsPicardOperator.isWeaklyPicardOperator {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsPicardOperator T) : IsWeaklyPicardOperator T :=
  fun x₀ ↦ ⟨hT.fixedPoint, hT.isFixedPt_fixedPoint, hT.tendsto_iterate x₀⟩

/-- The asymptotic retraction `T^∞(x) := lim_{n → ∞} T^[n] x` associated with a self-map `T`. -/
noncomputable def weaklyPicardLimit {X : Type*} [TopologicalSpace X] (T : X → X) (x : X) : X :=
  have : Nonempty X := ⟨x⟩
  limUnder Filter.atTop (fun n ↦ T^[n] x)

/-- Definitional equation for `weaklyPicardLimit` on a nonempty topological space. -/
theorem weaklyPicardLimit_def {X : Type*} [TopologicalSpace X] [Nonempty X] (T : X → X) :
    weaklyPicardLimit T = fun x ↦ limUnder Filter.atTop (fun n ↦ T^[n] x) := by
  ext x
  simp only [weaklyPicardLimit]

/-- Pointwise evaluation formula for `weaklyPicardLimit` on a nonempty topological space. -/
@[simp]
theorem weaklyPicardLimit_apply {X : Type*} [TopologicalSpace X] [Nonempty X]
    (T : X → X) (x : X) :
    weaklyPicardLimit T x = limUnder Filter.atTop (fun n ↦ T^[n] x) := by
  simp only [weaklyPicardLimit]

/-- On a Hausdorff space, every Picard orbit of a weakly Picard operator converges to
`weaklyPicardLimit T x`. -/
theorem IsWeaklyPicardOperator.tendsto_iterate_weaklyPicardLimit {X : Type*} [TopologicalSpace X]
    [T2Space X] {T : X → X} (hT : IsWeaklyPicardOperator T) (x : X) :
    Filter.Tendsto (fun n ↦ T^[n] x) Filter.atTop (𝓝 (weaklyPicardLimit T x)) := by
  have : Nonempty X := ⟨x⟩
  rcases hT x with ⟨y, -, hy⟩
  rw [weaklyPicardLimit_apply, hy.limUnder_eq]
  exact hy

/-- On a Hausdorff space, `weaklyPicardLimit T x` is a fixed point of `T` whenever `T` is weakly
Picard. -/
theorem IsWeaklyPicardOperator.isFixedPt_weaklyPicardLimit {X : Type*} [TopologicalSpace X]
    [T2Space X] {T : X → X} (hT : IsWeaklyPicardOperator T) (x : X) :
    Function.IsFixedPt T (weaklyPicardLimit T x) := by
  have : Nonempty X := ⟨x⟩
  rcases hT x with ⟨y, hyfix, hy⟩
  rw [weaklyPicardLimit_apply, hy.limUnder_eq]
  exact hyfix

/-- On a Hausdorff space, if the Picard orbit of `x` converges to `y`, then
`weaklyPicardLimit T x = y`. -/
theorem IsWeaklyPicardOperator.weaklyPicardLimit_eq_of_tendsto {X : Type*} [TopologicalSpace X]
    [T2Space X] {T : X → X} (_hT : IsWeaklyPicardOperator T) {x y : X}
    (hy : Filter.Tendsto (fun n ↦ T^[n] x) Filter.atTop (𝓝 y)) :
    weaklyPicardLimit T x = y := by
  have : Nonempty X := ⟨x⟩
  rw [weaklyPicardLimit_apply, hy.limUnder_eq]

/-- On a Hausdorff space, `weaklyPicardLimit T` fixes every fixed point of a weakly Picard
operator `T`. -/
theorem IsWeaklyPicardOperator.weaklyPicardLimit_of_isFixedPt {X : Type*} [TopologicalSpace X]
    [T2Space X] {T : X → X} (hT : IsWeaklyPicardOperator T) {x : X}
    (hx : Function.IsFixedPt T x) : weaklyPicardLimit T x = x := by
  apply hT.weaklyPicardLimit_eq_of_tendsto
  have hconst : (fun n ↦ T^[n] x) = fun _ ↦ x := funext fun n ↦ hx.iterate n
  rw [hconst]
  exact tendsto_const_nhds

/-- On a Hausdorff space, `weaklyPicardLimit T` is `T`-invariant: `T^∞(T x) = T^∞(x)`. -/
theorem IsWeaklyPicardOperator.weaklyPicardLimit_apply_self {X : Type*} [TopologicalSpace X]
    [T2Space X] {T : X → X} (hT : IsWeaklyPicardOperator T) (x : X) :
    weaklyPicardLimit T (T x) = weaklyPicardLimit T x := by
  apply hT.weaklyPicardLimit_eq_of_tendsto
  have hshift : (fun n ↦ T^[n] (T x)) = fun n ↦ T^[n + 1] x :=
    funext fun n ↦ (Function.iterate_succ_apply T n x).symm
  rw [hshift]
  exact (tendsto_add_atTop_iff_nat 1).2 (hT.tendsto_iterate_weaklyPicardLimit x)

/-- On a Hausdorff space, `weaklyPicardLimit T` is idempotent: `T^∞(T^∞(x)) = T^∞(x)`. -/
theorem IsWeaklyPicardOperator.weaklyPicardLimit_idem {X : Type*} [TopologicalSpace X]
    [T2Space X] {T : X → X} (hT : IsWeaklyPicardOperator T) (x : X) :
    weaklyPicardLimit T (weaklyPicardLimit T x) = weaklyPicardLimit T x :=
  hT.weaklyPicardLimit_of_isFixedPt (hT.isFixedPt_weaklyPicardLimit x)

/-- On a Hausdorff space, the range of `weaklyPicardLimit T` equals `Function.fixedPoints T`. -/
theorem IsWeaklyPicardOperator.range_weaklyPicardLimit {X : Type*} [TopologicalSpace X]
    [T2Space X] {T : X → X} (hT : IsWeaklyPicardOperator T) :
    Set.range (weaklyPicardLimit T) = Function.fixedPoints T := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact hT.isFixedPt_weaklyPicardLimit x
  · intro hy
    exact ⟨y, hT.weaklyPicardLimit_of_isFixedPt hy⟩

/-- On a Hausdorff space, `weaklyPicardLimit T x` coincides with `hT.fixedPoint` for a Picard
operator `T`. -/
theorem IsPicardOperator.weaklyPicardLimit_eq_fixedPoint {X : Type*} [TopologicalSpace X]
    [T2Space X] {T : X → X} (hT : IsPicardOperator T) (x : X) :
    weaklyPicardLimit T x = hT.fixedPoint :=
  hT.isWeaklyPicardOperator.weaklyPicardLimit_eq_of_tendsto (hT.tendsto_iterate x)

/-- A self-map `T : X → X` on a topological space is *orbitally continuous* if whenever a
subsequence `k ↦ T^[φ k] x` of a Picard orbit converges to `y`, the shifted sequence
`k ↦ T (T^[φ k] x)` converges to `T y`. -/
def IsOrbitallyContinuous {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  ∀ (x y : X) (φ : ℕ → ℕ), StrictMono φ →
    Filter.Tendsto (fun k ↦ T^[φ k] x) Filter.atTop (𝓝 y) →
    Filter.Tendsto (fun k ↦ T (T^[φ k] x)) Filter.atTop (𝓝 (T y))

/-- Definitional equation for `IsOrbitallyContinuous`. -/
theorem isOrbitallyContinuous_def {X : Type*} [TopologicalSpace X] :
    (IsOrbitallyContinuous (X := X)) = fun T ↦
      ∀ (x y : X) (φ : ℕ → ℕ), StrictMono φ →
        Filter.Tendsto (fun k ↦ T^[φ k] x) Filter.atTop (𝓝 y) →
        Filter.Tendsto (fun k ↦ T (T^[φ k] x)) Filter.atTop (𝓝 (T y)) := by
  rfl

/-- Unfolding characterization of `IsOrbitallyContinuous T`. -/
theorem isOrbitallyContinuous_iff {X : Type*} [TopologicalSpace X] {T : X → X} :
    IsOrbitallyContinuous T ↔
      ∀ (x y : X) (φ : ℕ → ℕ), StrictMono φ →
        Filter.Tendsto (fun k ↦ T^[φ k] x) Filter.atTop (𝓝 y) →
        Filter.Tendsto (fun k ↦ T (T^[φ k] x)) Filter.atTop (𝓝 (T y)) :=
  Iff.rfl

/-- Every continuous self-map is orbitally continuous. -/
theorem IsOrbitallyContinuous.of_continuous {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : Continuous T) : IsOrbitallyContinuous T :=
  fun _ y _ _ hconv ↦ (hT.tendsto y).comp hconv

/-- On a Hausdorff space, the limit of a convergent Picard orbit of an orbitally continuous
self-map is a fixed point. -/
theorem IsOrbitallyContinuous.isFixedPt_of_tendsto_iterate {X : Type*} [TopologicalSpace X]
    [T2Space X] {T : X → X} (hT : IsOrbitallyContinuous T) {x y : X}
    (hconv : Filter.Tendsto (fun n ↦ T^[n] x) Filter.atTop (𝓝 y)) :
    Function.IsFixedPt T y := by
  have h1 : Filter.Tendsto (fun n ↦ T (T^[n] x)) Filter.atTop (𝓝 (T y)) :=
    hT x y id strictMono_id hconv
  have h2 : Filter.Tendsto (fun n ↦ T (T^[n] x)) Filter.atTop (𝓝 y) := by
    have hshift : (fun n ↦ T (T^[n] x)) = fun n ↦ T^[n + 1] x :=
      funext fun n ↦ (Function.iterate_succ_apply' T n x).symm
    rw [hshift]
    exact (tendsto_add_atTop_iff_nat 1).2 hconv
  exact tendsto_nhds_unique h1 h2

/-! ### Banach contractions are Picard operators -/

/-- Every Banach contraction on a nonempty complete metric space is a Picard operator. -/
theorem isPicardOperator_of_contractingWith {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {K : ℝ≥0} {T : X → X} (hT : ContractingWith K T) : IsPicardOperator T := by
  refine ⟨hT.fixedPoint T, ?_, fun x₀ ↦ hT.tendsto_iterate_fixedPoint x₀⟩
  ext y
  exact ⟨fun hy ↦ hT.fixedPoint_unique hy, fun hy ↦ hy ▸ hT.fixedPoint_isFixedPt⟩

/-- Every Banach contraction on a nonempty complete metric space is a weakly Picard operator. -/
theorem isWeaklyPicardOperator_of_contractingWith {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {K : ℝ≥0} {T : X → X} (hT : ContractingWith K T) : IsWeaklyPicardOperator T :=
  (isPicardOperator_of_contractingWith hT).isWeaklyPicardOperator

/-! ### Rus's partition characterization of weakly Picard operators -/

private theorem iterate_restrict_val {X : Type*} {T : X → X} {S : Set X}
    (hS : Set.MapsTo T S S) (n : ℕ) (x : S) :
    (((hS.restrict T S S)^[n]) x : X) = T^[n] (x : X) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (hS.restrict T S S x)

/-- Sufficient covering criterion: if `X` is covered by `T`-invariant subsets on each of which
`T` restricts to a Picard operator, then `T` is weakly Picard. -/
theorem isWeaklyPicardOperator_of_exists_cover {X : Type*} [TopologicalSpace X] {T : X → X}
    {Λ : Type*} (P : Λ → Set X) (hcov : (⋃ i, P i) = Set.univ)
    (hinv : ∀ i, Set.MapsTo T (P i) (P i))
    (hpic : ∀ i, IsPicardOperator ((hinv i).restrict T (P i) (P i))) :
    IsWeaklyPicardOperator T := by
  intro x₀
  have hx₀ : x₀ ∈ ⋃ i, P i := hcov.symm ▸ Set.mem_univ x₀
  rcases Set.mem_iUnion.mp hx₀ with ⟨i, hxi⟩
  let f : P i → P i := (hinv i).restrict T (P i) (P i)
  have hf : IsPicardOperator f := hpic i
  refine ⟨(hf.fixedPoint : X), ?_, ?_⟩
  · exact congrArg Subtype.val hf.isFixedPt_fixedPoint
  · have hval : (fun n ↦ T^[n] x₀) = fun n ↦ ((f^[n] ⟨x₀, hxi⟩ : P i) : X) :=
      funext fun n ↦ (iterate_restrict_val (hinv i) n ⟨x₀, hxi⟩).symm
    rw [hval]
    exact (continuous_subtypeVal.tendsto hf.fixedPoint).comp (hf.tendsto_iterate ⟨x₀, hxi⟩)

/-- **Rus's Partition Characterization Theorem**: on a Hausdorff space, `T : X → X` is a weakly
Picard operator if and only if `X` admits a partition into nonempty pairwise disjoint
`T`-invariant subsets on each of which `T` restricts to a Picard operator. -/
theorem isWeaklyPicardOperator_iff_exists_partition {X : Type u} [TopologicalSpace X] [T2Space X]
    {T : X → X} :
    IsWeaklyPicardOperator T ↔
      ∃ (Λ : Type u) (P : Λ → Set X),
        (∀ i, (P i).Nonempty) ∧
        Pairwise (Disjoint on P) ∧
        (⋃ i, P i) = Set.univ ∧
        ∃ hinv : ∀ i, Set.MapsTo T (P i) (P i),
          ∀ i, IsPicardOperator ((hinv i).restrict T (P i) (P i)) := by
  constructor
  · intro hT
    refine ⟨Function.fixedPoints T, fun p ↦ {x : X | weaklyPicardLimit T x = p.val},
      ?_, ?_, ?_, ?_⟩
    · intro p
      exact ⟨p.val, hT.weaklyPicardLimit_of_isFixedPt p.property⟩
    · intro p q hpq
      refine Set.disjoint_left.mpr fun x hxp hxq ↦ hpq ?_
      exact Subtype.ext (hxp.symm.trans hxq)
    · ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨⟨weaklyPicardLimit T x, hT.isFixedPt_weaklyPicardLimit x⟩, rfl⟩
    · have hinv : ∀ p : Function.fixedPoints T,
          Set.MapsTo T {x : X | weaklyPicardLimit T x = p.val}
            {x : X | weaklyPicardLimit T x = p.val} := by
        intro p x hx
        change weaklyPicardLimit T (T x) = p.val
        rw [hT.weaklyPicardLimit_apply_self x]
        exact hx
      refine ⟨hinv, fun p ↦ ?_⟩
      let S : Set X := {x : X | weaklyPicardLimit T x = p.val}
      have hpS : p.val ∈ S := hT.weaklyPicardLimit_of_isFixedPt p.property
      refine ⟨⟨p.val, hpS⟩, ?_, ?_⟩
      · ext ⟨y, hy⟩
        simp only [Function.mem_fixedPoints_iff, Set.mem_singleton_iff, Subtype.mk.injEq]
        constructor
        · intro hfix
          have hyfix : Function.IsFixedPt T y := congrArg Subtype.val hfix
          calc
            y = weaklyPicardLimit T y := (hT.weaklyPicardLimit_of_isFixedPt hyfix).symm
            _ = p.val := hy
        · rintro rfl
          exact Subtype.ext p.property
      · intro x₀
        rw [tendsto_subtype_rng]
        have hval : (fun n ↦ (((hinv p).restrict T S S)^[n] x₀ : X)) =
            fun n ↦ T^[n] (x₀ : X) :=
          funext fun n ↦ iterate_restrict_val (hinv p) n x₀
        rw [hval]
        have hx₀ : weaklyPicardLimit T (x₀ : X) = p.val := x₀.property
        simpa only [hx₀] using hT.tendsto_iterate_weaklyPicardLimit (x₀ : X)
  · rintro ⟨Λ, P, -, -, hcov, hinv, hpic⟩
    exact isWeaklyPicardOperator_of_exists_cover P hcov hinv hpic

/-- Set-family formulation of Rus's partition characterization theorem on a Hausdorff space. -/
theorem isWeaklyPicardOperator_iff_exists_setPartition {X : Type u} [TopologicalSpace X]
    [T2Space X] {T : X → X} :
    IsWeaklyPicardOperator T ↔
      ∃ P : Set (Set X),
        (∀ S ∈ P, S.Nonempty) ∧
        P.PairwiseDisjoint id ∧
        ⋃₀ P = Set.univ ∧
        ∃ hinv : ∀ S ∈ P, Set.MapsTo T S S,
          ∀ (S : Set X) (hS : S ∈ P), IsPicardOperator ((hinv S hS).restrict T S S) := by
  constructor
  · intro hT
    rcases isWeaklyPicardOperator_iff_exists_partition.mp hT with
      ⟨Λ, P, hne, hdisj, hcov, hinv, hpic⟩
    refine ⟨Set.range P, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hne i
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact hdisj (fun h ↦ hij (congrArg P h))
    · rw [Set.sUnion_range]
      exact hcov
    · have hinv' : ∀ S ∈ Set.range P, Set.MapsTo T S S := by
        rintro _ ⟨i, rfl⟩
        exact hinv i
      refine ⟨hinv', fun S hS ↦ ?_⟩
      rcases hS with ⟨i, rfl⟩
      exact hpic i
  · rintro ⟨P, -, -, hcov, hinv, hpic⟩
    refine isWeaklyPicardOperator_of_exists_cover (fun S : P ↦ (S : Set X)) ?_
      (fun S ↦ hinv S.val S.property) (fun S ↦ hpic S.val S.property)
    simpa only [Set.sUnion_eq_iUnion] using hcov

/-! ### Data dependence for contractions -/

/-- **Data dependence for contractions**: if `T` is an `α`-contraction, `xT` is a fixed point of
`T`, `xS` is a fixed point of `S`, and `dist (T x) (S x) ≤ γ` for all `x`, then
`dist xT xS ≤ γ / (1 - α)`. -/
theorem dist_fixedPoint_le_of_contractingWith {X : Type*} [MetricSpace X] {α : ℝ≥0}
    {T S : X → X} (hT : ContractingWith α T) {xT xS : X}
    (hxT : Function.IsFixedPt T xT) (hxS : Function.IsFixedPt S xS)
    {γ : ℝ} (hγ : ∀ x, dist (T x) (S x) ≤ γ) :
    dist xT xS ≤ γ / (1 - (α : ℝ)) :=
  hT.dist_fixedPoint_fixedPoint_of_dist_le' S hxT hxS hγ

/-- Complete-space specialization of contraction data dependence using `ContractingWith.fixedPoint`
and any fixed point `xS ∈ Function.fixedPoints S`. -/
theorem dist_fixedPoint_le_of_contractingWith_complete {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {α : ℝ≥0} {T S : X → X} (hT : ContractingWith α T)
    {xS : X} (hxS : xS ∈ Function.fixedPoints S) {γ : ℝ} (hγ : ∀ x, dist (T x) (S x) ≤ γ) :
    dist (hT.fixedPoint T) xS ≤ γ / (1 - (α : ℝ)) :=
  dist_fixedPoint_le_of_contractingWith hT hT.fixedPoint_isFixedPt hxS hγ

/-! ### Graphic contractions and Pompeiu–Hausdorff data dependence -/

private theorem dist_iterate_succ_le_of_dist_iterate_two_le {X : Type*} [MetricSpace X] {α : ℝ}
    {T : X → X} (hα0 : 0 ≤ α) (hT : ∀ x, dist (T (T x)) (T x) ≤ α * dist (T x) x)
    (x : X) (n : ℕ) :
    dist (T^[n] x) (T^[n + 1] x) ≤ dist (T x) x * α ^ n := by
  induction n with
  | zero =>
    simp [dist_comm]
  | succ n ih =>
    have hstep : dist (T^[n + 1] x) (T^[n + 2] x) ≤ α * dist (T^[n] x) (T^[n + 1] x) := by
      have h := hT (T^[n] x)
      have h1 : T (T^[n] x) = T^[n + 1] x := (Function.iterate_succ_apply' T n x).symm
      have h2 : T (T (T^[n] x)) = T^[n + 2] x := by
        rw [h1]
        exact (Function.iterate_succ_apply' T (n + 1) x).symm
      rw [h2, h1] at h
      simpa only [dist_comm] using h
    calc
      dist (T^[n + 1] x) (T^[n + 2] x) ≤ α * dist (T^[n] x) (T^[n + 1] x) := hstep
      _ ≤ α * (dist (T x) x * α ^ n) := mul_le_mul_of_nonneg_left ih hα0
      _ = dist (T x) x * α ^ (n + 1) := by ring

/-- **Graphic contraction theorem**: an orbitally continuous self-map on a complete metric space
satisfying `dist (T (T x)) (T x) ≤ α * dist (T x) x` with `0 ≤ α < 1` is a weakly Picard
operator. -/
theorem isWeaklyPicardOperator_of_dist_iterate_two_le {X : Type*} [MetricSpace X]
    [CompleteSpace X] {α : ℝ} {T : X → X} (hT_cont : IsOrbitallyContinuous T)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hT : ∀ x, dist (T (T x)) (T x) ≤ α * dist (T x) x) :
    IsWeaklyPicardOperator T := by
  intro x₀
  have hcauchy : CauchySeq (fun n ↦ T^[n] x₀) :=
    cauchySeq_of_le_geometric α (dist (T x₀) x₀) hα1
      (dist_iterate_succ_le_of_dist_iterate_two_le hα0 hT x₀)
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨y, hy⟩
  exact ⟨y, hT_cont.isFixedPt_of_tendsto_iterate hy, hy⟩

/-- Quantitative retraction bound for graphic contractions:
`dist x (weaklyPicardLimit T x) ≤ dist (T x) x / (1 - α)`. -/
theorem dist_weaklyPicardLimit_le_of_dist_iterate_two_le {X : Type*} [MetricSpace X]
    [CompleteSpace X] {α : ℝ} {T : X → X} (hT_cont : IsOrbitallyContinuous T)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hT : ∀ x, dist (T (T x)) (T x) ≤ α * dist (T x) x) (x : X) :
    dist x (weaklyPicardLimit T x) ≤ dist (T x) x / (1 - α) := by
  have hwp : IsWeaklyPicardOperator T :=
    isWeaklyPicardOperator_of_dist_iterate_two_le hT_cont hα0 hα1 hT
  have htend := hwp.tendsto_iterate_weaklyPicardLimit x
  exact dist_le_of_le_geometric_of_tendsto₀ α (dist (T x) x) hα1
    (dist_iterate_succ_le_of_dist_iterate_two_le hα0 hT x) htend

/-- **Pompeiu–Hausdorff extended distance data dependence for graphic contractions**: if `T` and
`S` are orbitally continuous graphic contractions with constant `α ∈ [0, 1)` on a complete metric
space and `dist (T x) (S x) ≤ γ` for all `x` (with `0 ≤ γ`), then
`hausdorffEDist (Function.fixedPoints T) (Function.fixedPoints S) ≤ ENNReal.ofReal (γ / (1 - α))`.
-/
theorem hausdorffEDist_fixedPoints_le_of_dist_iterate_two_le {X : Type*} [MetricSpace X]
    [CompleteSpace X] {α γ : ℝ} {T S : X → X}
    (hT_cont : IsOrbitallyContinuous T) (hS_cont : IsOrbitallyContinuous S)
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hT : ∀ x, dist (T (T x)) (T x) ≤ α * dist (T x) x)
    (hS : ∀ x, dist (S (S x)) (S x) ≤ α * dist (S x) x)
    (_hγ0 : 0 ≤ γ) (hγ : ∀ x, dist (T x) (S x) ≤ γ) :
    hausdorffEDist (Function.fixedPoints T) (Function.fixedPoints S) ≤
      ENNReal.ofReal (γ / (1 - α)) := by
  have hT_wp : IsWeaklyPicardOperator T :=
    isWeaklyPicardOperator_of_dist_iterate_two_le hT_cont hα0 hα1 hT
  have hS_wp : IsWeaklyPicardOperator S :=
    isWeaklyPicardOperator_of_dist_iterate_two_le hS_cont hα0 hα1 hS
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine hausdorffEDist_le_of_mem_edist ?_ ?_
  · intro a ha
    refine ⟨weaklyPicardLimit S a, hS_wp.isFixedPt_weaklyPicardLimit a, ?_⟩
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      dist a (weaklyPicardLimit S a) ≤ dist (S a) a / (1 - α) :=
        dist_weaklyPicardLimit_le_of_dist_iterate_two_le hS_cont hα0 hα1 hS a
      _ = dist (T a) (S a) / (1 - α) := by
        rw [ha.eq, dist_comm]
      _ ≤ γ / (1 - α) := div_le_div_of_nonneg_right (hγ a) h1α.le
  · intro b hb
    refine ⟨weaklyPicardLimit T b, hT_wp.isFixedPt_weaklyPicardLimit b, ?_⟩
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      dist b (weaklyPicardLimit T b) ≤ dist (T b) b / (1 - α) :=
        dist_weaklyPicardLimit_le_of_dist_iterate_two_le hT_cont hα0 hα1 hT b
      _ = dist (T b) (S b) / (1 - α) := by
        rw [hb.eq]
      _ ≤ γ / (1 - α) := div_le_div_of_nonneg_right (hγ b) h1α.le

/-- **Pompeiu–Hausdorff real distance data dependence for graphic contractions**: under the same
hypotheses as `hausdorffEDist_fixedPoints_le_of_dist_iterate_two_le`,
`hausdorffDist (Function.fixedPoints T) (Function.fixedPoints S) ≤ γ / (1 - α)`. -/
theorem hausdorffDist_fixedPoints_le_of_dist_iterate_two_le {X : Type*} [MetricSpace X]
    [CompleteSpace X] {α γ : ℝ} {T S : X → X}
    (hT_cont : IsOrbitallyContinuous T) (hS_cont : IsOrbitallyContinuous S)
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hT : ∀ x, dist (T (T x)) (T x) ≤ α * dist (T x) x)
    (hS : ∀ x, dist (S (S x)) (S x) ≤ α * dist (S x) x)
    (hγ0 : 0 ≤ γ) (hγ : ∀ x, dist (T x) (S x) ≤ γ) :
    hausdorffDist (Function.fixedPoints T) (Function.fixedPoints S) ≤ γ / (1 - α) := by
  have hnonneg : 0 ≤ γ / (1 - α) := div_nonneg hγ0 (sub_pos.mpr hα1).le
  exact ENNReal.toReal_le_of_le_ofReal hnonneg
    (hausdorffEDist_fixedPoints_le_of_dist_iterate_two_le
      hT_cont hS_cont hα0 hα1 hT hS hγ0 hγ)

/-! ### Sharpness and separating witnesses -/

/-- The halving map `x ↦ x / 2` on `ℝ` is a Picard operator. -/
theorem isPicardOperator_half_real : IsPicardOperator (fun x : ℝ ↦ x / 2) := by
  have hK : ContractingWith (1 / 2 : ℝ≥0) (fun x : ℝ ↦ x / 2) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have hsub : x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  exact isPicardOperator_of_contractingWith hK

/-- The identity map on `ℝ` is a weakly Picard operator. -/
theorem isWeaklyPicardOperator_id_real : IsWeaklyPicardOperator (id : ℝ → ℝ) := by
  intro x₀
  refine ⟨x₀, rfl, ?_⟩
  have hconst : (fun n ↦ (id : ℝ → ℝ)^[n] x₀) = fun _ ↦ x₀ :=
    funext fun n ↦ congrFun (Function.iterate_id n) x₀
  rw [hconst]
  exact tendsto_const_nhds

/-- The identity map on `ℝ` is not a Picard operator, separating `IsWeaklyPicardOperator` from
`IsPicardOperator`. -/
theorem not_isPicardOperator_id_real : ¬ IsPicardOperator (id : ℝ → ℝ) := by
  intro hpic
  have h0 : (0 : ℝ) = hpic.fixedPoint := hpic.eq_fixedPoint_of_isFixedPt rfl
  have h1 : (1 : ℝ) = hpic.fixedPoint := hpic.eq_fixedPoint_of_isFixedPt rfl
  linarith

/-- Sharpness of orbital continuity in the graphic contraction theorem: the map
`T x := if x = 0 then 1 else x / 2` on `ℝ` satisfies `dist (T (T x)) (T x) ≤ (1 / 2) * dist (T x) x`
for every `x`, yet has no fixed points, is not orbitally continuous, and is not weakly Picard. -/
theorem not_isWeaklyPicardOperator_discontinuous_graphic_contraction :
    let T : ℝ → ℝ := fun x ↦ if x = 0 then 1 else x / 2
    (∀ x, dist (T (T x)) (T x) ≤ (1 / 2 : ℝ) * dist (T x) x) ∧
    Function.fixedPoints T = ∅ ∧
    ¬ IsOrbitallyContinuous T ∧
    ¬ IsWeaklyPicardOperator T := by
  intro T
  have hgc : ∀ x, dist (T (T x)) (T x) ≤ (1 / 2 : ℝ) * dist (T x) x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp [T, Real.dist_eq]
      norm_num
    · have hx2 : x / 2 ≠ 0 := div_ne_zero hx (by norm_num)
      simp only [T, ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hx2), Real.dist_eq]
      have hsub : x / 2 / 2 - x / 2 = (1 / 2 : ℝ) * (x / 2 - x) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hnofix : Function.fixedPoints T = ∅ := by
    ext x
    simp only [Function.mem_fixedPoints_iff, Set.mem_empty_iff_false, iff_false]
    intro hx
    by_cases h0 : x = 0
    · subst h0
      simp [T] at hx
    · simp only [T, ite_eq_right_iff.mpr (fun h ↦ absurd h h0)] at hx
      exact h0 (by linarith)
  have hnotwp : ¬ IsWeaklyPicardOperator T := by
    intro hwp
    rcases hwp 0 with ⟨y, hyfix, -⟩
    have hy : y ∈ Function.fixedPoints T := hyfix
    rw [hnofix] at hy
    exact hy
  have hnotoc : ¬ IsOrbitallyContinuous T := by
    intro hoc
    exact hnotwp (isWeaklyPicardOperator_of_dist_iterate_two_le hoc (by norm_num) (by norm_num) hgc)
  exact ⟨hgc, hnofix, hnotoc, hnotwp⟩

/- Exact sharpness of the Pompeiu–Hausdorff bound `γ / (1 - α)`: for `T x := x / 2` and
`S x := x / 2 + 1` on `ℝ` (`α = 1 / 2`, `γ = 1`),
`hausdorffDist (Function.fixedPoints T) (Function.fixedPoints S) = 1 / (1 - 1 / 2)`. -/
example :
    let T : ℝ → ℝ := fun x ↦ x / 2
    let S : ℝ → ℝ := fun x ↦ x / 2 + 1
    (∀ x, dist (T (T x)) (T x) ≤ (1 / 2 : ℝ) * dist (T x) x) ∧
    (∀ x, dist (S (S x)) (S x) ≤ (1 / 2 : ℝ) * dist (S x) x) ∧
    (∀ x, dist (T x) (S x) ≤ 1) ∧
    hausdorffDist (Function.fixedPoints T) (Function.fixedPoints S) =
      1 / (1 - (1 / 2 : ℝ)) := by
  intro T S
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp only [T, Real.dist_eq]
    have h1 : x / 2 / 2 - x / 2 = (1 / 2 : ℝ) * (x / 2 - x) := by ring
    rw [h1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · intro x
    simp only [S, Real.dist_eq]
    have h1 : (x / 2 + 1) / 2 + 1 - (x / 2 + 1) = (1 / 2 : ℝ) * (x / 2 + 1 - x) := by ring
    rw [h1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · intro x
    simp only [T, S, Real.dist_eq]
    have h1 : x / 2 - (x / 2 + 1) = -1 := by ring
    rw [h1]
    norm_num
  · have hfixT : Function.fixedPoints T = {0} := by
      ext x
      simp only [Function.mem_fixedPoints_iff, Set.mem_singleton_iff, T]
      constructor <;> intro h <;> linarith
    have hfixS : Function.fixedPoints S = {2} := by
      ext x
      simp only [Function.mem_fixedPoints_iff, Set.mem_singleton_iff, S]
      constructor <;> intro h <;> linarith
    rw [hfixT, hfixS, hausdorffDist_singleton, Real.dist_eq]
    norm_num

end Metric

end
