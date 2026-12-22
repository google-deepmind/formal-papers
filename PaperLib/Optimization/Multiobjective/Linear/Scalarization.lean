/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import PaperLib.Optimization.Multiobjective.Simplicial

/-!
# Pareto Maximization and Evans–Steuer Positive Scalarization on Polyhedra

This module develops order-dual Pareto maximization and the Evans–Steuer positive weighted-sum
scalarization theory for multiple objective linear programming over linearly ordered fields and
real polyhedra:

- **Pareto maximization and order-dual scalarization**: `StronglyMaxDominates`, `IsMaxEfficient`,
  `IsWeaklyMaxEfficient`, and `maxParetoSet` over general preorders and partial orders, bridges to
  minimization via `OrderDual.toDual` and additive negation `-J`, and positive-weight,
  nonnegative-nonzero, and unique-maximizer sufficiency theorems for `weightedObj`.
- **Evans–Steuer positive scalarization over linearly ordered fields**: algebraic characterization
  of Pareto efficiency and Pareto maximization efficiency for `x ↦ C *ᵥ x` on half-space polyhedra
  `A.matrixPolyhedron b = {x | A *ᵥ x ≤ b}` and mixed inequality-equality polyhedra
  `{x | A *ᵥ x ≤ b ∧ E *ᵥ x = d}` over any linearly ordered field `K`, proved via affine Farkas
  duality (`Matrix.farkas_affine`).
- **Real polyhedra, proper efficiency collapse, and probability simplices**: `weightedObj`
  `IsMinOn`/`IsMaxOn` characterizations on `A.matrixPolyhedron b`, equivalence of Pareto
  efficiency with Geoffrion and Benson proper efficiency on real polyhedra, and specializations to
  the standard probability simplex `stdSimplexSet n`.
- **Private polyhedral witness and compact convex sharpness**: an explicit private two-criterion
  `Fin 2 → ℝ` polyhedral witness separating minimization and maximization efficiency, alongside a
  nonempty compact convex non-polyhedral counterexample (the closed Euclidean unit disk) where a
  Pareto efficient point admits no strictly positive scalarizing weights.

## Main definitions

- `PaperLib.Multiobjective.StronglyMaxDominates`,
  `PaperLib.Multiobjective.IsWeaklyMaxEfficient`,
  `PaperLib.Multiobjective.IsMaxEfficient`,
  `PaperLib.Multiobjective.maxParetoSet`.

## Main results

- `PaperLib.Multiobjective.isMaxEfficient_iff_isEfficient_toDual`,
  `PaperLib.Multiobjective.isMaxEfficient_iff_isEfficient_neg`,
  `PaperLib.Multiobjective.maxParetoSet_eq_paretoSet_neg`.
- `PaperLib.Multiobjective.weightedObj_neg_right`,
  `PaperLib.Multiobjective.isMaxOn_weightedObj_iff_isMinOn_neg`,
  `PaperLib.Multiobjective.isMaxEfficient_of_isMaxOn_weightedObj`,
  `PaperLib.Multiobjective.isWeaklyMaxEfficient_of_isMaxOn_weightedObj`,
  `PaperLib.Multiobjective.isMaxEfficient_of_unique_isMaxOn_weightedObj`.
- `PaperLib.Multiobjective.isEfficient_matrixPolyhedron_iff_exists_pos_weights`,
  `PaperLib.Multiobjective.isMaxEfficient_matrixPolyhedron_iff_exists_pos_weights`,
  `PaperLib.Multiobjective.isEfficient_mixedPolyhedron_iff_exists_pos_weights`,
  `PaperLib.Multiobjective.isMaxEfficient_mixedPolyhedron_iff_exists_pos_weights`.
- `PaperLib.Multiobjective.isEfficient_matrixPolyhedron_iff_exists_pos_weights_isMinOn`,
  `PaperLib.Multiobjective.isMaxEfficient_matrixPolyhedron_iff_exists_pos_weights_isMaxOn`,
  `PaperLib.Multiobjective.isGeoffrionProperlyEfficient_iff_isEfficient_matrixPolyhedron`,
  `PaperLib.Multiobjective.isBensonProperlyEfficient_iff_isEfficient_matrixPolyhedron`,
  `PaperLib.Multiobjective.isEfficient_stdSimplexSet_iff_exists_pos_weights`,
  `PaperLib.Multiobjective.isMaxEfficient_stdSimplexSet_iff_exists_pos_weights`.
- `PaperLib.Multiobjective.exists_isCompact_convex_isEfficient_not_exists_pos_weights`.

## References

- A. M. Geoffrion, *Proper efficiency and the theory of vector maximization*, J. Math. Anal. Appl.
  **22** (1968), 618–630, DOI: `10.1016/0022-247x(68)90201-1`.
- J. P. Evans, R. E. Steuer, *A revised simplex method for linear multiple objective programs*,
  Math. Program. **5** (1973), 54–72, DOI: `10.1007/bf01580111`.
- H. P. Benson, *An improved definition of proper efficiency for vector maximization with respect
  to cones*, J. Math. Anal. Appl. **71** (1979), 232–241,
  DOI: `10.1016/0022-247x(79)90226-9`.
- O. L. Mangasarian, *Nonlinear Programming*, SIAM, 1994, DOI: `10.1137/1.9781611971255`.
- K. Miettinen, *Nonlinear Multiobjective Optimization*, Springer, 1998,
  DOI: `10.1007/978-1-4615-5563-6`.
* Anas Mifrani, *Multiple objective linear programming over the probability simplex*,
  arXiv:2412.19598 (2024) (source licensed under CC BY 4.0).
-/

public section

open Multiobjective

namespace PaperLib.Multiobjective

open scoped Matrix

/-! ### 1. Pareto maximization and order-dual scalarization -/

section ParetoMaximization

section LT

variable {U ι α : Type*} [LT α]

/-- Componentwise strong maximization dominance `y ≻_str z` on `ι → α`: `z i < y i` for every
`i : ι`. -/
@[expose] def StronglyMaxDominates (y z : ι → α) : Prop := ∀ i, z i < y i

/-- Characterization of `StronglyMaxDominates` via universal coordinatewise strict inequality. -/
@[grind =]
theorem stronglyMaxDominates_iff {y z : ι → α} :
    StronglyMaxDominates y z ↔ ∀ i, z i < y i := Iff.rfl

/-- `StronglyMaxDominates y z` coincides with `StronglyDominates z y` with reversed arguments. -/
theorem stronglyMaxDominates_iff_stronglyDominates_swap {y z : ι → α} :
    StronglyMaxDominates y z ↔ StronglyDominates z y := by
  rw [stronglyMaxDominates_iff, stronglyDominates_iff]

/-- `uStar` is weakly Pareto maximization-efficient on `S` for `J` if `uStar ∈ S` and no `u ∈ S`
strongly maximization-dominates `J uStar` in every criterion. -/
@[expose] def IsWeaklyMaxEfficient (S : Set U) (J : U → ι → α) (uStar : U) : Prop :=
  uStar ∈ S ∧ ∀ u ∈ S, ¬ StronglyMaxDominates (J u) (J uStar)

/-- Logical characterization of `IsWeaklyMaxEfficient`. -/
@[grind =]
theorem isWeaklyMaxEfficient_iff {S : Set U} {J : U → ι → α} {uStar : U} :
    IsWeaklyMaxEfficient S J uStar ↔
      uStar ∈ S ∧ ∀ u ∈ S, ¬ StronglyMaxDominates (J u) (J uStar) := Iff.rfl

/-- Feasibility projection for `IsWeaklyMaxEfficient`. -/
theorem IsWeaklyMaxEfficient.mem {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsWeaklyMaxEfficient S J uStar) : uStar ∈ S := h.1

/-- Non-dominance projection for `IsWeaklyMaxEfficient`. -/
theorem IsWeaklyMaxEfficient.not_stronglyMaxDominates {S : Set U} {J : U → ι → α} {uStar u : U}
    (h : IsWeaklyMaxEfficient S J uStar) (hu : u ∈ S) :
    ¬ StronglyMaxDominates (J u) (J uStar) := h.2 u hu

/-- Order-dual equivalence identifying `IsWeaklyMaxEfficient` with `IsWeaklyEfficient` under
coordinatewise `OrderDual.toDual`. -/
theorem isWeaklyMaxEfficient_iff_isWeaklyEfficient_toDual {S : Set U} {J : U → ι → α}
    {uStar : U} :
    IsWeaklyMaxEfficient S J uStar ↔
      IsWeaklyEfficient S (fun u i ↦ OrderDual.toDual (J u i)) uStar := by
  simp only [isWeaklyMaxEfficient_iff, isWeaklyEfficient_iff, stronglyMaxDominates_iff,
    stronglyDominates_iff, OrderDual.toDual_lt_toDual]

end LT

section Preorder

variable {U ι α : Type*} [Preorder α]

/-- On `[Nonempty ι]`, strong maximization dominance `StronglyMaxDominates y z` implies strict
product inequality `z < y`. -/
theorem StronglyMaxDominates.lt [Nonempty ι] {y z : ι → α} (h : StronglyMaxDominates y z) :
    z < y :=
  StronglyDominates.lt (stronglyMaxDominates_iff_stronglyDominates_swap.mp h)

/-- `uStar` is Pareto maximization-efficient on `S` for `J` if `uStar ∈ S` and no `u ∈ S`
satisfies `J uStar < J u` in `Pi.preorder`. -/
@[expose] def IsMaxEfficient (S : Set U) (J : U → ι → α) (uStar : U) : Prop :=
  uStar ∈ S ∧ ∀ u ∈ S, ¬ J uStar < J u

/-- Logical characterization of `IsMaxEfficient`. -/
@[grind =]
theorem isMaxEfficient_iff {S : Set U} {J : U → ι → α} {uStar : U} :
    IsMaxEfficient S J uStar ↔ uStar ∈ S ∧ ∀ u ∈ S, ¬ J uStar < J u := Iff.rfl

/-- Feasibility projection for `IsMaxEfficient`. -/
theorem IsMaxEfficient.mem {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsMaxEfficient S J uStar) : uStar ∈ S := h.1

/-- Non-dominance projection for `IsMaxEfficient`. -/
theorem IsMaxEfficient.not_lt {S : Set U} {J : U → ι → α} {uStar u : U}
    (h : IsMaxEfficient S J uStar) (hu : u ∈ S) : ¬ J uStar < J u := h.2 u hu

/-- Componentwise characterization of `IsMaxEfficient` via `Pi.lt_def`. -/
theorem isMaxEfficient_iff_forall_lt {S : Set U} {J : U → ι → α} {uStar : U} :
    IsMaxEfficient S J uStar ↔
      uStar ∈ S ∧ ∀ u ∈ S, (∀ i, J uStar i ≤ J u i) → ∀ i, ¬ J uStar i < J u i := by
  simp only [isMaxEfficient_iff, Pi.lt_def, Pi.le_def, not_and, not_exists]

/-- On `[Nonempty ι]`, Pareto maximization efficiency implies weak Pareto maximization
efficiency. -/
theorem IsMaxEfficient.isWeaklyMaxEfficient [Nonempty ι] {S : Set U} {J : U → ι → α}
    {uStar : U} (h : IsMaxEfficient S J uStar) : IsWeaklyMaxEfficient S J uStar :=
  ⟨h.mem, fun _ hu hdom ↦ h.not_lt hu hdom.lt⟩

/-- Order-dual equivalence identifying `IsMaxEfficient` with `IsEfficient` under coordinatewise
`OrderDual.toDual`. -/
theorem isMaxEfficient_iff_isEfficient_toDual {S : Set U} {J : U → ι → α} {uStar : U} :
    IsMaxEfficient S J uStar ↔
      IsEfficient S (fun u i ↦ OrderDual.toDual (J u i)) uStar := by
  simp only [isMaxEfficient_iff_forall_lt, isEfficient_iff_forall_lt,
    OrderDual.toDual_le_toDual, OrderDual.toDual_lt_toDual]

/-- The maximization Pareto set `X_max^*(S, J)` of all Pareto maximization-efficient decisions for
`J` on `S`. -/
@[expose] def maxParetoSet (S : Set U) (J : U → ι → α) : Set U := {u | IsMaxEfficient S J u}

/-- Membership characterization for `PaperLib.Multiobjective.maxParetoSet`. -/
@[simp, grind =]
theorem mem_maxParetoSet_iff {S : Set U} {J : U → ι → α} {u : U} :
    u ∈ maxParetoSet S J ↔ IsMaxEfficient S J u := Iff.rfl

/-- Every element of `maxParetoSet S J` belongs to the feasible set `S`. -/
theorem maxParetoSet_subset (S : Set U) (J : U → ι → α) : maxParetoSet S J ⊆ S :=
  fun _ hu ↦ hu.mem

end Preorder

section PartialOrder

variable {U ι α : Type*} [PartialOrder α]

/-- Over `[PartialOrder α]`, Pareto maximization efficiency means `uStar ∈ S` and
`J uStar ≤ J u → J u = J uStar` for all `u ∈ S`. -/
theorem isMaxEfficient_iff_eq_of_le {S : Set U} {J : U → ι → α} {uStar : U} :
    IsMaxEfficient S J uStar ↔ uStar ∈ S ∧ ∀ u ∈ S, J uStar ≤ J u → J u = J uStar := by
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
  rw [lt_iff_le_and_ne, not_and, not_ne_iff]
  exact forall_congr' fun _ ↦ eq_comm

end PartialOrder

section OrderedAddCommGroup

variable {U ι α : Type*} [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]

/-- Over a partially ordered commutative additive group, Pareto maximization efficiency for `J`
is equivalent to Pareto minimization efficiency for `-J`. -/
theorem isMaxEfficient_iff_isEfficient_neg {S : Set U} {J : U → ι → α} {uStar : U} :
    IsMaxEfficient S J uStar ↔ IsEfficient S (-J) uStar := by
  simp only [isMaxEfficient_iff_forall_lt, isEfficient_iff_forall_lt, Pi.neg_apply,
    neg_le_neg_iff, neg_lt_neg_iff]

/-- Over a partially ordered commutative additive group, weak Pareto maximization efficiency for
`J` is equivalent to weak Pareto minimization efficiency for `-J`. -/
theorem isWeaklyMaxEfficient_iff_isWeaklyEfficient_neg {S : Set U} {J : U → ι → α} {uStar : U} :
    IsWeaklyMaxEfficient S J uStar ↔ IsWeaklyEfficient S (-J) uStar := by
  simp only [isWeaklyMaxEfficient_iff, isWeaklyEfficient_iff, stronglyMaxDominates_iff,
    stronglyDominates_iff, Pi.neg_apply, neg_lt_neg_iff]

end OrderedAddCommGroup

/-- For real-valued objectives `J : U → ι → ℝ`, the maximization Pareto set `maxParetoSet S J`
equals the minimization Pareto set `paretoSet S (-J)`. -/
theorem maxParetoSet_eq_paretoSet_neg {U ι : Type*} (S : Set U) (J : U → ι → ℝ) :
    maxParetoSet S J = paretoSet S (-J) := by
  ext u
  rw [mem_maxParetoSet_iff, mem_paretoSet_iff, isMaxEfficient_iff_isEfficient_neg]

section WeightedMaxScalarization

variable {U ι : Type*} [Fintype ι]

/-- Negation linearity of `weightedObj` in the weight vector. -/
theorem weightedObj_neg_left (w : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    weightedObj (-w) J u = -weightedObj w J u := by
  simp only [weightedObj_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Negation linearity of `weightedObj` in the objective map. -/
theorem weightedObj_neg_right (w : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    weightedObj w (-J) u = -weightedObj w J u := by
  simp only [weightedObj_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Maximizing `weightedObj w J` on `S` is equivalent to minimizing `weightedObj w (-J)` on `S`. -/
theorem isMaxOn_weightedObj_iff_isMinOn_neg {S : Set U} {w : ι → ℝ} {J : U → ι → ℝ}
    {uStar : U} :
    IsMaxOn (weightedObj w J) S uStar ↔ IsMinOn (weightedObj w (-J)) S uStar := by
  simp only [isMaxOn_iff, isMinOn_iff, weightedObj_neg_right, neg_le_neg_iff]

/-- Positive scalar invariance (`0 < c`) of `IsMaxOn (weightedObj w J)`. -/
theorem isMaxOn_weightedObj_smul_iff {S : Set U} {w : ι → ℝ} {J : U → ι → ℝ} {uStar : U}
    {c : ℝ} (hc : 0 < c) :
    IsMaxOn (weightedObj (fun i ↦ c * w i) J) S uStar ↔ IsMaxOn (weightedObj w J) S uStar := by
  simp only [isMaxOn_iff, weightedObj_smul_left, mul_le_mul_iff_right₀ hc]

/-- Feasible maximizers of `weightedObj w J` for strictly positive weights (`∀ i, 0 < w i`) are
Pareto maximization-efficient. -/
theorem isMaxEfficient_of_isMaxOn_weightedObj {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ}
    {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 < w i)
    (hmax : IsMaxOn (weightedObj w J) S uStar) : IsMaxEfficient S J uStar :=
  isMaxEfficient_iff_isEfficient_neg.mpr
    (isEfficient_of_isMinOn_weightedObj huStar hw (isMaxOn_weightedObj_iff_isMinOn_neg.mp hmax))

/-- Feasible maximizers of `weightedObj w J` for nonnegative weights with `∃ i₀, 0 < w i₀` are
weakly Pareto maximization-efficient. -/
theorem isWeaklyMaxEfficient_of_isMaxOn_weightedObj {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ}
    {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i) (hw_pos : ∃ i₀, 0 < w i₀)
    (hmax : IsMaxOn (weightedObj w J) S uStar) : IsWeaklyMaxEfficient S J uStar :=
  isWeaklyMaxEfficient_iff_isWeaklyEfficient_neg.mpr
    (isWeaklyEfficient_of_isMinOn_weightedObj huStar hw hw_pos
      (isMaxOn_weightedObj_iff_isMinOn_neg.mp hmax))

/-- Objective-unique maximizer Pareto maximization efficiency under nonnegative weights
(`∀ i, 0 ≤ w i`). -/
theorem isMaxEfficient_of_isMaxOn_weightedObj_of_obj_eq {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ}
    {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hmax : IsMaxOn (weightedObj w J) S uStar)
    (huniq : ∀ u ∈ S, weightedObj w J u = weightedObj w J uStar → J u = J uStar) :
    IsMaxEfficient S J uStar := by
  rw [isMaxEfficient_iff_isEfficient_neg]
  refine isEfficient_of_isMinOn_weightedObj_of_obj_eq huStar hw
    (isMaxOn_weightedObj_iff_isMinOn_neg.mp hmax) fun u hu heq ↦ ?_
  simp only [weightedObj_neg_right, neg_inj] at heq
  exact congrArg Neg.neg (huniq u hu heq)

/-- Unique-maximizer Pareto maximization efficiency under nonnegative weights (`∀ i, 0 ≤ w i`). -/
theorem isMaxEfficient_of_unique_isMaxOn_weightedObj {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ}
    {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hmax : IsMaxOn (weightedObj w J) S uStar)
    (huniq : ∀ u ∈ S, IsMaxOn (weightedObj w J) S u → u = uStar) :
    IsMaxEfficient S J uStar := by
  rw [isMaxEfficient_iff_isEfficient_neg]
  refine isEfficient_of_unique_isMinOn_weightedObj huStar hw
    (isMaxOn_weightedObj_iff_isMinOn_neg.mp hmax) fun u hu hmin ↦
      huniq u hu (isMaxOn_weightedObj_iff_isMinOn_neg.mpr hmin)

/-- Strict-maximizer Pareto maximization efficiency under nonnegative weights (`∀ i, 0 ≤ w i`). -/
theorem isMaxEfficient_of_strictMaxOn_weightedObj {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ}
    {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hstrict : ∀ u ∈ S, u ≠ uStar → weightedObj w J u < weightedObj w J uStar) :
    IsMaxEfficient S J uStar := by
  rw [isMaxEfficient_iff_isEfficient_neg]
  refine isEfficient_of_strictMinOn_weightedObj huStar hw fun u hu hne ↦ ?_
  simp only [weightedObj_neg_right, neg_lt_neg_iff]
  exact hstrict u hu hne

end WeightedMaxScalarization

end ParetoMaximization

/-! ### 2. Evans–Steuer positive scalarization theorem on polyhedra -/

section EvansSteuerOrderedField

private lemma transpose_mulVec_dotProduct {m n R : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (A : Matrix m n R) (u : m → R) (x : n → R) :
    (Aᵀ *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (A *ᵥ x) := by
  rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]

private lemma setOf_mulVec_le_and_eq_eq_matrixPolyhedron
    {m p n K : Type*} [Ring K] [PartialOrder K] [IsOrderedAddMonoid K] [Fintype n]
    (A : Matrix m n K) (b : m → K) (E : Matrix p n K) (d : p → K) :
    {x : n → K | A *ᵥ x ≤ b ∧ E *ᵥ x = d} =
      (Matrix.of fun k j ↦
        match k with
        | Sum.inl r => A r j
        | Sum.inr (Sum.inl s) => E s j
        | Sum.inr (Sum.inr s) => -E s j).matrixPolyhedron
        (Sum.elim b (Sum.elim d (-d))) := by
  ext x
  rw [Set.mem_ofPred_eq, Matrix.mem_matrixPolyhedron_iff]
  simp only [Pi.le_def, Sum.forall, Matrix.mulVec, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply]
  refine and_congr Iff.rfl ?_
  have hneg (s : p) : ((fun j ↦ -E s j) ⬝ᵥ x ≤ -d s) ↔ d s ≤ (fun j ↦ E s j) ⬝ᵥ x := by
    rw [show (fun j ↦ -E s j) = -(fun j ↦ E s j) from rfl, neg_dotProduct, neg_le_neg_iff]
  simp only [hneg]
  exact ⟨fun hEq ↦ ⟨fun k ↦ (congrFun hEq k).le, fun k ↦ (congrFun hEq k).ge⟩,
    fun ⟨hle, hge⟩ ↦ funext fun k ↦ le_antisymm (hle k) (hge k)⟩

variable {m p n ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Finite m] [Fintype n] [Fintype ι]

/-- **Evans–Steuer positive scalarization theorem (minimization form).** Over any linearly ordered
field `K`, a vector `x₀ : n → K` is Pareto efficient on the half-space polyhedron
`A.matrixPolyhedron b = {x | A *ᵥ x ≤ b}` for `x ↦ C *ᵥ x` if and only if `x₀` is feasible and
minimizes `x ↦ w ⬝ᵥ (C *ᵥ x)` on `A.matrixPolyhedron b` for some strictly positive weight vector
`w : ι → K` (`∀ i, 0 < w i`). -/
theorem isEfficient_matrixPolyhedron_iff_exists_pos_weights
    (A : Matrix m n K) (b : m → K) (C : Matrix ι n K) (x₀ : n → K) :
    IsEfficient (A.matrixPolyhedron b) (fun x ↦ C *ᵥ x) x₀ ↔
      x₀ ∈ A.matrixPolyhedron b ∧
        ∃ w : ι → K, (∀ i, 0 < w i) ∧
          ∀ x ∈ A.matrixPolyhedron b, w ⬝ᵥ (C *ᵥ x₀) ≤ w ⬝ᵥ (C *ᵥ x) := by
  let _ := Fintype.ofFinite m
  constructor
  · intro hEff
    have hx₀ : x₀ ∈ A.matrixPolyhedron b := hEff.mem
    refine ⟨hx₀, ?_⟩
    let M : Matrix (m ⊕ ι) n K := Matrix.of fun k j ↦
      match k with
      | Sum.inl r => A r j
      | Sum.inr i => C i j
    let d : m ⊕ ι → K := Sum.elim b (C *ᵥ x₀)
    have hM_le (x : n → K) : M *ᵥ x ≤ d ↔ A *ᵥ x ≤ b ∧ C *ᵥ x ≤ C *ᵥ x₀ := by
      rw [Pi.le_def, Sum.forall]
      simp [M, d, Pi.le_def, Matrix.mulVec]
    have hne : ∃ x : n → K, M *ᵥ x ≤ d :=
      ⟨x₀, (hM_le x₀).mpr ⟨Matrix.mem_matrixPolyhedron_iff.mp hx₀, le_rfl⟩⟩
    let oneVec : ι → K := fun _ ↦ 1
    let f : n → K := -(Cᵀ *ᵥ oneVec)
    let δ : K := -(oneVec ⬝ᵥ (C *ᵥ x₀))
    have hvalid : ∀ x : n → K, M *ᵥ x ≤ d → f ⬝ᵥ x ≤ δ := by
      intro x hxM
      obtain ⟨hxA, hxC⟩ := (hM_le x).mp hxM
      have hCx : C *ᵥ x = C *ᵥ x₀ :=
        (isEfficient_iff_eq_of_le.mp hEff).2 x (Matrix.mem_matrixPolyhedron_iff.mpr hxA) hxC
      dsimp only [f, δ]
      rw [neg_dotProduct, transpose_mulVec_dotProduct, hCx]
    obtain ⟨z, hz_nn, hMz, hzd⟩ := (M.farkas_affine hne f δ).mp hvalid
    let u : m → K := fun r ↦ z (Sum.inl r)
    let μ : ι → K := fun i ↦ z (Sum.inr i)
    let w : ι → K := fun i ↦ 1 + μ i
    have hw_pos : ∀ i, 0 < w i := fun i ↦
      add_pos_of_pos_of_nonneg zero_lt_one (hz_nn (Sum.inr i))
    have hMz_split : Mᵀ *ᵥ z = Aᵀ *ᵥ u + Cᵀ *ᵥ μ := by
      ext j
      simp [M, u, μ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hCw : Cᵀ *ᵥ w = -(Aᵀ *ᵥ u) := by
      have hw_eq : w = oneVec + μ := rfl
      rw [hw_eq, Matrix.mulVec_add]
      ext j
      have hj := congrFun (hMz_split.symm.trans hMz) j
      simp only [Pi.add_apply, Pi.neg_apply, f] at hj ⊢
      linarith
    have hzd_split : z ⬝ᵥ d = u ⬝ᵥ b + μ ⬝ᵥ (C *ᵥ x₀) := by
      simp [d, u, μ, dotProduct, Fintype.sum_sum_type]
    have hw_x₀ : w ⬝ᵥ (C *ᵥ x₀) ≤ -(u ⬝ᵥ b) := by
      have hw_eq : w = oneVec + μ := rfl
      rw [hw_eq, add_dotProduct]
      rw [hzd_split] at hzd
      dsimp only [δ] at hzd
      linarith
    refine ⟨w, hw_pos, fun x hx ↦ hw_x₀.trans ?_⟩
    have hxA : A *ᵥ x ≤ b := Matrix.mem_matrixPolyhedron_iff.mp hx
    have hub : u ⬝ᵥ (A *ᵥ x) ≤ u ⬝ᵥ b :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hxA r) (hz_nn (Sum.inl r))
    calc -(u ⬝ᵥ b) ≤ -(u ⬝ᵥ (A *ᵥ x)) := neg_le_neg hub
      _ = -((Aᵀ *ᵥ u) ⬝ᵥ x) := by rw [transpose_mulVec_dotProduct]
      _ = (-(Aᵀ *ᵥ u)) ⬝ᵥ x := (neg_dotProduct _ _).symm
      _ = (Cᵀ *ᵥ w) ⬝ᵥ x := by rw [hCw]
      _ = w ⬝ᵥ (C *ᵥ x) := transpose_mulVec_dotProduct C w x
  · rintro ⟨hx₀, w, hw, hmin⟩
    refine isEfficient_iff.mpr ⟨hx₀, fun x hx hlt ↦ ?_⟩
    obtain ⟨hle, i₀, hi₀⟩ := Pi.lt_def.mp hlt
    have hstrict : w ⬝ᵥ (C *ᵥ x) < w ⬝ᵥ (C *ᵥ x₀) :=
      Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hw i).le)
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hi₀ (hw i₀)⟩
    exact not_lt_of_ge (hmin x hx) hstrict

/-- **Evans–Steuer positive scalarization theorem (maximization form).** Over any linearly ordered
field `K`, a vector `x₀ : n → K` is Pareto maximization-efficient on `A.matrixPolyhedron b` for
`x ↦ C *ᵥ x` if and only if `x₀` is feasible and maximizes `x ↦ w ⬝ᵥ (C *ᵥ x)` on
`A.matrixPolyhedron b` for some strictly positive weight vector `w : ι → K` (`∀ i, 0 < w i`). -/
theorem isMaxEfficient_matrixPolyhedron_iff_exists_pos_weights
    (A : Matrix m n K) (b : m → K) (C : Matrix ι n K) (x₀ : n → K) :
    IsMaxEfficient (A.matrixPolyhedron b) (fun x ↦ C *ᵥ x) x₀ ↔
      x₀ ∈ A.matrixPolyhedron b ∧
        ∃ w : ι → K, (∀ i, 0 < w i) ∧
          ∀ x ∈ A.matrixPolyhedron b, w ⬝ᵥ (C *ᵥ x) ≤ w ⬝ᵥ (C *ᵥ x₀) := by
  have hneg : (-(fun x : n → K ↦ C *ᵥ x)) = fun x ↦ (-C) *ᵥ x := by
    ext x i; simp [Matrix.neg_mulVec]
  rw [isMaxEfficient_iff_isEfficient_neg, hneg,
    isEfficient_matrixPolyhedron_iff_exists_pos_weights]
  refine and_congr_right fun _ ↦ exists_congr fun w ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ ?_
  simp only [Matrix.neg_mulVec, dotProduct_neg, neg_le_neg_iff]

/-- **Evans–Steuer positive scalarization on mixed inequality-equality polyhedra (minimization).**
Over any linearly ordered field `K`, Pareto efficiency for `x ↦ C *ᵥ x` on
`{x | A *ᵥ x ≤ b ∧ E *ᵥ x = d}` is equivalent to feasibility together with minimization of
`x ↦ w ⬝ᵥ (C *ᵥ x)` for some strictly positive `w : ι → K`. -/
theorem isEfficient_mixedPolyhedron_iff_exists_pos_weights [Finite p]
    (A : Matrix m n K) (b : m → K) (E : Matrix p n K) (d : p → K)
    (C : Matrix ι n K) (x₀ : n → K) :
    IsEfficient {x : n → K | A *ᵥ x ≤ b ∧ E *ᵥ x = d} (fun x ↦ C *ᵥ x) x₀ ↔
      x₀ ∈ {x : n → K | A *ᵥ x ≤ b ∧ E *ᵥ x = d} ∧
        ∃ w : ι → K, (∀ i, 0 < w i) ∧
          ∀ x ∈ {x : n → K | A *ᵥ x ≤ b ∧ E *ᵥ x = d}, w ⬝ᵥ (C *ᵥ x₀) ≤ w ⬝ᵥ (C *ᵥ x) := by
  rw [setOf_mulVec_le_and_eq_eq_matrixPolyhedron]
  exact isEfficient_matrixPolyhedron_iff_exists_pos_weights _ _ C x₀

/-- **Evans–Steuer positive scalarization on mixed inequality-equality polyhedra (maximization).**
Over any linearly ordered field `K`, Pareto maximization efficiency for `x ↦ C *ᵥ x` on
`{x | A *ᵥ x ≤ b ∧ E *ᵥ x = d}` is equivalent to feasibility together with maximization of
`x ↦ w ⬝ᵥ (C *ᵥ x)` for some strictly positive `w : ι → K`. -/
theorem isMaxEfficient_mixedPolyhedron_iff_exists_pos_weights [Finite p]
    (A : Matrix m n K) (b : m → K) (E : Matrix p n K) (d : p → K)
    (C : Matrix ι n K) (x₀ : n → K) :
    IsMaxEfficient {x : n → K | A *ᵥ x ≤ b ∧ E *ᵥ x = d} (fun x ↦ C *ᵥ x) x₀ ↔
      x₀ ∈ {x : n → K | A *ᵥ x ≤ b ∧ E *ᵥ x = d} ∧
        ∃ w : ι → K, (∀ i, 0 < w i) ∧
          ∀ x ∈ {x : n → K | A *ᵥ x ≤ b ∧ E *ᵥ x = d}, w ⬝ᵥ (C *ᵥ x) ≤ w ⬝ᵥ (C *ᵥ x₀) := by
  rw [setOf_mulVec_le_and_eq_eq_matrixPolyhedron]
  exact isMaxEfficient_matrixPolyhedron_iff_exists_pos_weights _ _ C x₀

end EvansSteuerOrderedField

/-! ### 3. Real polyhedra, proper efficiency equivalence, and probability simplices -/

section EvansSteuerReal

/-- On `n → ℝ`, `weightedObj w (fun y ↦ C *ᵥ y) x` equals the dot product `w ⬝ᵥ (C *ᵥ x)`. -/
theorem weightedObj_mulVec_eq_dotProduct {n ι : Type*} [Fintype n] [Fintype ι]
    (w : ι → ℝ) (C : Matrix ι n ℝ) (x : n → ℝ) :
    weightedObj w (fun y ↦ C *ᵥ y) x = w ⬝ᵥ (C *ᵥ x) := by
  rw [weightedObj_apply]; rfl

/-- On `n → ℝ`, `weightedObj w (fun y ↦ C *ᵥ y) x` equals `(w ᵥ* C) ⬝ᵥ x`. -/
theorem weightedObj_mulVec_eq_vecMul_dotProduct {n ι : Type*} [Fintype n] [Fintype ι]
    (w : ι → ℝ) (C : Matrix ι n ℝ) (x : n → ℝ) :
    weightedObj w (fun y ↦ C *ᵥ y) x = (w ᵥ* C) ⬝ᵥ x := by
  rw [weightedObj_mulVec_eq_dotProduct, Matrix.dotProduct_mulVec]

/-- Real `IsMinOn`/`weightedObj` form of the Evans–Steuer positive scalarization theorem on
`A.matrixPolyhedron b`. -/
theorem isEfficient_matrixPolyhedron_iff_exists_pos_weights_isMinOn
    {m n ι : Type*} [Finite m] [Fintype n] [Fintype ι]
    (A : Matrix m n ℝ) (b : m → ℝ) (C : Matrix ι n ℝ) (x₀ : n → ℝ) :
    IsEfficient (A.matrixPolyhedron b) (fun x ↦ C *ᵥ x) x₀ ↔
      x₀ ∈ A.matrixPolyhedron b ∧
        ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
          IsMinOn (weightedObj w (fun x ↦ C *ᵥ x)) (A.matrixPolyhedron b) x₀ := by
  rw [isEfficient_matrixPolyhedron_iff_exists_pos_weights]
  simp only [isMinOn_iff, weightedObj_mulVec_eq_dotProduct]

/-- Real `IsMaxOn`/`weightedObj` form of the Evans–Steuer positive scalarization theorem on
`A.matrixPolyhedron b`. -/
theorem isMaxEfficient_matrixPolyhedron_iff_exists_pos_weights_isMaxOn
    {m n ι : Type*} [Finite m] [Fintype n] [Fintype ι]
    (A : Matrix m n ℝ) (b : m → ℝ) (C : Matrix ι n ℝ) (x₀ : n → ℝ) :
    IsMaxEfficient (A.matrixPolyhedron b) (fun x ↦ C *ᵥ x) x₀ ↔
      x₀ ∈ A.matrixPolyhedron b ∧
        ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
          IsMaxOn (weightedObj w (fun x ↦ C *ᵥ x)) (A.matrixPolyhedron b) x₀ := by
  rw [isMaxEfficient_matrixPolyhedron_iff_exists_pos_weights]
  simp only [isMaxOn_iff, weightedObj_mulVec_eq_dotProduct]

/-- On any real half-space polyhedron `A.matrixPolyhedron b` with linear objective `x ↦ C *ᵥ x`,
Geoffrion proper efficiency coincides with Pareto efficiency. -/
theorem isGeoffrionProperlyEfficient_iff_isEfficient_matrixPolyhedron
    {m n ι : Type*} [Finite m] [Fintype n] [Finite ι]
    (A : Matrix m n ℝ) (b : m → ℝ) (C : Matrix ι n ℝ) (x₀ : n → ℝ) :
    IsGeoffrionProperlyEfficient (A.matrixPolyhedron b) (fun x ↦ C *ᵥ x) x₀ ↔
      IsEfficient (A.matrixPolyhedron b) (fun x ↦ C *ᵥ x) x₀ := by
  let _ := Fintype.ofFinite ι
  refine ⟨fun hG ↦ hG.isEfficient, fun hEff ↦ ?_⟩
  obtain ⟨hx₀, w, hw, hmin⟩ :=
    (isEfficient_matrixPolyhedron_iff_exists_pos_weights_isMinOn A b C x₀).mp hEff
  exact isGeoffrionProperlyEfficient_of_isMinOn_weightedObj hx₀ hw hmin

/-- On any real half-space polyhedron `A.matrixPolyhedron b` with linear objective `x ↦ C *ᵥ x`,
Benson proper efficiency coincides with Pareto efficiency. -/
theorem isBensonProperlyEfficient_iff_isEfficient_matrixPolyhedron
    {m n ι : Type*} [Finite m] [Fintype n] [Finite ι]
    (A : Matrix m n ℝ) (b : m → ℝ) (C : Matrix ι n ℝ) (x₀ : n → ℝ) :
    IsBensonProperlyEfficient (A.matrixPolyhedron b) (fun x ↦ C *ᵥ x) x₀ ↔
      IsEfficient (A.matrixPolyhedron b) (fun x ↦ C *ᵥ x) x₀ := by
  rw [← isGeoffrionProperlyEfficient_iff_isBensonProperlyEfficient,
    isGeoffrionProperlyEfficient_iff_isEfficient_matrixPolyhedron]

private lemma stdSimplexSet_eq_mixedPolyhedron (n : ℕ) :
    stdSimplexSet n =
      {x : Fin n → ℝ |
        (-(1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x ≤ 0 ∧
        (Matrix.of fun (_ : Unit) (_ : Fin n) ↦ (1 : ℝ)) *ᵥ x = fun _ ↦ 1} := by
  ext x
  rw [mem_stdSimplexSet_iff, Set.mem_ofPred_eq]
  refine and_congr ?_ ?_
  · simp [Matrix.neg_mulVec, Pi.le_def]
  · simp [funext_iff, Matrix.mulVec, dotProduct]

/-- **Evans–Steuer simplex scalarization (minimization, `(lam ᵥ* C) ⬝ᵥ x` form).** On the standard
probability simplex `stdSimplexSet n`, `x₀` is Pareto efficient for `x ↦ C *ᵥ x` if and only if
`x₀ ∈ stdSimplexSet n` and `x₀` minimizes `x ↦ (lam ᵥ* C) ⬝ᵥ x` on `stdSimplexSet n` for some
strictly positive weight vector `lam : Fin k → ℝ`. -/
theorem isEfficient_stdSimplexSet_iff_exists_pos_weights {k n : ℕ}
    (C : Matrix (Fin k) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    IsEfficient (stdSimplexSet n) (fun x ↦ C *ᵥ x) x₀ ↔
      x₀ ∈ stdSimplexSet n ∧
        ∃ lam : Fin k → ℝ, (∀ i, 0 < lam i) ∧
          IsMinOn (fun x ↦ (lam ᵥ* C) ⬝ᵥ x) (stdSimplexSet n) x₀ := by
  conv_lhs => rw [stdSimplexSet_eq_mixedPolyhedron n]
  rw [isEfficient_mixedPolyhedron_iff_exists_pos_weights, ← stdSimplexSet_eq_mixedPolyhedron n]
  simp only [isMinOn_iff, Matrix.dotProduct_mulVec]

/-- **Evans–Steuer simplex scalarization (maximization, `(lam ᵥ* C) ⬝ᵥ x` form).** On the standard
probability simplex `stdSimplexSet n`, `x₀` is Pareto maximization-efficient for `x ↦ C *ᵥ x` if
and only if `x₀ ∈ stdSimplexSet n` and `x₀` maximizes `x ↦ (lam ᵥ* C) ⬝ᵥ x` on `stdSimplexSet n`
for some strictly positive weight vector `lam : Fin k → ℝ`. -/
theorem isMaxEfficient_stdSimplexSet_iff_exists_pos_weights {k n : ℕ}
    (C : Matrix (Fin k) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    IsMaxEfficient (stdSimplexSet n) (fun x ↦ C *ᵥ x) x₀ ↔
      x₀ ∈ stdSimplexSet n ∧
        ∃ lam : Fin k → ℝ, (∀ i, 0 < lam i) ∧
          IsMaxOn (fun x ↦ (lam ᵥ* C) ⬝ᵥ x) (stdSimplexSet n) x₀ := by
  conv_lhs => rw [stdSimplexSet_eq_mixedPolyhedron n]
  rw [isMaxEfficient_mixedPolyhedron_iff_exists_pos_weights, ← stdSimplexSet_eq_mixedPolyhedron n]
  simp only [isMaxOn_iff, Matrix.dotProduct_mulVec]

/-- `weightedObj` form of `isEfficient_stdSimplexSet_iff_exists_pos_weights`. -/
theorem isEfficient_stdSimplexSet_iff_exists_pos_weights_weightedObj {k n : ℕ}
    (C : Matrix (Fin k) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    IsEfficient (stdSimplexSet n) (fun x ↦ C *ᵥ x) x₀ ↔
      x₀ ∈ stdSimplexSet n ∧
        ∃ lam : Fin k → ℝ, (∀ i, 0 < lam i) ∧
          IsMinOn (weightedObj lam (fun x ↦ C *ᵥ x)) (stdSimplexSet n) x₀ := by
  rw [isEfficient_stdSimplexSet_iff_exists_pos_weights]
  simp only [isMinOn_iff, weightedObj_mulVec_eq_vecMul_dotProduct]

/-- `weightedObj` form of `isMaxEfficient_stdSimplexSet_iff_exists_pos_weights`. -/
theorem isMaxEfficient_stdSimplexSet_iff_exists_pos_weights_weightedObj {k n : ℕ}
    (C : Matrix (Fin k) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    IsMaxEfficient (stdSimplexSet n) (fun x ↦ C *ᵥ x) x₀ ↔
      x₀ ∈ stdSimplexSet n ∧
        ∃ lam : Fin k → ℝ, (∀ i, 0 < lam i) ∧
          IsMaxOn (weightedObj lam (fun x ↦ C *ᵥ x)) (stdSimplexSet n) x₀ := by
  rw [isMaxEfficient_stdSimplexSet_iff_exists_pos_weights]
  simp only [isMaxOn_iff, weightedObj_mulVec_eq_vecMul_dotProduct]

end EvansSteuerReal

/-! ### 4. Polyhedral witness and compact convex sharpness counterexample -/

section EvansSteuerSharpness

/-- Explicit two-criterion polyhedral witness in `Fin 2 → ℝ` (`P = {x | x ≥ 0, 1 ≤ x₀ + x₁ ≤ 2}`)
exhibiting `xMin = (1/2, 1/2)` that is Pareto efficient and not maximization-efficient alongside
`xMax = (1, 1)` that is Pareto maximization-efficient and not minimization-efficient. -/
private theorem exists_nontrivial_matrixPolyhedron_evans_steuer_witness :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (b : Fin 4 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (xMin xMax : Fin 2 → ℝ),
      IsEfficient (A.matrixPolyhedron b) (fun x ↦ C *ᵥ x) xMin ∧
      ¬ IsEfficient (A.matrixPolyhedron b) (fun x ↦ C *ᵥ x) xMax ∧
      IsMaxEfficient (A.matrixPolyhedron b) (fun x ↦ C *ᵥ x) xMax ∧
      ¬ IsMaxEfficient (A.matrixPolyhedron b) (fun x ↦ C *ᵥ x) xMin := by
  let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun r j ↦
    match r, j with
    | 0, 0 => -1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
    | 2, _ => -1
    | 3, _ => 1
  let b : Fin 4 → ℝ := ![0, 0, -1, 2]
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let xMin : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let xMax : Fin 2 → ℝ := ![1, 1]
  have hxMin_mem : xMin ∈ A.matrixPolyhedron b := by
    rw [Matrix.mem_matrixPolyhedron_iff, Pi.le_def]
    intro r
    fin_cases r <;> norm_num [A, b, xMin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hxMax_mem : xMax ∈ A.matrixPolyhedron b := by
    rw [Matrix.mem_matrixPolyhedron_iff, Pi.le_def]
    intro r
    fin_cases r <;> norm_num [A, b, xMax, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hlt : C *ᵥ xMin < C *ᵥ xMax := by
    simp only [C, Matrix.one_mulVec]
    refine Pi.lt_def.mpr ⟨fun i ↦ ?_, 0, ?_⟩
    · fin_cases i <;> simp [xMin, xMax] <;> norm_num
    · simp [xMin, xMax]; norm_num
  refine ⟨A, b, C, xMin, xMax, ?_, fun hEff ↦ hEff.not_lt hxMin_mem hlt, ?_,
    fun hMax ↦ hMax.not_lt hxMax_mem hlt⟩
  · rw [isEfficient_matrixPolyhedron_iff_exists_pos_weights]
    refine ⟨hxMin_mem, ![1, 1], fun i ↦ by fin_cases i <;> norm_num, fun x hx ↦ ?_⟩
    have hr2 : (A *ᵥ x) 2 ≤ -1 := by
      simpa [b] using (Matrix.mem_matrixPolyhedron_iff.mp hx) 2
    dsimp only [C]
    rw [Matrix.one_mulVec, Matrix.one_mulVec]
    simp only [A, xMin, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hr2 ⊢
    linarith
  · rw [isMaxEfficient_matrixPolyhedron_iff_exists_pos_weights]
    refine ⟨hxMax_mem, ![1, 1], fun i ↦ by fin_cases i <;> norm_num, fun x hx ↦ ?_⟩
    have hr3 : (A *ᵥ x) 3 ≤ 2 := by
      simpa [b] using (Matrix.mem_matrixPolyhedron_iff.mp hx) 3
    dsimp only [C]
    rw [Matrix.one_mulVec, Matrix.one_mulVec]
    simp only [A, xMax, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hr3 ⊢
    linarith

/-- **Sharpness of polyhedrality in Evans–Steuer scalarization.** There exist a nonempty compact
convex set `S ⊆ Fin 2 → ℝ` (the closed Euclidean unit disk) and a point `x₀ ∈ S` (`(-1, 0)`) such
that `x₀` is Pareto efficient on `S` for the linear objective `id`, yet no strictly positive weight
vector `w : Fin 2 → ℝ` makes `x₀` minimize `weightedObj w id` on `S`. -/
theorem exists_isCompact_convex_isEfficient_not_exists_pos_weights :
    ∃ (S : Set (Fin 2 → ℝ)) (x₀ : Fin 2 → ℝ),
      S.Nonempty ∧ IsCompact S ∧ Convex ℝ S ∧
      IsEfficient S id x₀ ∧
      ¬ ∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧ IsMinOn (weightedObj w id) S x₀ := by
  let S : Set (Fin 2 → ℝ) := {v | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}
  have hClosed : IsClosed S := isClosed_le (by fun_prop) continuous_const
  have hSub : S ⊆ Metric.closedBall (0 : Fin 2 → ℝ) 1 := fun v hv ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one,
      Fin.forall_fin_two, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsq : (v 0) ^ 2 + (v 1) ^ 2 ≤ 1 := hv
    exact ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg (v 1)], by nlinarith [sq_nonneg (v 1)]⟩,
      abs_le.mpr ⟨by nlinarith [sq_nonneg (v 0)], by nlinarith [sq_nonneg (v 0)]⟩⟩
  have hComp : IsCompact S := (isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset
    hClosed hSub
  have hConv : Convex ℝ S := fun x hx y hy a b ha hb hab ↦ by
    have hx' : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 := hx
    have hy' : (y 0) ^ 2 + (y 1) ^ 2 ≤ 1 := hy
    change (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 ≤ 1
    have hid : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 =
        a * (a + b) * ((x 0) ^ 2 + (x 1) ^ 2) + b * (a + b) * ((y 0) ^ 2 + (y 1) ^ 2) -
          a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
    rw [hid, hab, mul_one, mul_one]
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), mul_nonneg ha hb]
  refine ⟨S, ![-1, 0], ⟨![-1, 0], isEfficient_unitDisk_negOne_zero.mem⟩, hComp, hConv,
    isEfficient_unitDisk_negOne_zero, ?_⟩
  rintro ⟨w, hw, hmin⟩
  exact not_isGeoffrionProperlyEfficient_unitDisk_negOne_zero
    (isGeoffrionProperlyEfficient_of_isMinOn_weightedObj
      isEfficient_unitDisk_negOne_zero.mem hw hmin)

end EvansSteuerSharpness

end PaperLib.Multiobjective
