module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Group.Pointwise

/-!
# Pontryagin Difference and Minkowski Set Operations

This module develops the Pontryagin (Minkowski) set difference
$X \ominus Y := \{x \in E : \forall y \in Y,\ x + y \in X\}$ on additive types, normed spaces,
and Euclidean spaces, providing the algebraic, lattice-theoretic, functorial, convex-geometric,
topological, and metric ball calculus used in tube-based model predictive control and robust
invariant sets:

1. **Core definition and basic algebraic API**: `Set.pontryaginDiff`, `Set.pontryaginDiff_def`,
   `Set.mem_pontryaginDiff_iff`, `Set.add_mem_of_mem_pontryaginDiff`, empty/universal/singleton/
   insert simplifications, zero-membership contraction `Set.pontryaginDiff_subset_self_of_zero_mem`,
   and left/right/joint monotonicity.
2. **Minkowski-sum Galois adjunction, semigroup iteration, distributivity, and symmetric-set
   helpers**: the exact adjunction `Set.subset_pontryaginDiff_iff_add_subset`
   ($Z \subseteq X \ominus Y \iff Z + Y \subseteq X$), `Set.isGreatest_pontryaginDiff`, unit
   `Set.self_subset_pontryaginDiff_add`, counit `Set.pontryaginDiff_add_subset`, iterated
   Minkowski subtraction (`Set.pontryaginDiff_pontryaginDiff`, `Set.pontryaginDiff_add_right`,
   `Set.pontryaginDiff_pontryaginDiff_add_comm`, `Set.pontryaginDiff_pontryaginDiff_comm`),
   distributivity over intersections and right unions, `Set.zero_mem_pontryaginDiff_iff`, and
   symmetric-difference membership laws.
3. **Convexity, closedness, and compactness**: preservation of convexity
   (`Set.convex_pontryaginDiff`), closedness (`Set.isClosed_pontryaginDiff`), and compactness
   (`Set.isCompact_pontryaginDiff`, `Set.isCompact_pontryaginDiff_of_t2`).
4. **Compatibility with additive maps, linear maps, scalar actions, and matrices**: preimage and
   image laws under `AddHomClass`, `LinearMap`, `LinearEquiv`, nonzero scalar multiplication
   `Set.smul_pontryaginDiff`, and `Matrix.mulVec`.
5. **Closed-ball containment and exact ball erosion**: `Set.singleton_add_closedBall_zero`,
   `Set.vadd_closedBall_zero`, `Set.closedBall_subset_of_mem_pontryaginDiff_closedBall`,
   `Set.mem_pontryaginDiff_closedBall_iff_subset`, `Set.closedBall_subset_closedBall_of_dist_le`,
   exact closed-ball Pontryagin differences (`Set.closedBall_pontryaginDiff_closedBall`,
   `Set.closedBall_pontryaginDiff_closedBall_of_lt`, `Set.pontryaginDiff_closedBall_zero_of_le`,
   `Set.pontryaginDiff_closedBall_zero_eq_empty`), and nested-tube transitivity.
6. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: closed-ball erosion, empty-regime and
   non-compactness sharpness (`Set.witness_closedBall_pontryaginDiff_fin2`,
   `Set.pontryaginDiff_closedBall_two_one`, `Set.pontryaginDiff_closedBall_one_two_eq_empty`,
   `Set.not_isCompact_pontryaginDiff_closedBall_empty`), and strict inclusion
   $(A \ominus B) + B \subset A$ (`Set.witness_pontryaginDiff_add_ssubset_fin2`).

## Main declarations

- `Set.pontryaginDiff`, `Set.pontryaginDiff_def`, `Set.mem_pontryaginDiff_iff`,
  `Set.pontryaginDiff_empty_right`, `Set.empty_pontryaginDiff_of_nonempty`,
  `Set.univ_pontryaginDiff`, `Set.pontryaginDiff_singleton_right`,
  `Set.mem_pontryaginDiff_singleton_right`, `Set.add_mem_of_mem_pontryaginDiff`,
  `Set.pontryaginDiff_singleton_zero`, `Set.pontryaginDiff_zero`,
  `Set.pontryaginDiff_subset_self_of_zero_mem`, `Set.pontryaginDiff_mono_left`,
  `Set.pontryaginDiff_anti_right`, `Set.pontryaginDiff_subset_pontryaginDiff`,
  `Set.pontryaginDiff_insert`, `Set.pontryaginDiff_eq_iInter_preimage`.
- `Set.subset_pontryaginDiff_iff_add_subset`, `Set.pontryaginDiff_add_subset`,
  `Set.add_subset_iff_subset_pontryaginDiff`, `Set.isGreatest_pontryaginDiff`,
  `Set.self_subset_pontryaginDiff_add`, `Set.pontryaginDiff_pontryaginDiff`,
  `Set.pontryaginDiff_add_right`, `Set.pontryaginDiff_pontryaginDiff_add_comm`,
  `Set.pontryaginDiff_pontryaginDiff_comm`, `Set.pontryaginDiff_inter_left`,
  `Set.pontryaginDiff_iInter_left`, `Set.pontryaginDiff_union_right`,
  `Set.pontryaginDiff_iUnion_right`, `Set.zero_mem_pontryaginDiff_iff`,
  `Set.sub_mem_comm_of_neg_mem`, `Set.mem_vadd_iff_sub_mem`,
  `Set.mem_vadd_iff_rev_sub_mem_of_neg_mem`, `Set.mem_of_mem_pontryaginDiff_of_neg_mem`,
  `Set.sub_mem_closedBall_zero_comm`, `Set.mem_closedBall_iff_sub_mem_closedBall_zero`,
  `Set.mem_closedBall_iff_rev_sub_mem_closedBall_zero`.
- `Set.convex_pontryaginDiff`, `Set.isClosed_pontryaginDiff`, `Set.isCompact_pontryaginDiff`,
  `Set.isCompact_pontryaginDiff_of_t2`.
- `Set.preimage_addHom_pontryaginDiff`, `Set.preimage_addHom_pontryaginDiff_subset`,
  `Set.image_addHom_pontryaginDiff_subset`, `Set.preimage_addHom_pontryaginDiff_of_surjective`,
  `Set.image_addHom_pontryaginDiff_of_bijective`, `Set.preimage_linearMap_pontryaginDiff`,
  `Set.preimage_linearMap_pontryaginDiff_subset`,
  `Set.image_linearMap_pontryaginDiff_subset`, `Set.image_linearEquiv_pontryaginDiff`,
  `Set.preimage_linearEquiv_pontryaginDiff`, `Set.smul_pontryaginDiff`,
  `Set.preimage_mulVec_pontryaginDiff`, `Set.preimage_mulVec_pontryaginDiff_subset`,
  `Set.image_mulVec_pontryaginDiff_subset`.
- `Set.singleton_add_closedBall_zero`, `Set.vadd_closedBall_zero`,
  `Set.closedBall_subset_of_mem_pontryaginDiff_closedBall`,
  `Set.mem_pontryaginDiff_closedBall_iff_subset`, `Set.closedBall_subset_closedBall_of_dist_le`,
  `Set.closedBall_pontryaginDiff_closedBall`, `Set.closedBall_pontryaginDiff_closedBall_of_lt`,
  `Set.pontryaginDiff_closedBall_zero_of_le`, `Set.pontryaginDiff_closedBall_zero_eq_empty`,
  `Set.mem_pontryaginDiff_closedBall_trans`, `Set.mem_pontryaginDiff_closedBall_nested`.
- `Set.witness_closedBall_pontryaginDiff_fin2`, `Set.witness_pontryaginDiff_add_ssubset_fin2`,
  `Set.pontryaginDiff_closedBall_two_one`, `Set.pontryaginDiff_closedBall_one_two_eq_empty`,
  `Set.not_isCompact_pontryaginDiff_closedBall_empty`.

## References

- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 1993,
  `doi:10.1017/cbo9780511526282`.
- A. B. Kurzhanski and P. Varaiya, "On Ellipsoidal Techniques for Reachability Analysis. Part I:
  External Approximations", *Optimization Methods and Software* 17 (2002), 177–206,
  `doi:10.1080/1055678021000012426`.
- A. B. Kurzhanski and P. Varaiya, "On Ellipsoidal Techniques for Reachability Analysis. Part II:
  Internal Approximations Box-valued Constraints", *Optimization Methods and Software* 17 (2002),
  207–237, `doi:10.1080/1055678021000012435`.
- D. Q. Mayne, M. M. Seron, and S. V. Raković, "Robust model predictive control of constrained
  linear systems with bounded disturbances", *Automatica* 41 (2005), 219–224,
  `doi:10.1016/j.automatica.2004.08.019`.
- P. J. Goulart, E. C. Kerrigan, and J. M. Maciejowski, "Optimization over state feedback policies
  for robust control with constraints", *Automatica* 42 (2006), 523–533,
  `doi:10.1016/j.automatica.2005.08.023`.
- F. Borrelli, A. Bemporad, and M. Morari, *Predictive Control for Linear and Hybrid Systems*,
  Cambridge University Press, 2017, `doi:10.1017/9781139061759`.
* Kunal Garg, Ryan K. Cosner, Ugo Rosolia, Aaron D. Ames, Dimitra Panagou, *Multi-rate Control
  Design under Input Constraints via Fixed-Time Barrier Functions*, arXiv:2103.03695 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Set

/-! ### 1. Core definition and basic algebraic API -/

section Add

variable {E : Type*} [Add E]

/-- The **Pontryagin (Minkowski) set difference** $X \ominus Y$, consisting of all points $x \in E$
whose translates $x + y$ lie in $X$ for every $y \in Y$. -/
@[expose]
def pontryaginDiff (X Y : Set E) : Set E :=
  {x | ∀ y ∈ Y, x + y ∈ X}

/-- Definitional characterization of `Set.pontryaginDiff`. -/
theorem pontryaginDiff_def (X Y : Set E) :
    X.pontryaginDiff Y = {x | ∀ y ∈ Y, x + y ∈ X} :=
  rfl

/-- Membership characterization for `Set.pontryaginDiff`. -/
@[simp, grind =]
theorem mem_pontryaginDiff_iff {X Y : Set E} {x : E} :
    x ∈ X.pontryaginDiff Y ↔ ∀ y ∈ Y, x + y ∈ X :=
  Iff.rfl

/-- Translation membership from `Set.pontryaginDiff`: if `x ∈ X.pontryaginDiff Y` and `y ∈ Y`,
then `x + y ∈ X`. -/
theorem add_mem_of_mem_pontryaginDiff {X Y : Set E} {x y : E} (hx : x ∈ X.pontryaginDiff Y)
    (hy : y ∈ Y) : x + y ∈ X :=
  hx y hy

/-- Pontryagin difference with the empty set is the universal set. -/
@[simp, grind =]
theorem pontryaginDiff_empty_right (X : Set E) :
    X.pontryaginDiff (∅ : Set E) = Set.univ := by
  ext x
  simp

/-- Pontryagin difference of the empty set by any nonempty set is empty. -/
theorem empty_pontryaginDiff_of_nonempty {Y : Set E} (hY : Y.Nonempty) :
    (∅ : Set E).pontryaginDiff Y = ∅ := by
  ext x
  obtain ⟨y, hy⟩ := hY
  simp only [mem_pontryaginDiff_iff, mem_empty_iff_false, imp_false, iff_false, not_forall,
    not_not]
  exact ⟨y, hy⟩

/-- Pontryagin difference of the universal set by any set is the universal set. -/
@[simp, grind =]
theorem univ_pontryaginDiff (Y : Set E) :
    (Set.univ : Set E).pontryaginDiff Y = Set.univ := by
  ext x
  simp

/-- Pontryagin difference by a singleton `{y}` equals the translation preimage
`(fun x ↦ x + y) ⁻¹' X`. -/
@[simp, grind =]
theorem pontryaginDiff_singleton_right (X : Set E) (y : E) :
    X.pontryaginDiff {y} = (fun x ↦ x + y) ⁻¹' X := by
  ext x
  simp

/-- Elementwise membership in `X.pontryaginDiff {y}`. -/
theorem mem_pontryaginDiff_singleton_right (X : Set E) (x y : E) :
    x ∈ X.pontryaginDiff {y} ↔ x + y ∈ X := by
  simp

/-- Representation of `X.pontryaginDiff Y` as an intersection of translated preimages. -/
theorem pontryaginDiff_eq_iInter_preimage (X Y : Set E) :
    X.pontryaginDiff Y = ⋂ y ∈ Y, (fun x ↦ x + y) ⁻¹' X := by
  ext x
  simp

/-- Contravariant distributivity over insertion in the second argument:
`X.pontryaginDiff (insert y Y) = (fun x ↦ x + y) ⁻¹' X ∩ X.pontryaginDiff Y`. -/
theorem pontryaginDiff_insert (X : Set E) (y : E) (Y : Set E) :
    X.pontryaginDiff (insert y Y) = (fun x ↦ x + y) ⁻¹' X ∩ X.pontryaginDiff Y := by
  ext x
  simp

/-- Monotonicity of `Set.pontryaginDiff` in its first (minuend) argument. -/
theorem pontryaginDiff_mono_left {X₁ X₂ Y : Set E} (hX : X₁ ⊆ X₂) :
    X₁.pontryaginDiff Y ⊆ X₂.pontryaginDiff Y :=
  fun _ hx y hy ↦ hX (hx y hy)

/-- Antitonicity of `Set.pontryaginDiff` in its second (subtrahend) argument. -/
theorem pontryaginDiff_anti_right {X Y₁ Y₂ : Set E} (hY : Y₁ ⊆ Y₂) :
    X.pontryaginDiff Y₂ ⊆ X.pontryaginDiff Y₁ :=
  fun _ hx y hy ↦ hx y (hY hy)

/-- Joint monotonicity of `Set.pontryaginDiff`: covariant in `X` and contravariant in `Y`. -/
theorem pontryaginDiff_subset_pontryaginDiff {X₁ X₂ Y₁ Y₂ : Set E} (hX : X₁ ⊆ X₂)
    (hY : Y₂ ⊆ Y₁) : X₁.pontryaginDiff Y₁ ⊆ X₂.pontryaginDiff Y₂ :=
  fun _ hx y hy ↦ hX (hx y (hY hy))

end Add

section AddZeroClass

variable {E : Type*} [AddZeroClass E]

/-- Pontryagin difference by the singleton `{0}` leaves `X` unchanged. -/
@[grind =]
theorem pontryaginDiff_singleton_zero (X : Set E) :
    X.pontryaginDiff {0} = X := by
  simp

/-- Pontryagin difference by `(0 : Set E)` leaves `X` unchanged. -/
@[simp, grind =]
theorem pontryaginDiff_zero (X : Set E) :
    X.pontryaginDiff (0 : Set E) = X := by
  ext x
  simp

/-- If `0 ∈ Y`, then `X.pontryaginDiff Y ⊆ X`. -/
theorem pontryaginDiff_subset_self_of_zero_mem {X Y : Set E} (hY : (0 : E) ∈ Y) :
    X.pontryaginDiff Y ⊆ X := by
  intro x hx
  simpa using hx 0 hY

/-- Origin membership `0 ∈ X.pontryaginDiff Y` holds if and only if `Y ⊆ X`. -/
theorem zero_mem_pontryaginDiff_iff {X Y : Set E} :
    (0 : E) ∈ X.pontryaginDiff Y ↔ Y ⊆ X := by
  simp [Set.subset_def]

end AddZeroClass

/-! ### 2. Minkowski-sum Galois adjunction, distributivity, and symmetric-set helpers -/

section AdjunctionAndLattice

variable {E : Type*} [Add E]

/-- **Galois adjunction** between Minkowski addition `(· + Y)` and Pontryagin difference
`(·.pontryaginDiff Y)`: `Z ⊆ X.pontryaginDiff Y ↔ Z + Y ⊆ X`. -/
theorem subset_pontryaginDiff_iff_add_subset {X Y Z : Set E} :
    Z ⊆ X.pontryaginDiff Y ↔ Z + Y ⊆ X := by
  rw [Set.add_subset_iff]
  rfl

/-- Minkowski-sum under-approximation: `(X.pontryaginDiff Y) + Y ⊆ X`. -/
theorem pontryaginDiff_add_subset (X Y : Set E) :
    X.pontryaginDiff Y + Y ⊆ X :=
  subset_pontryaginDiff_iff_add_subset.mp Subset.rfl

/-- Convenience direction of the Minkowski–Pontryagin Galois adjunction:
`Z + Y ⊆ X ↔ Z ⊆ X.pontryaginDiff Y`. -/
theorem add_subset_iff_subset_pontryaginDiff {X Y Z : Set E} :
    Z + Y ⊆ X ↔ Z ⊆ X.pontryaginDiff Y :=
  subset_pontryaginDiff_iff_add_subset.symm

/-- `X.pontryaginDiff Y` is the greatest subset `Z` satisfying `Z + Y ⊆ X`. -/
theorem isGreatest_pontryaginDiff (X Y : Set E) :
    IsGreatest {Z : Set E | Z + Y ⊆ X} (X.pontryaginDiff Y) :=
  ⟨pontryaginDiff_add_subset X Y, fun _ hZ ↦ subset_pontryaginDiff_iff_add_subset.mpr hZ⟩

/-- Minkowski-sum Galois adjunction unit: `X ⊆ (X + Y).pontryaginDiff Y`. -/
theorem self_subset_pontryaginDiff_add (X Y : Set E) :
    X ⊆ (X + Y).pontryaginDiff Y :=
  subset_pontryaginDiff_iff_add_subset.mpr Subset.rfl

/-- Left intersection distributivity:
`(X₁ ∩ X₂).pontryaginDiff Y = X₁.pontryaginDiff Y ∩ X₂.pontryaginDiff Y`. -/
theorem pontryaginDiff_inter_left (X₁ X₂ Y : Set E) :
    (X₁ ∩ X₂).pontryaginDiff Y = X₁.pontryaginDiff Y ∩ X₂.pontryaginDiff Y := by
  ext x
  simp only [mem_pontryaginDiff_iff, mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun y hy ↦ (h y hy).1, fun y hy ↦ (h y hy).2⟩,
    fun h y hy ↦ ⟨h.1 y hy, h.2 y hy⟩⟩

/-- Indexed left intersection distributivity:
`(⋂ i, X i).pontryaginDiff Y = ⋂ i, (X i).pontryaginDiff Y`. -/
theorem pontryaginDiff_iInter_left {ι : Sort*} (X : ι → Set E) (Y : Set E) :
    (⋂ i, X i).pontryaginDiff Y = ⋂ i, (X i).pontryaginDiff Y := by
  ext x
  simp only [mem_pontryaginDiff_iff, mem_iInter]
  exact ⟨fun h i y hy ↦ h y hy i, fun h y hy i ↦ h i y hy⟩

/-- Right union distributivity:
`X.pontryaginDiff (Y₁ ∪ Y₂) = X.pontryaginDiff Y₁ ∩ X.pontryaginDiff Y₂`. -/
theorem pontryaginDiff_union_right (X Y₁ Y₂ : Set E) :
    X.pontryaginDiff (Y₁ ∪ Y₂) = X.pontryaginDiff Y₁ ∩ X.pontryaginDiff Y₂ := by
  ext x
  simp only [mem_pontryaginDiff_iff, mem_union, mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun y hy ↦ h y (Or.inl hy), fun y hy ↦ h y (Or.inr hy)⟩,
    fun h y hy ↦ hy.elim (h.1 y) (h.2 y)⟩

/-- Indexed right union distributivity:
`X.pontryaginDiff (⋃ i, Y i) = ⋂ i, X.pontryaginDiff (Y i)`. -/
theorem pontryaginDiff_iUnion_right {ι : Sort*} (X : Set E) (Y : ι → Set E) :
    X.pontryaginDiff (⋃ i, Y i) = ⋂ i, X.pontryaginDiff (Y i) := by
  ext x
  simp only [mem_pontryaginDiff_iff, mem_iUnion, mem_iInter]
  exact ⟨fun h i y hy ↦ h y ⟨i, hy⟩, fun h y ⟨i, hy⟩ ↦ h i y hy⟩

end AdjunctionAndLattice

section AddSemigroup

variable {E : Type*} [AddSemigroup E]

/-- Iterated Pontryagin difference in an additive semigroup:
`(X.pontryaginDiff Y).pontryaginDiff Z = X.pontryaginDiff (Z + Y)`. -/
theorem pontryaginDiff_pontryaginDiff (X Y Z : Set E) :
    (X.pontryaginDiff Y).pontryaginDiff Z = X.pontryaginDiff (Z + Y) := by
  ext x
  simp only [mem_pontryaginDiff_iff, mem_add]
  constructor
  · rintro h _ ⟨z, hz, y, hy, rfl⟩
    simpa only [add_assoc] using h z hz y hy
  · intro h z hz y hy
    have hzy := h (z + y) ⟨z, hz, y, hy, rfl⟩
    rwa [← add_assoc] at hzy

end AddSemigroup

section AddCommSemigroup

variable {E : Type*} [AddCommSemigroup E]

/-- Iterated Pontryagin difference by a Minkowski sum:
`X.pontryaginDiff (Y₁ + Y₂) = (X.pontryaginDiff Y₁).pontryaginDiff Y₂`. -/
theorem pontryaginDiff_add_right (X Y₁ Y₂ : Set E) :
    X.pontryaginDiff (Y₁ + Y₂) = (X.pontryaginDiff Y₁).pontryaginDiff Y₂ := by
  ext x
  simp only [mem_pontryaginDiff_iff, mem_add]
  constructor
  · intro h y₂ hy₂ y₁ hy₁
    rw [add_assoc, add_comm y₂ y₁]
    exact h (y₁ + y₂) ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  · rintro h w ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [add_comm y₁ y₂, ← add_assoc]
    exact h y₂ hy₂ y₁ hy₁

/-- Iterated Pontryagin difference in a commutative additive semigroup:
`(X.pontryaginDiff Y).pontryaginDiff Z = X.pontryaginDiff (Y + Z)`. -/
theorem pontryaginDiff_pontryaginDiff_add_comm (X Y Z : Set E) :
    (X.pontryaginDiff Y).pontryaginDiff Z = X.pontryaginDiff (Y + Z) := by
  rw [pontryaginDiff_pontryaginDiff, add_comm Z Y]

/-- Commutativity of successive Pontryagin differences in a commutative additive semigroup:
`(X.pontryaginDiff Y).pontryaginDiff Z = (X.pontryaginDiff Z).pontryaginDiff Y`. -/
theorem pontryaginDiff_pontryaginDiff_comm (X Y Z : Set E) :
    (X.pontryaginDiff Y).pontryaginDiff Z = (X.pontryaginDiff Z).pontryaginDiff Y := by
  rw [pontryaginDiff_pontryaginDiff, pontryaginDiff_pontryaginDiff, add_comm]

end AddCommSemigroup

section SymmetricSet

variable {E : Type*} [AddCommGroup E]

/-- For any negation-invariant set `C`, `z - x ∈ C ↔ x - z ∈ C`. -/
theorem sub_mem_comm_of_neg_mem {C : Set E} (hC : ∀ w ∈ C, -w ∈ C) {x z : E} :
    z - x ∈ C ↔ x - z ∈ C :=
  ⟨fun h ↦ by simpa only [neg_sub] using hC _ h,
   fun h ↦ by simpa only [neg_sub] using hC _ h⟩

/-- Translation membership `x ∈ z +ᵥ C` holds if and only if `x - z ∈ C`. -/
theorem mem_vadd_iff_sub_mem {C : Set E} {x z : E} :
    x ∈ z +ᵥ C ↔ x - z ∈ C := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]

/-- For a negation-invariant set `C`, `x ∈ z +ᵥ C` holds if and only if `z - x ∈ C`. -/
theorem mem_vadd_iff_rev_sub_mem_of_neg_mem {C : Set E} (hC : ∀ w ∈ C, -w ∈ C) {x z : E} :
    x ∈ z +ᵥ C ↔ z - x ∈ C :=
  mem_vadd_iff_sub_mem.trans (sub_mem_comm_of_neg_mem hC).symm

/-- If `0 ∈ C` and `C` is negation-invariant, then every `z ∈ X.pontryaginDiff C` lies in `X`
and satisfies `z - x ∈ C → x ∈ X` (equivalently `x - z ∈ C → x ∈ X`). -/
theorem mem_of_mem_pontryaginDiff_of_neg_mem {X C : Set E} (h0 : (0 : E) ∈ C)
    (hC : ∀ w ∈ C, -w ∈ C) {z : E} (hz : z ∈ X.pontryaginDiff C) :
    z ∈ X ∧ ∀ x, z - x ∈ C → x ∈ X := by
  refine ⟨pontryaginDiff_subset_self_of_zero_mem h0 hz, fun x hzx ↦ ?_⟩
  have hxz : x - z ∈ C := (sub_mem_comm_of_neg_mem hC).mp hzx
  simpa using hz (x - z) hxz

end SymmetricSet

section SymmetricBall

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Symmetry of the centered closed ball `{x | ‖x‖ ≤ c}` under subtracting in either order. -/
theorem sub_mem_closedBall_zero_comm {c : ℝ} {x z : E} :
    z - x ∈ Metric.closedBall (0 : E) c ↔ x - z ∈ Metric.closedBall (0 : E) c :=
  sub_mem_comm_of_neg_mem fun w hw ↦ by simpa using hw

/-- `x ∈ Metric.closedBall z c` if and only if `x - z ∈ Metric.closedBall 0 c`. -/
theorem mem_closedBall_iff_sub_mem_closedBall_zero {c : ℝ} {x z : E} :
    x ∈ Metric.closedBall z c ↔ x - z ∈ Metric.closedBall (0 : E) c := by
  simp [Metric.mem_closedBall, dist_eq_norm]

/-- `x ∈ Metric.closedBall z c` if and only if `z - x ∈ Metric.closedBall 0 c`. -/
theorem mem_closedBall_iff_rev_sub_mem_closedBall_zero {c : ℝ} {x z : E} :
    x ∈ Metric.closedBall z c ↔ z - x ∈ Metric.closedBall (0 : E) c :=
  mem_closedBall_iff_sub_mem_closedBall_zero.trans sub_mem_closedBall_zero_comm.symm

end SymmetricBall

/-! ### 3. Convexity, topological closure, and compactness -/

section Convex

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Pontryagin difference preserves `ℝ`-convexity of the first argument for arbitrary `Y`. -/
theorem convex_pontryaginDiff {X : Set E} (Y : Set E) (hX : Convex ℝ X) :
    Convex ℝ (X.pontryaginDiff Y) := by
  rw [pontryaginDiff_eq_iInter_preimage]
  exact convex_iInter₂ fun y _ ↦ hX.translate_preimage_left y

end Convex

section Topological

variable {E : Type*} [Add E] [TopologicalSpace E] [ContinuousAdd E]

/-- Pontryagin difference preserves closedness of the first argument for arbitrary `Y`. -/
theorem isClosed_pontryaginDiff {X : Set E} (Y : Set E) (hX : IsClosed X) :
    IsClosed (X.pontryaginDiff Y) := by
  rw [pontryaginDiff_eq_iInter_preimage]
  exact isClosed_biInter fun y _ ↦ hX.preimage (continuous_id.add continuous_const)

end Topological

section Compact

variable {E : Type*} [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- If `X` is closed and compact and `Y` is nonempty, then `X.pontryaginDiff Y` is compact. -/
theorem isCompact_pontryaginDiff {X Y : Set E} (hXc : IsClosed X) (hXk : IsCompact X)
    (hY : Y.Nonempty) : IsCompact (X.pontryaginDiff Y) := by
  obtain ⟨y₀, hy₀⟩ := hY
  have hsub : X.pontryaginDiff Y ⊆ (fun x ↦ x + y₀) ⁻¹' X := fun x hx ↦ hx y₀ hy₀
  have hcomp : IsCompact ((fun x ↦ x + y₀) ⁻¹' X) :=
    (Homeomorph.addRight y₀).isCompact_preimage.mpr hXk
  exact hcomp.of_isClosed_subset (isClosed_pontryaginDiff Y hXc) hsub

/-- If `X` is compact in a Hausdorff topological additive group and `Y` is nonempty, then
`X.pontryaginDiff Y` is compact. -/
theorem isCompact_pontryaginDiff_of_t2 [T2Space E] {X Y : Set E} (hXk : IsCompact X)
    (hY : Y.Nonempty) : IsCompact (X.pontryaginDiff Y) :=
  isCompact_pontryaginDiff hXk.isClosed hXk hY

end Compact

/-! ### 4. Compatibility with additive maps, linear maps, scalar actions, and matrices -/

section AddHom

variable {E F G : Type*} [Add E] [Add F] [FunLike G E F] [AddHomClass G E F]

/-- Preimage of a Pontryagin difference by an image under an additive map:
`f ⁻¹' (A.pontryaginDiff (f '' B)) = (f ⁻¹' A).pontryaginDiff B`. -/
theorem preimage_addHom_pontryaginDiff (f : G) (A : Set F) (B : Set E) :
    f ⁻¹' (A.pontryaginDiff (f '' B)) = (f ⁻¹' A).pontryaginDiff B := by
  ext x
  simp [map_add]

/-- Preimage inclusion for an additive map:
`f ⁻¹' (A.pontryaginDiff B) ⊆ (f ⁻¹' A).pontryaginDiff (f ⁻¹' B)`. -/
theorem preimage_addHom_pontryaginDiff_subset (f : G) (A B : Set F) :
    f ⁻¹' (A.pontryaginDiff B) ⊆ (f ⁻¹' A).pontryaginDiff (f ⁻¹' B) := by
  intro x hx b hb
  rw [mem_preimage, map_add]
  exact hx (f b) hb

/-- Forward image inclusion for an additive map:
`f '' (A.pontryaginDiff B) ⊆ (f '' A).pontryaginDiff (f '' B)`. -/
theorem image_addHom_pontryaginDiff_subset (f : G) (A B : Set E) :
    f '' (A.pontryaginDiff B) ⊆ (f '' A).pontryaginDiff (f '' B) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨b, hb, rfl⟩
  exact ⟨x + b, hx b hb, map_add f x b⟩

/-- Preimage equality for a surjective additive map:
`f ⁻¹' (A.pontryaginDiff B) = (f ⁻¹' A).pontryaginDiff (f ⁻¹' B)`. -/
theorem preimage_addHom_pontryaginDiff_of_surjective {f : G} (hf : Function.Surjective f)
    (A B : Set F) :
    f ⁻¹' (A.pontryaginDiff B) = (f ⁻¹' A).pontryaginDiff (f ⁻¹' B) := by
  refine Subset.antisymm (preimage_addHom_pontryaginDiff_subset f A B) fun x hx b hb ↦ ?_
  obtain ⟨c, rfl⟩ := hf b
  have hxc := hx c hb
  rwa [mem_preimage, map_add] at hxc

/-- Forward image equality for a bijective additive map:
`f '' (A.pontryaginDiff B) = (f '' A).pontryaginDiff (f '' B)`. -/
theorem image_addHom_pontryaginDiff_of_bijective {f : G} (hf : Function.Bijective f)
    (A B : Set E) :
    f '' (A.pontryaginDiff B) = (f '' A).pontryaginDiff (f '' B) := by
  refine Subset.antisymm (image_addHom_pontryaginDiff_subset f A B) fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := hf.surjective y
  refine ⟨x, fun b hb ↦ ?_, rfl⟩
  have hxy := hy (f b) ⟨b, hb, rfl⟩
  rw [← map_add] at hxy
  rcases hxy with ⟨a, ha, haeq⟩
  rwa [← hf.injective haeq]

end AddHom

section LinearMap

variable {R E F : Type*} [Semiring R] [AddCommMonoid E] [AddCommMonoid F]
  [Module R E] [Module R F]

/-- Preimage of a Pontryagin difference by a linear image:
`f ⁻¹' (A.pontryaginDiff (f '' B)) = (f ⁻¹' A).pontryaginDiff B`. -/
theorem preimage_linearMap_pontryaginDiff (f : E →ₗ[R] F) (A : Set F) (B : Set E) :
    f ⁻¹' (A.pontryaginDiff (f '' B)) = (f ⁻¹' A).pontryaginDiff B :=
  preimage_addHom_pontryaginDiff f A B

/-- Preimage inclusion under a linear map:
`f ⁻¹' (A.pontryaginDiff B) ⊆ (f ⁻¹' A).pontryaginDiff (f ⁻¹' B)`. -/
theorem preimage_linearMap_pontryaginDiff_subset (f : E →ₗ[R] F) (A B : Set F) :
    f ⁻¹' (A.pontryaginDiff B) ⊆ (f ⁻¹' A).pontryaginDiff (f ⁻¹' B) :=
  preimage_addHom_pontryaginDiff_subset f A B

/-- Forward image inclusion under a linear map:
`f '' (A.pontryaginDiff B) ⊆ (f '' A).pontryaginDiff (f '' B)`. -/
theorem image_linearMap_pontryaginDiff_subset (f : E →ₗ[R] F) (A B : Set E) :
    f '' (A.pontryaginDiff B) ⊆ (f '' A).pontryaginDiff (f '' B) :=
  image_addHom_pontryaginDiff_subset f A B

/-- Forward image equality under a linear equivalence:
`e '' (A.pontryaginDiff B) = (e '' A).pontryaginDiff (e '' B)`. -/
theorem image_linearEquiv_pontryaginDiff (e : E ≃ₗ[R] F) (A B : Set E) :
    e '' (A.pontryaginDiff B) = (e '' A).pontryaginDiff (e '' B) :=
  image_addHom_pontryaginDiff_of_bijective e.bijective A B

/-- Preimage equality under a linear equivalence:
`e ⁻¹' (A.pontryaginDiff B) = (e ⁻¹' A).pontryaginDiff (e ⁻¹' B)`. -/
theorem preimage_linearEquiv_pontryaginDiff (e : E ≃ₗ[R] F) (A B : Set F) :
    e ⁻¹' (A.pontryaginDiff B) = (e ⁻¹' A).pontryaginDiff (e ⁻¹' B) :=
  preimage_addHom_pontryaginDiff_of_surjective e.surjective A B

end LinearMap

section ScalarAction

/-- Exact scaling equivariance for nonzero scalars in a module over a division semiring:
`c • (A.pontryaginDiff B) = (c • A).pontryaginDiff (c • B)`. -/
theorem smul_pontryaginDiff {R E : Type*} [DivisionSemiring R] [AddCommMonoid E] [Module R E]
    {c : R} (hc : c ≠ 0) (A B : Set E) :
    c • (A.pontryaginDiff B) = (c • A).pontryaginDiff (c • B) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← smul_add]
    exact smul_mem_smul_set (hx b hb)
  · intro y hy
    refine ⟨c⁻¹ • y, fun b hb ↦ ?_, smul_inv_smul₀ hc y⟩
    rcases hy (c • b) (smul_mem_smul_set hb) with ⟨a, ha, haeq⟩
    have hinv := congrArg (c⁻¹ • ·) haeq
    rw [smul_add, inv_smul_smul₀ hc, inv_smul_smul₀ hc] at hinv
    exact hinv ▸ ha

end ScalarAction

section MatrixMulVec

open scoped Matrix

variable {R m n : Type*} [Semiring R] [Fintype n]

/-- Preimage of a Pontryagin difference by a matrix image `(fun x ↦ M *ᵥ x) '' B`:
`(fun x ↦ M *ᵥ x) ⁻¹' (A.pontryaginDiff ((fun x ↦ M *ᵥ x) '' B)) =`
`((fun x ↦ M *ᵥ x) ⁻¹' A).pontryaginDiff B`. -/
theorem preimage_mulVec_pontryaginDiff (M : Matrix m n R) (A : Set (m → R)) (B : Set (n → R)) :
    (fun x ↦ M *ᵥ x) ⁻¹' (A.pontryaginDiff ((fun x ↦ M *ᵥ x) '' B)) =
      ((fun x ↦ M *ᵥ x) ⁻¹' A).pontryaginDiff B := by
  ext x
  simp [Matrix.mulVec_add]

/-- Preimage inclusion under matrix multiplication `fun x ↦ M *ᵥ x`. -/
theorem preimage_mulVec_pontryaginDiff_subset (M : Matrix m n R) (A B : Set (m → R)) :
    (fun x ↦ M *ᵥ x) ⁻¹' (A.pontryaginDiff B) ⊆
      ((fun x ↦ M *ᵥ x) ⁻¹' A).pontryaginDiff ((fun x ↦ M *ᵥ x) ⁻¹' B) := by
  intro x hx b hb
  rw [mem_preimage, Matrix.mulVec_add]
  exact hx (M *ᵥ b) hb

/-- Forward image inclusion under matrix multiplication `fun x ↦ M *ᵥ x`. -/
theorem image_mulVec_pontryaginDiff_subset (M : Matrix m n R) (A B : Set (n → R)) :
    (fun x ↦ M *ᵥ x) '' (A.pontryaginDiff B) ⊆
      ((fun x ↦ M *ᵥ x) '' A).pontryaginDiff ((fun x ↦ M *ᵥ x) '' B) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨b, hb, rfl⟩
  exact ⟨x + b, hx b hb, Matrix.mulVec_add M x b⟩

end MatrixMulVec

/-! ### 5. Normed closed-ball containment and exact Pontryagin difference of closed balls -/

section PseudoMetric

variable {E : Type*} [PseudoMetricSpace E]

/-- Containment of closed balls via center distance and radius margin: if `dist z₁ z₂ ≤ d - c`,
then `Metric.closedBall z₁ c ⊆ Metric.closedBall z₂ d`. -/
theorem closedBall_subset_closedBall_of_dist_le {z₁ z₂ : E} {c d : ℝ}
    (h : dist z₁ z₂ ≤ d - c) :
    Metric.closedBall z₁ c ⊆ Metric.closedBall z₂ d :=
  Metric.closedBall_subset_closedBall' (by linarith)

end PseudoMetric

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Minkowski sum of a singleton `{z}` with a centered closed ball equals the translated
closed ball `Metric.closedBall z r`. -/
theorem singleton_add_closedBall_zero (z : E) (r : ℝ) :
    {z} + Metric.closedBall (0 : E) r = Metric.closedBall z r :=
  _root_.singleton_add_closedBall_zero r z

/-- Vector translation `z +ᵥ Metric.closedBall 0 r` equals `Metric.closedBall z r`. -/
theorem vadd_closedBall_zero (z : E) (r : ℝ) :
    z +ᵥ Metric.closedBall (0 : E) r = Metric.closedBall z r :=
  _root_.vadd_closedBall_zero r z

/-- Membership `z ∈ X.pontryaginDiff (Metric.closedBall 0 r)` is equivalent to
`Metric.closedBall z r ⊆ X`. -/
theorem mem_pontryaginDiff_closedBall_iff_subset {X : Set E} {z : E} {r : ℝ} :
    z ∈ X.pontryaginDiff (Metric.closedBall (0 : E) r) ↔ Metric.closedBall z r ⊆ X := by
  rw [← singleton_subset_iff, subset_pontryaginDiff_iff_add_subset,
    Set.singleton_add_closedBall_zero]

/-- If `z ∈ X.pontryaginDiff (Metric.closedBall 0 r)`, then `Metric.closedBall z r ⊆ X`. -/
theorem closedBall_subset_of_mem_pontryaginDiff_closedBall {X : Set E} {z : E} {r : ℝ}
    (hz : z ∈ X.pontryaginDiff (Metric.closedBall (0 : E) r)) :
    Metric.closedBall z r ⊆ X :=
  mem_pontryaginDiff_closedBall_iff_subset.mp hz

/-- Tube-MPC nested-ball transitivity: if `0 ≤ c`, `X_T ⊆ X.pontryaginDiff (closedBall 0 d)`,
and `z ∈ X_T.pontryaginDiff (closedBall 0 c)`, then `closedBall z c ⊆ X_T` and
`closedBall z d ⊆ X`. -/
theorem mem_pontryaginDiff_closedBall_trans {X X_T : Set E} {z : E} {c d : ℝ} (hc : 0 ≤ c)
    (hXT : X_T ⊆ X.pontryaginDiff (Metric.closedBall (0 : E) d))
    (hz : z ∈ X_T.pontryaginDiff (Metric.closedBall (0 : E) c)) :
    Metric.closedBall z c ⊆ X_T ∧ Metric.closedBall z d ⊆ X := by
  have hz_XT : z ∈ X_T := pontryaginDiff_subset_self_of_zero_mem (Metric.mem_closedBall_self hc) hz
  exact ⟨closedBall_subset_of_mem_pontryaginDiff_closedBall hz,
    closedBall_subset_of_mem_pontryaginDiff_closedBall (hXT hz_XT)⟩

/-- Nested-ball chain corollary with `c ≤ d`: in addition to `closedBall z c ⊆ X_T` and
`closedBall z d ⊆ X`, we obtain `closedBall z c ⊆ closedBall z d`. -/
theorem mem_pontryaginDiff_closedBall_nested {X X_T : Set E} {z : E} {c d : ℝ} (hc : 0 ≤ c)
    (hcd : c ≤ d) (hXT : X_T ⊆ X.pontryaginDiff (Metric.closedBall (0 : E) d))
    (hz : z ∈ X_T.pontryaginDiff (Metric.closedBall (0 : E) c)) :
    Metric.closedBall z c ⊆ X_T ∧
      Metric.closedBall z c ⊆ Metric.closedBall z d ∧
      Metric.closedBall z d ⊆ X := by
  obtain ⟨hc_sub, hd_sub⟩ := mem_pontryaginDiff_closedBall_trans hc hXT hz
  exact ⟨hc_sub, Metric.closedBall_subset_closedBall hcd, hd_sub⟩

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_add_radial_of_ne {u : E} (hu : u ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    let y : E := (r / ‖u‖) • u
    ‖y‖ = r ∧ ‖u + y‖ = ‖u‖ + r := by
  intro y
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hy_norm : ‖y‖ = r := by
    dsimp [y]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hu_pos.le),
      div_mul_cancel₀ _ hu_pos.ne']
  have hsum : u + y = (1 + r / ‖u‖) • u := by
    dsimp [y]
    rw [add_smul, one_smul]
  have hsum_norm : ‖u + y‖ = ‖u‖ + r := by
    have hcoeff : 0 ≤ 1 + r / ‖u‖ := add_nonneg zero_le_one (div_nonneg hr hu_pos.le)
    rw [hsum, norm_smul, Real.norm_of_nonneg hcoeff, add_mul, one_mul,
      div_mul_cancel₀ _ hu_pos.ne']
  exact ⟨hy_norm, hsum_norm⟩

/-- Exact Pontryagin difference of closed balls in a real normed space: for `0 ≤ r` and `r ≤ R`,
`(Metric.closedBall a R).pontryaginDiff (Metric.closedBall 0 r) = Metric.closedBall a (R - r)`. -/
theorem closedBall_pontryaginDiff_closedBall (a : E) {R r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    (Metric.closedBall a R).pontryaginDiff (Metric.closedBall (0 : E) r) =
      Metric.closedBall a (R - r) := by
  ext x
  rw [mem_pontryaginDiff_iff, Metric.mem_closedBall]
  constructor
  · intro hx
    by_cases hxa : x = a
    · subst hxa
      simpa [dist_self] using sub_nonneg.mpr hrR
    · have hne : x - a ≠ 0 := sub_ne_zero.mpr hxa
      obtain ⟨hy_norm, hsum_norm⟩ := norm_add_radial_of_ne hne hr
      have hx_mem := hx ((r / ‖x - a‖) • (x - a)) (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hy_norm.le)
      rw [Metric.mem_closedBall, dist_eq_norm] at hx_mem
      have heq : x + (r / ‖x - a‖) • (x - a) - a = (x - a) + (r / ‖x - a‖) • (x - a) := by
        abel
      rw [heq, hsum_norm] at hx_mem
      rw [dist_eq_norm]
      linarith
  · intro hx y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htri : ‖x + y - a‖ ≤ ‖x - a‖ + ‖y‖ := by
      have heq : x + y - a = (x - a) + y := by abel
      rw [heq]
      exact norm_add_le _ _
    rw [dist_eq_norm] at hx
    linarith

/-- Empty regime of closed-ball Pontryagin difference in a nontrivial real normed space: if
`R < r` and `0 ≤ r`, then `(Metric.closedBall a R).pontryaginDiff (Metric.closedBall 0 r) = ∅`. -/
theorem closedBall_pontryaginDiff_closedBall_of_lt [Nontrivial E] (a : E) {R r : ℝ}
    (hRr : R < r) (hr : 0 ≤ r) :
    (Metric.closedBall a R).pontryaginDiff (Metric.closedBall (0 : E) r) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  by_cases hxa : x = a
  · subst hxa
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let y : E := (r / ‖v‖) • v
    have hy_norm : ‖y‖ = r := by
      dsimp [y]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hv_pos.le),
        div_mul_cancel₀ _ hv_pos.ne']
    have hmem := hx y (by rw [Metric.mem_closedBall, dist_zero_right]; exact hy_norm.le)
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hy_norm] at hmem
    linarith
  · have hne : x - a ≠ 0 := sub_ne_zero.mpr hxa
    obtain ⟨hy_norm, hsum_norm⟩ := norm_add_radial_of_ne hne hr
    have hmem := hx ((r / ‖x - a‖) • (x - a)) (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hy_norm.le)
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have heq : x + (r / ‖x - a‖) • (x - a) - a = (x - a) + (r / ‖x - a‖) • (x - a) := by
      abel
    rw [heq, hsum_norm] at hmem
    have hnn : 0 ≤ ‖x - a‖ := norm_nonneg _
    linarith

/-- Exact Pontryagin difference of origin-centered closed balls when `0 ≤ r ≤ R`:
`(Metric.closedBall (0 : E) R).pontryaginDiff (Metric.closedBall 0 r) =`
`Metric.closedBall 0 (R - r)`. -/
theorem pontryaginDiff_closedBall_zero_of_le (R r : ℝ) (hr : 0 ≤ r) (hrR : r ≤ R) :
    (Metric.closedBall (0 : E) R).pontryaginDiff (Metric.closedBall 0 r) =
      Metric.closedBall 0 (R - r) :=
  closedBall_pontryaginDiff_closedBall (0 : E) hr hrR

/-- In any nontrivial real normed space, subtracting a closed ball of radius `r ≥ 0` from a
strictly smaller closed ball of radius `R < r` yields `∅`. -/
theorem pontryaginDiff_closedBall_zero_eq_empty [Nontrivial E] (R r : ℝ) (hr : 0 ≤ r)
    (hRr : R < r) :
    (Metric.closedBall (0 : E) R).pontryaginDiff (Metric.closedBall 0 r) = ∅ :=
  closedBall_pontryaginDiff_closedBall_of_lt (0 : E) hRr hr

end Normed

/-! ### 6. Concrete `EuclideanSpace ℝ (Fin 2)` positive and negative witnesses -/

section Witnesses

private lemma fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Concrete closed-ball Pontryagin difference witness on `EuclideanSpace ℝ (Fin 2)`:
for center `a = (1, 2)`, `(closedBall a 5).pontryaginDiff (closedBall 0 2) = closedBall a 3`,
`(4, 2)` belongs to the difference while `(5, 2)` does not, and for `R = 1 < 2 = r` the
difference is empty. -/
theorem witness_closedBall_pontryaginDiff_fin2 :
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let pIn : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 2]
    let pOut : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 2]
    (Metric.closedBall a 5).pontryaginDiff (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) =
        Metric.closedBall a 3 ∧
      pIn ∈ (Metric.closedBall a 5).pontryaginDiff
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) ∧
      pOut ∉ (Metric.closedBall a 5).pontryaginDiff
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) ∧
      (Metric.closedBall a 1).pontryaginDiff
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) = ∅ := by
  intro a pIn pOut
  have hEq :
      (Metric.closedBall a 5).pontryaginDiff
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) =
        Metric.closedBall a 3 := by
    simpa only [show (5 : ℝ) - 2 = 3 by norm_num] using
      closedBall_pontryaginDiff_closedBall a (R := 5) (r := 2) (by norm_num) (by norm_num)
  have hIn : pIn ∈ Metric.closedBall a 3 := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      fin2_norm_sq]
    simp only [PiLp.sub_apply, pIn, a, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hOut : pOut ∉ Metric.closedBall a 3 := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      fin2_norm_sq]
    simp only [PiLp.sub_apply, pOut, a, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hEmpty := closedBall_pontryaginDiff_closedBall_of_lt a (R := 1) (r := 2)
    (by norm_num) (by norm_num)
  exact ⟨hEq, hEq ▸ hIn, fun h ↦ hOut (hEq ▸ h), hEmpty⟩

/-- Strict-inclusion witness on `EuclideanSpace ℝ (Fin 2)`: for the nonconvex union
`A = closedBall 0 2 ∪ {(4, 0)}` and `B = closedBall 0 1`, the Pontryagin difference
`A.pontryaginDiff B` equals `closedBall 0 1` (hence is nonempty), and `(A.pontryaginDiff B) + B`
is strictly contained in `A` (`(4, 0) ∈ A \ ((A.pontryaginDiff B) + B)`). -/
theorem witness_pontryaginDiff_add_ssubset_fin2 :
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
    let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2 ∪ {p}
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    (A.pontryaginDiff B).Nonempty ∧
      A.pontryaginDiff B = Metric.closedBall 0 1 ∧
      A.pontryaginDiff B + B ⊂ A := by
  intro p A B
  have hBall_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ A.pontryaginDiff B := by
    intro x hx y hy
    left
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy ⊢
    exact (norm_add_le x y).trans (by linarith)
  have hNe : (A.pontryaginDiff B).Nonempty :=
    ⟨0, hBall_sub (Metric.mem_closedBall_self zero_le_one)⟩
  have hp_norm : ‖p‖ = 4 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), fin2_norm_sq]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hSub_ball : A.pontryaginDiff B ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro x hx
    by_contra hx_not
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx_not
    have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx_not
      linarith
    obtain ⟨hy_norm, hsum_norm⟩ := norm_add_radial_of_ne hx_ne zero_le_one
    let y : EuclideanSpace ℝ (Fin 2) := (1 / ‖x‖) • x
    have hyB : y ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hy_norm.le
    have hxyA : x + y ∈ A := hx y hyB
    have hxy_gt : 2 < ‖x + y‖ := by
      dsimp [y]
      rw [hsum_norm]
      linarith
    have hxy_notBall : x + y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le]
      exact hxy_gt
    have hxy_eq_p : x + y = p := by
      rcases hxyA with h1 | h2
      · exact (hxy_notBall h1).elim
      · exact h2
    have hnorm_x_eq : ‖x‖ = 3 := by
      have h1 : ‖x‖ + 1 = ‖x + y‖ := by dsimp [y]; exact hsum_norm.symm
      have h2 : ‖x + y‖ = 4 := hxy_eq_p ▸ hp_norm
      linarith [h1, h2]
    have hx1 : x 1 = 0 := by
      have hcoord : (1 + 1 / ‖x‖) * x 1 = p 1 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxy_eq_p
        simpa [y, add_mul] using this
      have hp1 : p 1 = 0 := by simp [p]
      rw [hp1] at hcoord
      have hpos : 0 < 1 + 1 / ‖x‖ := by positivity
      exact (mul_eq_zero.mp hcoord).resolve_left hpos.ne'
    have hx0_nonneg : 0 ≤ x 0 := by
      have hcoord : (1 + 1 / ‖x‖) * x 0 = p 0 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxy_eq_p
        simpa [y, add_mul] using this
      have hp0 : p 0 = 4 := by simp [p]
      have hpos : 0 < 1 + 1 / ‖x‖ := by positivity
      nlinarith
    have hx0_eq : x 0 = 3 := by
      have hsq : x 0 ^ 2 = 3 ^ 2 := by
        have hnsq := fin2_norm_sq x
        rw [hnorm_x_eq, hx1] at hnsq
        linarith
      nlinarith
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hw_norm : ‖w‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, fin2_norm_sq]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hwB : w ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right, hw_norm]
    have hxwA : x + w ∈ A := hx w hwB
    have hxw_gt : 2 < ‖x + w‖ := by
      have hsq : 2 ^ 2 < ‖x + w‖ ^ 2 := by
        rw [fin2_norm_sq]
        have hw0 : w 0 = 0 := by simp [w]
        have hw1 : w 1 = 1 := by simp [w]
        simp only [PiLp.add_apply, hx0_eq, hx1, hw0, hw1]
        norm_num
      nlinarith [norm_nonneg (x + w)]
    have hxw_notBall : x + w ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le]
      exact hxw_gt
    rcases hxwA with h1 | h2
    · exact hxw_notBall h1
    · have hcoord1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h2
      simp only [PiLp.add_apply, hx1, zero_add, w, p, Matrix.cons_val_one] at hcoord1
      norm_num at hcoord1
  have hDiff_eq : A.pontryaginDiff B = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Subset.antisymm hSub_ball hBall_sub
  have hSsub : A.pontryaginDiff B + B ⊂ A := by
    refine ssubset_iff_subset_ne.mpr ⟨pontryaginDiff_add_subset A B, fun heq ↦ ?_⟩
    have hpA : p ∈ A := Or.inr rfl
    rw [← heq, mem_add] at hpA
    obtain ⟨x, hx, y, hy, hxy⟩ := hpA
    rw [hDiff_eq, Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hle : ‖p‖ ≤ ‖x‖ + ‖y‖ := hxy ▸ norm_add_le x y
    linarith
  exact ⟨hNe, hDiff_eq, hSsub⟩

/-- Concrete Pontryagin difference witness on `EuclideanSpace ℝ (Fin 2)`:
$B_2(0) \ominus B_1(0) = B_1(0)$. -/
theorem pontryaginDiff_closedBall_two_one :
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).pontryaginDiff
        (Metric.closedBall 0 1) =
      Metric.closedBall 0 1 := by
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
    pontryaginDiff_closedBall_zero_of_le (E := EuclideanSpace ℝ (Fin 2)) 2 1 zero_le_one
      (by norm_num)

example :
    let D := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).pontryaginDiff
      (Metric.closedBall 0 1)
    D.Nonempty ∧ IsCompact D ∧ Convex ℝ D := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pontryaginDiff_closedBall_two_one]
    exact ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  · exact isCompact_pontryaginDiff_of_t2 (isCompact_closedBall 0 2)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  · exact convex_pontryaginDiff (Metric.closedBall 0 1) (convex_closedBall 0 2)

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: subtracting a larger closed ball yields the
empty set, $B_1(0) \ominus B_2(0) = \emptyset$. -/
theorem pontryaginDiff_closedBall_one_two_eq_empty :
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).pontryaginDiff
        (Metric.closedBall 0 2) =
      ∅ :=
  pontryaginDiff_closedBall_zero_eq_empty (E := EuclideanSpace ℝ (Fin 2)) 1 2 (by norm_num)
    (by norm_num)

/-- Sharpness witness for the `Y.Nonempty` hypothesis in `Set.isCompact_pontryaginDiff`:
on `EuclideanSpace ℝ (Fin 2)`, `(Metric.closedBall 0 1).pontryaginDiff ∅ = Set.univ` is not
compact. -/
theorem not_isCompact_pontryaginDiff_closedBall_empty :
    ¬ IsCompact ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).pontryaginDiff ∅) := by
  rw [pontryaginDiff_empty_right]
  exact noncompact_univ (EuclideanSpace ℝ (Fin 2))

end Witnesses

end Set
