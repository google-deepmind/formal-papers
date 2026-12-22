module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import PaperLib.Geometry.Convex.Blaschke

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Hyperspace of Closed Bounded Convex Sets in Real Normed Spaces

This module develops the hyperspace `ClosedBoundedConvex V` of nonempty, closed, bounded, convex
subsets of a real normed (or seminormed) vector space `V`, together with one-sided Hausdorff
distances, Lipschitz estimates for diameter and norm supremum, Minkowski algebra, Hausdorff metric
completeness, isometric embedding of `ConvexBody V`, compact-envelope Blaschke compactness, and
infinite-dimensional sharpness witnesses:

- **Carrier and constructors**: `structure ClosedBoundedConvex V` with `SetLike` and
  `PartialOrder` instances, `ClosedBoundedConvex.singleton`, `ClosedBoundedConvex.closedBall`, and
  the closure constructor `ClosedBoundedConvex.ofBoundedConvex`.
- **Minkowski algebra**: `Zero` (`{0}`), closure-Minkowski addition
  `A + B := closure ((A : Set V) + B)` forming an `AddCommMonoid`, real dilation `c • A` forming a
  `DistribMulAction ℝ` and `Module ℝ≥0`, and the barycentric scaling identity
  `ClosedBoundedConvex.nsmul_div_card_eq_self`.
- **One-sided Hausdorff distance and geometric Lipschitz laws**: `Metric.oneSidedHausdorffEDist`,
  `Metric.oneSidedHausdorffDist`, characterization `Metric.oneSidedHausdorffDist_le_iff`, left
  antitonicity `Metric.oneSidedHausdorffDist_anti_left`, minimax decomposition
  `Metric.hausdorffDist_eq_max_oneSided`, diameter Lipschitz bound
  `Metric.abs_diam_sub_le_two_mul_hausdorffDist`, and norm-supremum Lipschitz bound
  `ClosedBoundedConvex.abs_sSup_norm_sub_le_hausdorffDist`.
- **Hausdorff metric and completeness**: `PseudoMetricSpace` (for seminormed `V`), `MetricSpace`
  (for normed `V`), Hausdorff distance laws for addition, dilation, and translation
  (`ClosedBoundedConvex.dist_add_add_le`, `ClosedBoundedConvex.dist_smul`,
  `ClosedBoundedConvex.dist_singleton_add`, `ClosedBoundedConvex.dist_singleton_add_singleton`,
  `ClosedBoundedConvex.isometry_singleton`), joint continuity (`ContinuousAdd`, `ContinuousSMul ℝ`),
  closed isometric embedding `ClosedBoundedConvex.toCloseds`, and completeness
  `ClosedBoundedConvex.instCompleteSpace` under `[CompleteSpace V]` (under standard Lean axioms).
- **Convex bodies and compact-envelope Blaschke selection**: the isometric cone embedding
  `ConvexBody.toClosedBoundedConvex`, and compactness of
  `{A : ClosedBoundedConvex V | (A : Set V) ⊆ W}` for every compact envelope `W` via
  `ConvexBody.isCompact_setOf_subset` (`ClosedBoundedConvex.isCompact_setOf_subset`).
- **Non-vacuity and strict generality witnesses**: in `lp (fun _ : ℕ ↦ ℝ) 2`, the closed unit
  ball is a `ClosedBoundedConvex` set that is not compact and therefore outside the range of
  `ConvexBody.toClosedBoundedConvex`; on `ℝ`, explicit witnesses demonstrate asymmetry of
  `Metric.oneSidedHausdorffDist` and exactness of the diameter and norm-supremum formulas.

## Main declarations

- `ClosedBoundedConvex`: nonempty closed bounded convex subsets of a real seminormed space `V`.
- `ClosedBoundedConvex.singleton`, `ClosedBoundedConvex.closedBall`,
  `ClosedBoundedConvex.ofBoundedConvex`: canonical constructors.
- `ClosedBoundedConvex.instAddCommMonoid`, `ClosedBoundedConvex.instDistribMulActionReal`,
  `ClosedBoundedConvex.instModuleNNReal`, `ClosedBoundedConvex.nsmul_div_card_eq_self`: Minkowski
  cone algebra.
- `Metric.oneSidedHausdorffEDist`, `Metric.oneSidedHausdorffDist`,
  `Metric.oneSidedHausdorffDist_le_iff`, `Metric.oneSidedHausdorffDist_anti_left`,
  `Metric.hausdorffDist_eq_max_oneSided`: one-sided Hausdorff distances and minimax identity.
- `ClosedBoundedConvex.normSet`, `Metric.abs_diam_sub_le_two_mul_hausdorffDist`,
  `ClosedBoundedConvex.abs_sSup_norm_sub_le_hausdorffDist`: Lipschitz bounds for diameter and
  supremum norm.
- `ClosedBoundedConvex.instPseudoMetricSpace`, `ClosedBoundedConvex.instMetricSpace`,
  `ClosedBoundedConvex.instCompleteSpace`: Hausdorff metric and completeness.
- `ConvexBody.toClosedBoundedConvex`, `ConvexBody.isometry_toClosedBoundedConvex`,
  `ClosedBoundedConvex.isCompact_setOf_subset`: isometric cone embedding from convex bodies and
  compact-envelope Blaschke selection.
- `ClosedBoundedConvex.not_isCompact_coe_closedBall_lpTwo`,
  `ClosedBoundedConvex.not_mem_range_toClosedBoundedConvex_closedBall_lpTwo`: infinite-dimensional
  non-compactness witnesses.

## References

* V. Kadets, O. Zavarzina, *Strong Law of Large Numbers for Random Sets in Banach spaces*,
  arXiv:2410.04832 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set TopologicalSpace
open scoped Pointwise Topology NNReal ENNReal

variable {V : Type*}

/-! ### Carrier, Order, and Basic Constructors -/

/-- The type of nonempty, closed, bounded, convex subsets of a real seminormed vector space `V`. -/
structure ClosedBoundedConvex (V : Type*) [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] where
  /-- The underlying carrier set in `V`. -/
  carrier : Set V
  /-- A closed bounded convex set is convex over `ℝ`. -/
  convex' : Convex ℝ carrier
  /-- A closed bounded convex set is closed in `V`. -/
  isClosed' : IsClosed carrier
  /-- A closed bounded convex set is bounded in `V`. -/
  isBounded' : Bornology.IsBounded carrier
  /-- A closed bounded convex set is nonempty. -/
  nonempty' : carrier.Nonempty

namespace ClosedBoundedConvex

section Basic

variable [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- View `ClosedBoundedConvex V` as a `SetLike` over `V` via its carrier. -/
instance instSetLike : SetLike (ClosedBoundedConvex V) V where
  coe := ClosedBoundedConvex.carrier
  coe_injective A B h := by
    cases A
    cases B
    congr

/-- Subset inclusion induces a partial order on `ClosedBoundedConvex V`. -/
instance instPartialOrder : PartialOrder (ClosedBoundedConvex V) :=
  .ofSetLike (ClosedBoundedConvex V)

/-- Every element of `ClosedBoundedConvex V` has a convex carrier. -/
protected theorem convex (A : ClosedBoundedConvex V) : Convex ℝ (A : Set V) :=
  A.convex'

/-- Every element of `ClosedBoundedConvex V` has a closed carrier. -/
protected theorem isClosed (A : ClosedBoundedConvex V) : IsClosed (A : Set V) :=
  A.isClosed'

/-- Every element of `ClosedBoundedConvex V` has a bounded carrier. -/
protected theorem isBounded (A : ClosedBoundedConvex V) : Bornology.IsBounded (A : Set V) :=
  A.isBounded'

/-- Every element of `ClosedBoundedConvex V` has a nonempty carrier. -/
protected theorem nonempty (A : ClosedBoundedConvex V) : (A : Set V).Nonempty :=
  A.nonempty'

/-- Extensionality for `ClosedBoundedConvex V`: equality of underlying sets implies equality. -/
@[ext]
protected theorem ext {A B : ClosedBoundedConvex V} (h : (A : Set V) = B) : A = B :=
  SetLike.ext' h

/-- Coercing `ClosedBoundedConvex.mk s ...` to `Set V` recovers `s`. -/
@[simp, norm_cast]
theorem coe_mk (s : Set V) (h₁ : Convex ℝ s) (h₂ : IsClosed s) (h₃ : Bornology.IsBounded s)
    (h₄ : s.Nonempty) : (mk s h₁ h₂ h₃ h₄ : Set V) = s := by
  rfl

/-- The `carrier` field equals the `Set V` coercion. -/
@[simp, grind =]
theorem carrier_eq_coe (A : ClosedBoundedConvex V) : A.carrier = (A : Set V) := by
  rfl

/-- Membership in the coerced set coincides with membership in `A : ClosedBoundedConvex V`. -/
theorem mem_coe {A : ClosedBoundedConvex V} {x : V} : x ∈ (A : Set V) ↔ x ∈ A :=
  Iff.rfl

/-- The coercion `ClosedBoundedConvex V → Set V` is injective. -/
theorem coe_injective : Function.Injective ((↑) : ClosedBoundedConvex V → Set V) :=
  SetLike.coe_injective

/-- Any two elements of `ClosedBoundedConvex V` are at finite Hausdorff extended distance. -/
theorem hausdorffEDist_ne_top (A B : ClosedBoundedConvex V) :
    Metric.hausdorffEDist (A : Set V) B ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
    A.isBounded B.isBounded

/-- Any symmetric closed bounded convex set contains `0`. -/
theorem zero_mem_of_symmetric (A : ClosedBoundedConvex V) (h_symm : ∀ x ∈ A, -x ∈ A) :
    0 ∈ A := by
  obtain ⟨x, hx⟩ := A.nonempty
  rw [show (0 : V) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) by simp]
  exact convex_iff_forall_pos.mp A.convex hx (h_symm x hx) (by positivity) (by positivity)
    (by norm_num)

/-- The closed ball `Metric.closedBall x₀ r` of nonnegative radius `r ≥ 0` packaged as a
`ClosedBoundedConvex V`. -/
def closedBall (x₀ : V) {r : ℝ} (hr : 0 ≤ r) : ClosedBoundedConvex V :=
  ⟨Metric.closedBall x₀ r, convex_closedBall x₀ r, Metric.isClosed_closedBall,
    Metric.isBounded_closedBall, Metric.nonempty_closedBall.mpr hr⟩

/-- Definitional unfolding of `ClosedBoundedConvex.closedBall`. -/
theorem closedBall_def (x₀ : V) {r : ℝ} (hr : 0 ≤ r) :
    closedBall x₀ hr = ⟨Metric.closedBall x₀ r, convex_closedBall x₀ r, Metric.isClosed_closedBall,
      Metric.isBounded_closedBall, Metric.nonempty_closedBall.mpr hr⟩ := by
  rfl

/-- The underlying set of `ClosedBoundedConvex.closedBall x₀ hr` is `Metric.closedBall x₀ r`. -/
@[simp, grind =]
theorem coe_closedBall (x₀ : V) {r : ℝ} (hr : 0 ≤ r) :
    (closedBall x₀ hr : Set V) = Metric.closedBall x₀ r := by
  rfl

/-- Membership in `ClosedBoundedConvex.closedBall x₀ hr` holds iff `dist x x₀ ≤ r`. -/
@[simp, grind =]
theorem mem_closedBall {x₀ : V} {r : ℝ} {hr : 0 ≤ r} {x : V} :
    x ∈ closedBall x₀ hr ↔ dist x x₀ ≤ r := by
  rfl

/-- Closed bounded convex hull (closure) of any nonempty bounded convex subset `s ⊆ V`. -/
def ofBoundedConvex (s : Set V) (hs_conv : Convex ℝ s) (hs_bdd : Bornology.IsBounded s)
    (hs_ne : s.Nonempty) : ClosedBoundedConvex V :=
  ⟨closure s, hs_conv.closure, isClosed_closure, hs_bdd.closure, hs_ne.closure⟩

/-- Definitional unfolding of `ClosedBoundedConvex.ofBoundedConvex`. -/
theorem ofBoundedConvex_def (s : Set V) (hs_conv : Convex ℝ s) (hs_bdd : Bornology.IsBounded s)
    (hs_ne : s.Nonempty) :
    ofBoundedConvex s hs_conv hs_bdd hs_ne =
      ⟨closure s, hs_conv.closure, isClosed_closure, hs_bdd.closure, hs_ne.closure⟩ := by
  rfl

/-- The underlying set of `ClosedBoundedConvex.ofBoundedConvex s ...` is `closure s`. -/
@[simp, grind =]
theorem coe_ofBoundedConvex (s : Set V) (hs_conv : Convex ℝ s) (hs_bdd : Bornology.IsBounded s)
    (hs_ne : s.Nonempty) :
    (ofBoundedConvex s hs_conv hs_bdd hs_ne : Set V) = closure s := by
  rfl

/-- Membership in `ofBoundedConvex s ...` coincides with membership in `closure s`. -/
theorem mem_ofBoundedConvex {s : Set V} (hs_conv : Convex ℝ s) (hs_bdd : Bornology.IsBounded s)
    (hs_ne : s.Nonempty) {x : V} :
    x ∈ ofBoundedConvex s hs_conv hs_bdd hs_ne ↔ x ∈ closure s := by
  rfl

/-- The original set `s` is contained in `ofBoundedConvex s ...`. -/
theorem subset_ofBoundedConvex (s : Set V) (hs_conv : Convex ℝ s) (hs_bdd : Bornology.IsBounded s)
    (hs_ne : s.Nonempty) :
    s ⊆ (ofBoundedConvex s hs_conv hs_bdd hs_ne : Set V) :=
  subset_closure

/-- Applying `ofBoundedConvex` to an already closed bounded convex set `A` recovers `A`. -/
@[simp]
theorem ofBoundedConvex_coe (A : ClosedBoundedConvex V) :
    ofBoundedConvex (A : Set V) A.convex A.isBounded A.nonempty = A :=
  ClosedBoundedConvex.ext A.isClosed.closure_eq

/-- `ClosedBoundedConvex V` is nonempty (witnessed by the closed unit ball around `0`). -/
instance instNonempty : Nonempty (ClosedBoundedConvex V) :=
  ⟨closedBall 0 zero_le_one⟩

end Basic

section T1Constructors

variable [SeminormedAddCommGroup V] [NormedSpace ℝ V] [T1Space V]

/-- The singleton `{v}` as an element of `ClosedBoundedConvex V` in a $T_1$ seminormed space. -/
def singleton (v : V) : ClosedBoundedConvex V :=
  ⟨{v}, convex_singleton v, isClosed_singleton, Bornology.isBounded_singleton,
    Set.singleton_nonempty v⟩

/-- Definitional unfolding of `ClosedBoundedConvex.singleton`. -/
theorem singleton_def (v : V) :
    singleton v = ⟨{v}, convex_singleton v, isClosed_singleton, Bornology.isBounded_singleton,
      Set.singleton_nonempty v⟩ := by
  rfl

/-- The underlying set of `ClosedBoundedConvex.singleton v` is `{v}`. -/
@[simp, grind =]
theorem coe_singleton (v : V) : (singleton v : Set V) = {v} := by
  rfl

/-- Membership in `ClosedBoundedConvex.singleton v` holds if and only if `x = v`. -/
@[simp, grind =]
theorem mem_singleton {v x : V} : x ∈ singleton v ↔ x = v := by
  rfl

/-- `ClosedBoundedConvex.singleton` is injective. -/
theorem singleton_injective : Function.Injective (singleton (V := V)) :=
  fun _ _ h ↦ Set.singleton_injective (congrArg (SetLike.coe : ClosedBoundedConvex V → Set V) h)

/-- Two singleton closed bounded convex sets are equal if and only if their points agree. -/
@[simp]
theorem singleton_inj {u v : V} : singleton u = singleton v ↔ u = v :=
  singleton_injective.eq_iff

/-- When `V` is nontrivial and $T_1$, `ClosedBoundedConvex V` is nontrivial. -/
instance instNontrivial [Nontrivial V] : Nontrivial (ClosedBoundedConvex V) :=
  singleton_injective.nontrivial

end T1Constructors

/-! ### Closure-Minkowski Addition, Scalar Dilation, and Cone Algebra -/

section Algebra

variable [SeminormedAddCommGroup V]

private lemma isBounded_add_sets {s t : Set V}
    (hs : Bornology.IsBounded s) (ht : Bornology.IsBounded t) :
    Bornology.IsBounded (s + t) := by
  obtain ⟨M₁, _, hM₁⟩ := hs.exists_pos_norm_le
  obtain ⟨M₂, _, hM₂⟩ := ht.exists_pos_norm_le
  refine (Metric.isBounded_closedBall (x := (0 : V)) (r := M₁ + M₂)).subset ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_add_le x y).trans (add_le_add (hM₁ x hx) (hM₂ y hy))

private lemma closure_add_closure_left (s t : Set V) :
    closure (closure s + t) = closure (s + t) := by
  refine subset_antisymm ?_ (closure_mono (add_subset_add subset_closure Subset.rfl))
  refine closure_minimal ?_ isClosed_closure
  calc
    closure s + t ⊆ closure s + closure t := add_subset_add Subset.rfl subset_closure
    _ = (fun p : V × V ↦ p.1 + p.2) '' (closure s ×ˢ closure t) := by
        rw [← add_image_prod]
    _ = (fun p : V × V ↦ p.1 + p.2) '' closure (s ×ˢ t) := by rw [closure_prod_eq]
    _ ⊆ closure ((fun p : V × V ↦ p.1 + p.2) '' (s ×ˢ t)) :=
        image_closure_subset_closure_image continuous_add
    _ = closure (s + t) := by rw [add_image_prod]

private lemma closure_add_closure_right (s t : Set V) :
    closure (s + closure t) = closure (s + t) := by
  rw [add_comm s (closure t), add_comm s t, closure_add_closure_left]

variable [NormedSpace ℝ V]

/-- Closure-Minkowski addition on `ClosedBoundedConvex V`: `A + B = closure ((A : Set V) + B)`. -/
instance instAdd : Add (ClosedBoundedConvex V) where
  add A B :=
    ⟨closure ((A : Set V) + (B : Set V)), (A.convex.add B.convex).closure, isClosed_closure,
      by exact (isBounded_add_sets A.isBounded B.isBounded).closure,
      (A.nonempty.add B.nonempty).closure⟩

/-- The underlying set of `A + B` in `ClosedBoundedConvex V` is `closure ((A : Set V) + B)`. -/
@[simp, norm_cast]
theorem coe_add (A B : ClosedBoundedConvex V) :
    (↑(A + B) : Set V) = closure ((A : Set V) + (B : Set V)) := by
  rfl

/-- Closure-Minkowski addition on `ClosedBoundedConvex V` is monotone on the left. -/
instance instAddLeftMono : AddLeftMono (ClosedBoundedConvex V) where
  elim _ _ _ h := closure_mono (add_subset_add_left h)

/-- Closure-Minkowski addition on `ClosedBoundedConvex V` is monotone on the right. -/
instance instAddRightMono : AddRightMono (ClosedBoundedConvex V) where
  elim _ _ _ h := closure_mono (add_subset_add_right h)

section T1Algebra

variable [T1Space V]

/-- The zero element `{0}` of `ClosedBoundedConvex V`. -/
instance instZero : Zero (ClosedBoundedConvex V) where
  zero := ⟨0, convex_zero, isClosed_singleton, Bornology.isBounded_singleton,
    Set.singleton_nonempty 0⟩

/-- The underlying set of `0 : ClosedBoundedConvex V` is `0` (`{0}`). -/
@[simp, norm_cast]
theorem coe_zero : (↑(0 : ClosedBoundedConvex V) : Set V) = 0 := by
  rfl

/-- Default element `0` for `ClosedBoundedConvex V`. -/
instance instInhabited : Inhabited (ClosedBoundedConvex V) :=
  ⟨0⟩

/-- The singleton `{0}` coincides with `0 : ClosedBoundedConvex V`. -/
@[simp, grind =]
theorem singleton_zero : singleton (0 : V) = 0 :=
  ClosedBoundedConvex.ext (by rfl)

/-- Adding a singleton `{v}` to `A` does not require taking closure: `{v} + A` is already closed. -/
theorem coe_singleton_add (v : V) (A : ClosedBoundedConvex V) :
    (↑(singleton v + A) : Set V) = (v + ·) '' (A : Set V) := by
  rw [coe_add, coe_singleton, Set.singleton_add]
  exact ((Homeomorph.addLeft v).isClosed_image.mpr A.isClosed).closure_eq

/-- Singleton addition preserves addition in `V`. -/
@[simp]
theorem singleton_add_singleton (u v : V) :
    singleton u + singleton v = singleton (u + v) := by
  refine ClosedBoundedConvex.ext ?_
  rw [coe_singleton_add, coe_singleton, coe_singleton]
  simp

/-- Natural-number scalar multiplication on `ClosedBoundedConvex V` via repeated addition. -/
instance instSMulNat : SMul ℕ (ClosedBoundedConvex V) where
  smul := nsmulRec

/-- `ClosedBoundedConvex V` forms an additive monoid under closure-Minkowski addition. -/
noncomputable instance instAddMonoid : AddMonoid (ClosedBoundedConvex V) where
  add_assoc A B C := ClosedBoundedConvex.ext <| by
    simp only [coe_add, closure_add_closure_left, closure_add_closure_right, add_assoc]
  zero_add A := ClosedBoundedConvex.ext <| by
    simp [coe_add, coe_zero, A.isClosed.closure_eq]
  add_zero A := ClosedBoundedConvex.ext <| by
    simp [coe_add, coe_zero, A.isClosed.closure_eq]
  nsmul := (· • ·)
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- `ClosedBoundedConvex V` forms a commutative additive monoid under closure-Minkowski addition. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (ClosedBoundedConvex V) where
  add_comm A B := ClosedBoundedConvex.ext <| by
    simp only [coe_add, add_comm (A : Set V) (B : Set V)]

/-- Real scalar dilation on `ClosedBoundedConvex V`: `(c • A : Set V) = c • (A : Set V)`. -/
instance instSMulReal : SMul ℝ (ClosedBoundedConvex V) where
  smul c A := ⟨c • (A : Set V), A.convex.smul c, A.isClosed.smul₀ c, A.isBounded.smul₀ c,
    A.nonempty.smul_set⟩

/-- The underlying set of `c • A` for `c : ℝ` is `c • (A : Set V)`. -/
@[simp, norm_cast]
theorem coe_smul (c : ℝ) (A : ClosedBoundedConvex V) :
    (↑(c • A) : Set V) = c • (A : Set V) := by
  rfl

/-- The underlying set of `c • A` for `c : ℝ≥0` is `c • (A : Set V)`. -/
@[simp, norm_cast]
theorem coe_smul' (c : ℝ≥0) (A : ClosedBoundedConvex V) :
    (↑(c • A) : Set V) = c • (A : Set V) := by
  rfl

/-- Dilation distributes over closure-Minkowski addition on `ClosedBoundedConvex V`. -/
noncomputable instance instDistribMulActionReal : DistribMulAction ℝ (ClosedBoundedConvex V) where
  one_smul A := ClosedBoundedConvex.ext <| by simp [coe_smul]
  mul_smul a b A := ClosedBoundedConvex.ext <| by simp [coe_smul, mul_smul]
  smul_zero a := ClosedBoundedConvex.ext <| by simp [coe_smul, coe_zero]
  smul_add a A B := ClosedBoundedConvex.ext <| by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [coe_smul, coe_add, coe_add, coe_smul, coe_smul,
        Set.zero_smul_set (A.nonempty.add B.nonempty).closure,
        Set.zero_smul_set A.nonempty, Set.zero_smul_set B.nonempty]
      simp
    · rw [coe_smul, coe_add, coe_add, coe_smul, coe_smul]
      have h_img : a • closure ((A : Set V) + (B : Set V)) =
          (Homeomorph.smulOfNeZero a ha) '' closure ((A : Set V) + (B : Set V)) := rfl
      rw [h_img, (Homeomorph.smulOfNeZero a ha).image_closure]
      congr 1
      exact smul_add a (A : Set V) (B : Set V)

/-- `ClosedBoundedConvex V` is a semimodule over `ℝ≥0`. -/
noncomputable instance instModuleNNReal : Module ℝ≥0 (ClosedBoundedConvex V) where
  add_smul a b A := ClosedBoundedConvex.ext <| by
    simp only [coe_add, coe_smul']
    change ((a : ℝ) + b) • (A : Set V) = closure ((a : ℝ) • (A : Set V) + (b : ℝ) • (A : Set V))
    rw [← Convex.add_smul A.convex a.coe_nonneg b.coe_nonneg]
    exact (A.isClosed.smul₀ ((a : ℝ) + b)).closure_eq.symm
  zero_smul A := ClosedBoundedConvex.ext <| by
    simp only [coe_smul', coe_zero]
    change (0 : ℝ) • (A : Set V) = {0}
    exact Set.zero_smul_set A.nonempty

/-- Natural-number scalar multiples coincide with real scalar dilation by `(n : ℝ)`. -/
theorem nsmul_eq_natCast_smul (n : ℕ) (A : ClosedBoundedConvex V) :
    n • A = (n : ℝ) • A := by
  induction n with
  | zero =>
    rw [zero_nsmul, Nat.cast_zero]
    ext x
    simp [Set.zero_smul_set A.nonempty, coe_zero]
  | succ k ih =>
    rw [succ_nsmul, ih, Nat.cast_succ]
    refine ClosedBoundedConvex.ext ?_
    simp only [coe_add, coe_smul]
    have h_eq : (k : ℝ) • (A : Set V) + (A : Set V) = ((k : ℝ) + 1) • (A : Set V) := by
      calc
        (k : ℝ) • (A : Set V) + (A : Set V)
          = (k : ℝ) • (A : Set V) + (1 : ℝ) • (A : Set V) := by rw [one_smul]
        _ = ((k : ℝ) + 1) • (A : Set V) :=
            (Convex.add_smul A.convex (Nat.cast_nonneg k) zero_le_one).symm
    rw [h_eq]
    exact (A.isClosed.smul₀ ((k : ℝ) + 1)).closure_eq

/-- Averaging `n` copies of a closed bounded convex set `A` recovers `A` for every `n ≠ 0`. -/
theorem nsmul_div_card_eq_self {n : ℕ} (hn : n ≠ 0) (A : ClosedBoundedConvex V) :
    ((n : ℝ)⁻¹) • (∑ _ ∈ Finset.range n, A) = A := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_natCast_smul, ← mul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

end T1Algebra

end Algebra

end ClosedBoundedConvex

/-! ### One-Sided Hausdorff Distances and Diameter Lipschitz Estimates -/

namespace Metric

section OneSidedHausdorff

variable {X : Type*}

section PseudoEMetric

variable [PseudoEMetricSpace X]

/-- The one-sided Hausdorff extended distance `⨆ b ∈ t, infEDist b s` measuring the excess of
`t` over `s`. -/
noncomputable def oneSidedHausdorffEDist (s t : Set X) : ℝ≥0∞ :=
  ⨆ b ∈ t, infEDist b s

/-- Definitional unfolding of `Metric.oneSidedHausdorffEDist`. -/
theorem oneSidedHausdorffEDist_def (s t : Set X) :
    oneSidedHausdorffEDist s t = ⨆ b ∈ t, infEDist b s := by
  rfl

/-- Upper-bound characterization of `Metric.oneSidedHausdorffEDist`. -/
theorem oneSidedHausdorffEDist_le_iff {s t : Set X} {r : ℝ≥0∞} :
    oneSidedHausdorffEDist s t ≤ r ↔ ∀ b ∈ t, infEDist b s ≤ r := by
  simp only [oneSidedHausdorffEDist, iSup₂_le_iff]

/-- `Metric.oneSidedHausdorffEDist` is antitone in its left argument. -/
theorem oneSidedHausdorffEDist_anti_left {s₁ s₂ t : Set X} (h : s₁ ⊆ s₂) :
    oneSidedHausdorffEDist s₂ t ≤ oneSidedHausdorffEDist s₁ t :=
  iSup₂_mono fun _ _ ↦ infEDist_anti h

/-- `Metric.oneSidedHausdorffEDist` is monotone in its right argument. -/
theorem oneSidedHausdorffEDist_mono_right {s t₁ t₂ : Set X} (h : t₁ ⊆ t₂) :
    oneSidedHausdorffEDist s t₁ ≤ oneSidedHausdorffEDist s t₂ :=
  iSup₂_le fun b hb ↦ le_iSup₂ (f := fun x _ ↦ infEDist x s) b (h hb)

/-- The Hausdorff extended distance is the maximum of the two one-sided extended distances. -/
theorem hausdorffEDist_eq_max_oneSided (s t : Set X) :
    hausdorffEDist s t = max (oneSidedHausdorffEDist s t) (oneSidedHausdorffEDist t s) := by
  rw [hausdorffEDist_def, oneSidedHausdorffEDist, oneSidedHausdorffEDist]
  exact sup_comm _ _

end PseudoEMetric

section PseudoMetric

variable [PseudoMetricSpace X]

/-- If `s` is nonempty and `t` is bounded, the one-sided Hausdorff extended distance
`oneSidedHausdorffEDist s t` is finite. -/
theorem oneSidedHausdorffEDist_ne_top_of_nonempty_of_bounded {s t : Set X} (hs : s.Nonempty)
    (ht : Bornology.IsBounded t) : oneSidedHausdorffEDist s t ≠ ⊤ := by
  rcases hs with ⟨a, ha⟩
  rcases ht.subset_closedBall a with ⟨r, hr⟩
  have hle : oneSidedHausdorffEDist s t ≤ ENNReal.ofReal (max r 0) := by
    rw [oneSidedHausdorffEDist_le_iff]
    intro b hb
    refine (infEDist_le_edist_of_mem ha).trans ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal ((hr hb).trans (le_max_left r 0))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- The one-sided Hausdorff distance `sup_{b ∈ t} infDist b s` measuring the excess of `t` over
`s`. -/
noncomputable def oneSidedHausdorffDist (s t : Set X) : ℝ :=
  (oneSidedHausdorffEDist s t).toReal

/-- Definitional unfolding of `Metric.oneSidedHausdorffDist`. -/
theorem oneSidedHausdorffDist_def (s t : Set X) :
    oneSidedHausdorffDist s t = (oneSidedHausdorffEDist s t).toReal := by
  rfl

/-- `Metric.oneSidedHausdorffDist` is always nonnegative. -/
theorem oneSidedHausdorffDist_nonneg {s t : Set X} :
    0 ≤ oneSidedHausdorffDist s t :=
  ENNReal.toReal_nonneg

/-- Characterization of `oneSidedHausdorffDist s t ≤ r` for `s` nonempty, `t` bounded, and
`0 ≤ r`. -/
theorem oneSidedHausdorffDist_le_iff {s t : Set X} (hs : s.Nonempty) (ht : Bornology.IsBounded t)
    {r : ℝ} (hr : 0 ≤ r) :
    oneSidedHausdorffDist s t ≤ r ↔ ∀ b ∈ t, infDist b s ≤ r := by
  rw [oneSidedHausdorffDist,
    ← ENNReal.le_ofReal_iff_toReal_le (oneSidedHausdorffEDist_ne_top_of_nonempty_of_bounded hs ht)
      hr,
    oneSidedHausdorffEDist_le_iff]
  refine forall₂_congr fun b _ ↦ ?_
  rw [infDist, ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hs) hr]

/-- Nonempty variant of `oneSidedHausdorffDist_le_iff` requiring no explicit `0 ≤ r` guard. -/
theorem oneSidedHausdorffDist_le_iff_of_nonempty {s t : Set X} (hs : s.Nonempty)
    (ht_ne : t.Nonempty) (ht_bdd : Bornology.IsBounded t) {r : ℝ} :
    oneSidedHausdorffDist s t ≤ r ↔ ∀ b ∈ t, infDist b s ≤ r := by
  constructor
  · intro h
    have hr : 0 ≤ r := oneSidedHausdorffDist_nonneg.trans h
    exact (oneSidedHausdorffDist_le_iff hs ht_bdd hr).mp h
  · intro h
    rcases ht_ne with ⟨b₀, hb₀⟩
    have hr : 0 ≤ r := infDist_nonneg.trans (h b₀ hb₀)
    exact (oneSidedHausdorffDist_le_iff hs ht_bdd hr).mpr h

/-- `Metric.oneSidedHausdorffDist` is antitone in its left argument when `s₁` is nonempty and `t`
is bounded. -/
theorem oneSidedHausdorffDist_anti_left {s₁ s₂ t : Set X} (h : s₁ ⊆ s₂) (hs₁ : s₁.Nonempty)
    (ht : Bornology.IsBounded t) :
    oneSidedHausdorffDist s₂ t ≤ oneSidedHausdorffDist s₁ t :=
  ENNReal.toReal_mono (oneSidedHausdorffEDist_ne_top_of_nonempty_of_bounded hs₁ ht)
    (oneSidedHausdorffEDist_anti_left h)

/-- `Metric.oneSidedHausdorffDist` is monotone in its right argument when `s` is nonempty and
`t₂` is bounded. -/
theorem oneSidedHausdorffDist_mono_right {s t₁ t₂ : Set X} (h : t₁ ⊆ t₂) (hs : s.Nonempty)
    (ht₂ : Bornology.IsBounded t₂) :
    oneSidedHausdorffDist s t₁ ≤ oneSidedHausdorffDist s t₂ :=
  ENNReal.toReal_mono (oneSidedHausdorffEDist_ne_top_of_nonempty_of_bounded hs ht₂)
    (oneSidedHausdorffEDist_mono_right h)

/-- Minimax decomposition of Hausdorff distance into the maximum of the two one-sided Hausdorff
distances. -/
theorem hausdorffDist_eq_max_oneSided {s t : Set X} (hs_ne : s.Nonempty) (ht_ne : t.Nonempty)
    (hs_bdd : Bornology.IsBounded s) (ht_bdd : Bornology.IsBounded t) :
    hausdorffDist s t = max (oneSidedHausdorffDist s t) (oneSidedHausdorffDist t s) := by
  rw [hausdorffDist, hausdorffEDist_eq_max_oneSided, oneSidedHausdorffDist,
    oneSidedHausdorffDist, ENNReal.toReal_max
      (oneSidedHausdorffEDist_ne_top_of_nonempty_of_bounded hs_ne ht_bdd)
      (oneSidedHausdorffEDist_ne_top_of_nonempty_of_bounded ht_ne hs_bdd)]

private lemma diam_le_diam_add_two_mul_hausdorffDist {s t : Set X} (hs_ne : s.Nonempty)
    (ht_ne : t.Nonempty) (hs_bdd : Bornology.IsBounded s) (ht_bdd : Bornology.IsBounded t) :
    diam s ≤ diam t + 2 * hausdorffDist s t := by
  have hfin : hausdorffEDist s t ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hs_ne ht_ne hs_bdd ht_bdd
  refine diam_le_of_forall_dist_le
      (add_nonneg diam_nonneg (mul_nonneg (by norm_num) hausdorffDist_nonneg)) fun x hx y hy ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : hausdorffDist s t < hausdorffDist s t + ε / 2 := lt_add_of_pos_right _ (half_pos hε)
  obtain ⟨x', hx', dx⟩ := exists_dist_lt_of_hausdorffDist_lt hx hlt hfin
  obtain ⟨y', hy', dy⟩ := exists_dist_lt_of_hausdorffDist_lt hy hlt hfin
  have dxy : dist x' y' ≤ diam t := dist_le_diam_of_mem ht_bdd hx' hy'
  calc
    dist x y ≤ dist x x' + dist x' y := dist_triangle _ _ _
    _ ≤ dist x x' + (dist x' y' + dist y' y) := add_le_add le_rfl (dist_triangle _ _ _)
    _ = dist x x' + dist x' y' + dist y y' := by rw [dist_comm y' y, add_assoc]
    _ ≤ (hausdorffDist s t + ε / 2) + diam t + (hausdorffDist s t + ε / 2) := by
        gcongr
    _ = diam t + 2 * hausdorffDist s t + ε := by ring

/-- Diameter is `2`-Lipschitz with respect to the Hausdorff distance on nonempty bounded sets:
`|diam s - diam t| ≤ 2 * hausdorffDist s t`. -/
theorem abs_diam_sub_le_two_mul_hausdorffDist {s t : Set X} (hs_ne : s.Nonempty)
    (ht_ne : t.Nonempty) (hs_bdd : Bornology.IsBounded s) (ht_bdd : Bornology.IsBounded t) :
    |diam s - diam t| ≤ 2 * hausdorffDist s t := by
  have h1 := diam_le_diam_add_two_mul_hausdorffDist hs_ne ht_ne hs_bdd ht_bdd
  have h2 := diam_le_diam_add_two_mul_hausdorffDist ht_ne hs_ne ht_bdd hs_bdd
  rw [hausdorffDist_comm] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end PseudoMetric

end OneSidedHausdorff

end Metric

/-! ### Supremum Norm and Diameter Estimates on `ClosedBoundedConvex` -/

namespace ClosedBoundedConvex

section NormSet

variable [SeminormedAddCommGroup V]

/-- The supremum norm `sSup ((‖·‖) '' s)` of a subset `s ⊆ V`. -/
noncomputable def normSet (s : Set V) : ℝ :=
  sSup ((‖·‖) '' s)

/-- Definitional unfolding of `ClosedBoundedConvex.normSet`. -/
theorem normSet_def (s : Set V) : normSet s = sSup ((‖·‖) '' s) := by
  rfl

private lemma bddAbove_norm_image {s : Set V} (hs : Bornology.IsBounded s) :
    BddAbove ((‖·‖) '' s) := by
  obtain ⟨M, _, hM⟩ := hs.exists_pos_norm_le
  exact ⟨M, fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hM x hx⟩

/-- For nonempty bounded `s`, `normSet s ≥ 0`. -/
theorem normSet_nonneg {s : Set V} (hs_ne : s.Nonempty) (hs_bdd : Bornology.IsBounded s) :
    0 ≤ normSet s := by
  rcases hs_ne with ⟨x, hx⟩
  exact (norm_nonneg x).trans (le_csSup (bddAbove_norm_image hs_bdd) ⟨x, hx, rfl⟩)

/-- Every point `x ∈ s` of a bounded set satisfies `‖x‖ ≤ normSet s`. -/
theorem norm_le_normSet {s : Set V} (hs_bdd : Bornology.IsBounded s) {x : V} (hx : x ∈ s) :
    ‖x‖ ≤ normSet s :=
  le_csSup (bddAbove_norm_image hs_bdd) ⟨x, hx, rfl⟩

/-- Characterization of `normSet s ≤ R` for nonempty bounded sets `s`. -/
theorem normSet_le_iff {s : Set V} (hs_ne : s.Nonempty) (hs_bdd : Bornology.IsBounded s) {R : ℝ} :
    normSet s ≤ R ↔ ∀ x ∈ s, ‖x‖ ≤ R := by
  rw [normSet, csSup_le_iff (bddAbove_norm_image hs_bdd) (hs_ne.image _)]
  simp

private lemma sSup_norm_le_sSup_norm_add_hausdorffDist {s t : Set V} (hs_ne : s.Nonempty)
    (ht_ne : t.Nonempty) (hs_bdd : Bornology.IsBounded s) (ht_bdd : Bornology.IsBounded t) :
    sSup ((‖·‖) '' s) ≤ sSup ((‖·‖) '' t) + Metric.hausdorffDist s t := by
  have hfin : Metric.hausdorffEDist s t ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hs_ne ht_ne hs_bdd ht_bdd
  refine csSup_le (hs_ne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : Metric.hausdorffDist s t < Metric.hausdorffDist s t + ε :=
    lt_add_of_pos_right _ hε
  obtain ⟨y, hy, dxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx hlt hfin
  have hy_le : ‖y‖ ≤ sSup ((‖·‖) '' t) := le_csSup (bddAbove_norm_image ht_bdd) ⟨y, hy, rfl⟩
  calc
    ‖x‖ = ‖y + (x - y)‖ := by rw [add_sub_cancel]
    _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
    _ = ‖y‖ + dist x y := by rw [dist_eq_norm]
    _ ≤ sSup ((‖·‖) '' t) + (Metric.hausdorffDist s t + ε) := add_le_add hy_le dxy.le
    _ = sSup ((‖·‖) '' t) + Metric.hausdorffDist s t + ε := by ring

/-- The supremum norm is `1`-Lipschitz with respect to the Hausdorff distance on nonempty bounded
sets: `|sSup ((‖·‖) '' s) - sSup ((‖·‖) '' t)| ≤ Metric.hausdorffDist s t`. -/
theorem abs_sSup_norm_sub_le_hausdorffDist {s t : Set V} (hs_ne : s.Nonempty)
    (ht_ne : t.Nonempty) (hs_bdd : Bornology.IsBounded s) (ht_bdd : Bornology.IsBounded t) :
    |sSup ((‖·‖) '' s) - sSup ((‖·‖) '' t)| ≤ Metric.hausdorffDist s t := by
  have h1 := sSup_norm_le_sSup_norm_add_hausdorffDist hs_ne ht_ne hs_bdd ht_bdd
  have h2 := sSup_norm_le_sSup_norm_add_hausdorffDist ht_ne hs_ne ht_bdd hs_bdd
  rw [Metric.hausdorffDist_comm] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- `normSet` is `1`-Lipschitz with respect to the Hausdorff distance on nonempty bounded sets. -/
theorem abs_normSet_sub_le_hausdorffDist {s t : Set V} (hs_ne : s.Nonempty)
    (ht_ne : t.Nonempty) (hs_bdd : Bornology.IsBounded s) (ht_bdd : Bornology.IsBounded t) :
    |normSet s - normSet t| ≤ Metric.hausdorffDist s t :=
  abs_sSup_norm_sub_le_hausdorffDist hs_ne ht_ne hs_bdd ht_bdd

/-- Taking the closure does not change `normSet` for nonempty bounded sets. -/
@[simp]
theorem normSet_closure {s : Set V} (hs_ne : s.Nonempty) (hs_bdd : Bornology.IsBounded s) :
    normSet (closure s) = normSet s := by
  have h := abs_normSet_sub_le_hausdorffDist hs_ne.closure hs_ne hs_bdd.closure hs_bdd
  rw [Metric.hausdorffDist_closure₁, Metric.hausdorffDist_self_zero, abs_nonpos_iff, sub_eq_zero]
    at h
  exact h

end NormSet

/-! ### Hausdorff Pseudometric, Metric, and Completeness -/

section PseudoMetric

variable [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- `ClosedBoundedConvex V` carries a `PseudoMetricSpace` structure via the Hausdorff
distance. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (ClosedBoundedConvex V) where
  dist A B := Metric.hausdorffDist (A : Set V) B
  dist_self _ := Metric.hausdorffDist_self_zero
  dist_comm _ _ := Metric.hausdorffDist_comm
  dist_triangle A B _ := Metric.hausdorffDist_triangle (A.hausdorffEDist_ne_top B)
  edist A B := Metric.hausdorffEDist (A : Set V) B
  edist_dist A B := by
    rw [Metric.hausdorffDist, ENNReal.ofReal_toReal (A.hausdorffEDist_ne_top B)]

/-- The Hausdorff distance between the underlying sets of `A` and `B` equals `dist A B`. -/
@[simp, norm_cast]
theorem hausdorffDist_coe (A B : ClosedBoundedConvex V) :
    Metric.hausdorffDist (A : Set V) B = dist A B := by
  rfl

/-- The Hausdorff extended distance between the underlying sets of `A` and `B` equals
`edist A B`. -/
@[simp, norm_cast]
theorem hausdorffEDist_coe (A B : ClosedBoundedConvex V) :
    Metric.hausdorffEDist (A : Set V) B = edist A B := by
  rfl

/-- Hausdorff distance between `ofBoundedConvex` closures equals the Hausdorff distance between the
original sets. -/
theorem dist_ofBoundedConvex {s t : Set V}
    (hs_conv : Convex ℝ s) (hs_bdd : Bornology.IsBounded s) (hs_ne : s.Nonempty)
    (ht_conv : Convex ℝ t) (ht_bdd : Bornology.IsBounded t) (ht_ne : t.Nonempty) :
    dist (ofBoundedConvex s hs_conv hs_bdd hs_ne)
      (ofBoundedConvex t ht_conv ht_bdd ht_ne) = Metric.hausdorffDist s t := by
  rw [← hausdorffDist_coe, coe_ofBoundedConvex, coe_ofBoundedConvex, Metric.hausdorffDist_closure]

/-- Diameter is `2`-Lipschitz with respect to `dist` on `ClosedBoundedConvex V`. -/
theorem abs_diam_sub_le_two_mul_dist (A B : ClosedBoundedConvex V) :
    |Metric.diam (A : Set V) - Metric.diam (B : Set V)| ≤ 2 * dist A B :=
  Metric.abs_diam_sub_le_two_mul_hausdorffDist A.nonempty B.nonempty A.isBounded B.isBounded

/-- `normSet` is `1`-Lipschitz with respect to `dist` on `ClosedBoundedConvex V`. -/
theorem abs_normSet_sub_le_dist (A B : ClosedBoundedConvex V) :
    |normSet (A : Set V) - normSet (B : Set V)| ≤ dist A B :=
  abs_normSet_sub_le_hausdorffDist A.nonempty B.nonempty A.isBounded B.isBounded

/-- Subadditivity of Hausdorff distance under closure-Minkowski addition:
`dist (A₁ + A₂) (B₁ + B₂) ≤ dist A₁ B₁ + dist A₂ B₂`. -/
theorem dist_add_add_le (A₁ A₂ B₁ B₂ : ClosedBoundedConvex V) :
    dist (A₁ + A₂) (B₁ + B₂) ≤ dist A₁ B₁ + dist A₂ B₂ := by
  rw [← hausdorffDist_coe, coe_add, coe_add, Metric.hausdorffDist_closure]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hdir : ∀ (C₁ C₂ D₁ D₂ : ClosedBoundedConvex V) (z : V),
      z ∈ (C₁ : Set V) + C₂ →
      ∃ w ∈ (D₁ : Set V) + D₂, dist z w ≤ dist C₁ D₁ + dist C₂ D₂ + ε := by
    rintro C₁ C₂ D₁ D₂ _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    have h1 : Metric.hausdorffDist (C₁ : Set V) D₁ < dist C₁ D₁ + ε / 2 :=
      lt_add_of_pos_right _ (half_pos hε)
    have h2 : Metric.hausdorffDist (C₂ : Set V) D₂ < dist C₂ D₂ + ε / 2 :=
      lt_add_of_pos_right _ (half_pos hε)
    obtain ⟨y₁, hy₁, d₁⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt hx₁ h1 (C₁.hausdorffEDist_ne_top D₁)
    obtain ⟨y₂, hy₂, d₂⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt hx₂ h2 (C₂.hausdorffEDist_ne_top D₂)
    refine ⟨y₁ + y₂, Set.add_mem_add hy₁ hy₂, ?_⟩
    calc
      dist (x₁ + x₂) (y₁ + y₂) ≤ dist x₁ y₁ + dist x₂ y₂ := _root_.dist_add_add_le x₁ x₂ y₁ y₂
      _ ≤ (dist C₁ D₁ + ε / 2) + (dist C₂ D₂ + ε / 2) := add_le_add d₁.le d₂.le
      _ = dist C₁ D₁ + dist C₂ D₂ + ε := by ring
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) (hdir A₁ A₂ B₁ B₂) fun z hz ↦ ?_
  rw [dist_comm A₁ B₁, dist_comm A₂ B₂]
  exact hdir B₁ B₂ A₁ A₂ z hz

/-- Closure-Minkowski addition is jointly continuous on `ClosedBoundedConvex V`. -/
instance instContinuousAdd : ContinuousAdd (ClosedBoundedConvex V) where
  continuous_add := by
    rw [Metric.continuous_iff]
    rintro ⟨A₁, A₂⟩ ε hε
    refine ⟨ε / 2, half_pos hε, ?_⟩
    rintro ⟨B₁, B₂⟩ hB
    rw [Prod.dist_eq, max_lt_iff] at hB
    calc
      dist (B₁ + B₂) (A₁ + A₂) ≤ dist B₁ A₁ + dist B₂ A₂ := dist_add_add_le B₁ B₂ A₁ A₂
      _ < ε / 2 + ε / 2 := add_lt_add hB.1 hB.2
      _ = ε := add_halves ε

section T1Operations

variable [T1Space V]

/-- Hausdorff distance between singletons equals the point distance in `V`. -/
@[simp]
theorem dist_singleton (u v : V) : dist (singleton u) (singleton v) = dist u v := by
  rw [← hausdorffDist_coe, coe_singleton, coe_singleton, Metric.hausdorffDist_singleton]

/-- The singleton embedding `v ↦ ClosedBoundedConvex.singleton v` is an isometry. -/
theorem isometry_singleton : Isometry (singleton (V := V)) :=
  fun u v ↦ by
    rw [edist_dist, edist_dist, dist_singleton]

/-- Homogeneity of Hausdorff distance under real scalar dilation:
`dist (c • A) (c • B) = |c| * dist A B`. -/
theorem dist_smul (c : ℝ) (A B : ClosedBoundedConvex V) :
    dist (c • A) (c • B) = |c| * dist A B := by
  have hle : ∀ (a : ℝ) (C D : ClosedBoundedConvex V), dist (a • C) (a • D) ≤ |a| * dist C D := by
    intro a C D
    rcases eq_or_ne a 0 with rfl | ha
    · rw [← hausdorffDist_coe, coe_smul, coe_smul, Set.zero_smul_set C.nonempty,
        Set.zero_smul_set D.nonempty, Metric.hausdorffDist_self_zero, abs_zero, zero_mul]
    · have ha_pos : 0 < |a| := abs_pos.mpr ha
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hdir : ∀ (E F : ClosedBoundedConvex V) (z : V), z ∈ (a • E : ClosedBoundedConvex V) →
          ∃ w ∈ (a • F : ClosedBoundedConvex V), dist z w ≤ |a| * dist E F + ε := by
        rintro E F _ ⟨x, hx, rfl⟩
        have hlt : Metric.hausdorffDist (E : Set V) F < dist E F + ε / |a| :=
          lt_add_of_pos_right _ (div_pos hε ha_pos)
        obtain ⟨y, hy, dxy⟩ :=
          Metric.exists_dist_lt_of_hausdorffDist_lt hx hlt (E.hausdorffEDist_ne_top F)
        refine ⟨a • y, Set.smul_mem_smul_set hy, ?_⟩
        rw [dist_smul₀, Real.norm_eq_abs]
        calc
          |a| * dist x y ≤ |a| * (dist E F + ε / |a|) := mul_le_mul_of_nonneg_left dxy.le ha_pos.le
          _ = |a| * dist E F + ε := by
              rw [mul_add, mul_div_cancel₀ _ ha_pos.ne']
      refine Metric.hausdorffDist_le_of_mem_dist (by positivity) (hdir C D) fun z hz ↦ ?_
      rw [dist_comm C D]
      exact hdir D C z hz
  refine le_antisymm (hle c A B) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have h1 := hle c⁻¹ (c • A) (c • B)
    rw [inv_smul_smul₀ hc, inv_smul_smul₀ hc, abs_inv, inv_mul_eq_div, le_div_iff₀' hc_pos] at h1
    exact h1

/-- Translation invariance of Hausdorff distance by a singleton `{v}`:
`dist (singleton v + A) (singleton v + B) = dist A B`. -/
@[simp, grind =]
theorem dist_singleton_add (v : V) (A B : ClosedBoundedConvex V) :
    dist (singleton v + A) (singleton v + B) = dist A B := by
  rw [← hausdorffDist_coe, coe_singleton_add, coe_singleton_add,
    Metric.hausdorffDist_image (isometry_add_left v), hausdorffDist_coe]

/-- Translating a fixed `A : ClosedBoundedConvex V` by singletons `u` and `v` preserves the
point distance: `dist (singleton u + A) (singleton v + A) = dist u v`. -/
theorem dist_singleton_add_singleton (u v : V) (A : ClosedBoundedConvex V) :
    dist (singleton u + A) (singleton v + A) = dist u v := by
  refine le_antisymm ?_ ?_
  · calc
      dist (singleton u + A) (singleton v + A)
        ≤ dist (singleton u) (singleton v) + dist A A := dist_add_add_le _ _ _ _
      _ = dist u v := by simp
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨f, hf_norm, hf_val⟩ := exists_dual_vector'' ℝ (u - v)
    have hf_val' : f (u - v) = dist u v := by
      simpa [dist_eq_norm] using hf_val
    have h_bdd : BddAbove (f '' (A : Set V)) := by
      obtain ⟨M, hM_pos, hM⟩ := A.isBounded.exists_pos_norm_le
      refine ⟨M, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      calc
        f x ≤ ‖f x‖ := Real.le_norm_self _
        _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
        _ ≤ 1 * M := mul_le_mul hf_norm (hM x hx) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    let S : ℝ := sSup (f '' (A : Set V))
    have hlt : S - ε < S := sub_lt_self S hε
    obtain ⟨_, ⟨a, ha, rfl⟩, hfa⟩ := (lt_csSup_iff h_bdd (A.nonempty.image f)).mp hlt
    have hua : u + a ∈ ((singleton u + A : ClosedBoundedConvex V) : Set V) := by
      rw [coe_singleton_add]
      exact ⟨a, ha, rfl⟩
    have h_inf : dist u v ≤ Metric.infDist (u + a)
        ((singleton v + A : ClosedBoundedConvex V) : Set V) + ε := by
      rw [← sub_le_iff_le_add, Metric.le_infDist (singleton v + A).nonempty]
      intro w hw
      rw [coe_singleton_add] at hw
      obtain ⟨b, hb, rfl⟩ := hw
      have hfb : f b ≤ S := le_csSup h_bdd ⟨b, hb, rfl⟩
      have h_eq : f ((u + a) - (v + b)) = f (u - v) + f a - f b := by
        rw [show (u + a) - (v + b) = (u - v) + (a - b) by abel, f.map_add (u - v) (a - b),
          f.map_sub a b]
        ring
      have h_bound : dist u v - ε ≤ f ((u + a) - (v + b)) := by
        rw [h_eq, hf_val']
        linarith
      calc
        dist u v - ε ≤ f ((u + a) - (v + b)) := h_bound
        _ ≤ ‖f ((u + a) - (v + b))‖ := Real.le_norm_self _
        _ ≤ ‖f‖ * ‖(u + a) - (v + b)‖ := f.le_opNorm _
        _ ≤ 1 * ‖(u + a) - (v + b)‖ :=
            mul_le_mul_of_nonneg_right hf_norm (norm_nonneg _)
        _ = dist (u + a) (v + b) := by rw [one_mul, dist_eq_norm]
    exact h_inf.trans (add_le_add (Metric.infDist_le_hausdorffDist_of_mem hua
      ((singleton u + A).hausdorffEDist_ne_top (singleton v + A))) le_rfl)

private lemma dist_smul_self_le (c d : ℝ) (A : ClosedBoundedConvex V) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ x ∈ A, ‖x‖ ≤ M) :
    dist (c • A) (d • A) ≤ |c - d| * M := by
  refine Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (abs_nonneg _) hM_nonneg) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨d • x, Set.smul_mem_smul_set hx, ?_⟩
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨c • x, Set.smul_mem_smul_set hx, ?_⟩
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)

/-- Real scalar dilation is jointly continuous on `ℝ × ClosedBoundedConvex V`. -/
instance instContinuousSMul : ContinuousSMul ℝ (ClosedBoundedConvex V) where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨c₀, A₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨M, hM_pos, hM⟩ := A₀.isBounded.exists_pos_norm_le
    let δ₁ := ε / (2 * (|c₀| + 1))
    have hδ₁_pos : 0 < δ₁ := div_pos hε (by positivity)
    let δ₂ := min 1 (ε / (2 * M))
    have hδ₂_pos : 0 < δ₂ := lt_min zero_lt_one (div_pos hε (by positivity))
    refine ⟨min δ₂ δ₁, lt_min hδ₂_pos hδ₁_pos, ?_⟩
    rintro ⟨c, A⟩ h
    rw [Prod.dist_eq, max_lt_iff] at h
    have hc_lt : |c - c₀| < δ₂ := by
      simpa [Real.dist_eq] using lt_of_lt_of_le h.1 (min_le_left _ _)
    have hA_lt : dist A A₀ < δ₁ := lt_of_lt_of_le h.2 (min_le_right _ _)
    have hc_le1 : |c - c₀| < 1 := lt_of_lt_of_le hc_lt (min_le_left _ _)
    have hc_le2 : |c - c₀| < ε / (2 * M) := lt_of_lt_of_le hc_lt (min_le_right _ _)
    have hc_abs : |c| ≤ |c₀| + 1 := by
      have := abs_sub_abs_le_abs_sub c c₀
      linarith
    calc
      dist (c • A) (c₀ • A₀)
        ≤ dist (c • A) (c • A₀) + dist (c • A₀) (c₀ • A₀) := dist_triangle _ _ _
      _ = |c| * dist A A₀ + dist (c • A₀) (c₀ • A₀) := by rw [dist_smul]
      _ ≤ (|c₀| + 1) * dist A A₀ + |c - c₀| * M := by
          gcongr
          exact dist_smul_self_le c c₀ A₀ hM_pos.le hM
      _ < (|c₀| + 1) * (ε / (2 * (|c₀| + 1))) + (ε / (2 * M)) * M := by
          refine add_lt_add_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hc_le2 hM_pos)
          exact mul_le_mul_of_nonneg_left hA_lt.le (by positivity)
      _ = ε / 2 + ε / 2 := by
          have h1 : |c₀| + 1 ≠ 0 := by positivity
          have h2 : M ≠ 0 := hM_pos.ne'
          congr 1 <;> field_simp
      _ = ε := add_halves ε

end T1Operations

/-- View `A : ClosedBoundedConvex V` as an element of `TopologicalSpace.Closeds V` by forgetting
convexity, boundedness, and nonemptiness. -/
def toCloseds (A : ClosedBoundedConvex V) : TopologicalSpace.Closeds V :=
  ⟨A, A.isClosed⟩

/-- Definitional unfolding of `ClosedBoundedConvex.toCloseds`. -/
theorem toCloseds_def (A : ClosedBoundedConvex V) :
    A.toCloseds = ⟨A, A.isClosed⟩ := by
  rfl

/-- The underlying set of `A.toCloseds` coincides with the underlying set of `A`. -/
@[simp, grind =]
theorem coe_toCloseds (A : ClosedBoundedConvex V) :
    (A.toCloseds : Set V) = (A : Set V) := by
  rfl

/-- Membership in `A.toCloseds` coincides with membership in `A`. -/
@[simp, grind =]
theorem mem_toCloseds {A : ClosedBoundedConvex V} {x : V} :
    x ∈ A.toCloseds ↔ x ∈ A := by
  rfl

/-- `ClosedBoundedConvex.toCloseds` is injective. -/
theorem toCloseds_injective : Function.Injective (toCloseds (V := V)) :=
  fun _ _ h ↦ ClosedBoundedConvex.ext <|
    congrArg (SetLike.coe : TopologicalSpace.Closeds V → Set V) h

end PseudoMetric

section MetricCompleteness

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- When `V` is a real normed vector space, `ClosedBoundedConvex V` is a `MetricSpace` under the
Hausdorff distance. -/
noncomputable instance instMetricSpace : MetricSpace (ClosedBoundedConvex V) where
  eq_of_dist_eq_zero {A B} h := ClosedBoundedConvex.ext <|
    (A.isClosed.hausdorffDist_zero_iff_eq B.isClosed (A.hausdorffEDist_ne_top B)).1 h

/-- In a real normed vector space, `ClosedBoundedConvex.toCloseds` is an isometry into
`TopologicalSpace.Closeds V`. -/
theorem isometry_toCloseds : Isometry (toCloseds (V := V)) :=
  fun _ _ ↦ rfl

/-- The range of `ClosedBoundedConvex.toCloseds` in `TopologicalSpace.Closeds V` consists
precisely of nonempty bounded convex closed subsets of `V`. -/
theorem range_toCloseds :
    Set.range (toCloseds (V := V)) =
      {S : TopologicalSpace.Closeds V |
        Convex ℝ (S : Set V) ∧ Bornology.IsBounded (S : Set V) ∧ (S : Set V).Nonempty} := by
  ext S
  refine ⟨?_, fun ⟨hconv, hbdd, hne⟩ ↦ ⟨⟨S, hconv, S.isClosed, hbdd, hne⟩, rfl⟩⟩
  rintro ⟨A, rfl⟩
  exact ⟨A.convex, A.isBounded, A.nonempty⟩

/-- The range of `ClosedBoundedConvex.toCloseds` is closed in `TopologicalSpace.Closeds V`. -/
theorem isClosed_range_toCloseds : IsClosed (Set.range (toCloseds (V := V))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro Sseq S hSseq hlim
  choose Aseq hAseq using hSseq
  have hed : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ n ≥ N, edist (Sseq n) S < ε :=
    fun ε hε ↦ (EMetric.tendsto_atTop.mp hlim) ε hε
  obtain ⟨N, hN⟩ := hed 1 zero_lt_one
  have hNS_lt : Metric.hausdorffEDist (Aseq N : Set V) S < 1 := by
    simpa [← hAseq N, Closeds.edist_eq, coe_toCloseds] using hN N le_rfl
  have hNS_ne_top : Metric.hausdorffEDist (Aseq N : Set V) S ≠ ⊤ :=
    ne_top_of_lt (hNS_lt.trans ENNReal.one_lt_top)
  have hS_ne : (S : Set V).Nonempty :=
    Metric.nonempty_of_hausdorffEDist_ne_top (Aseq N).nonempty hNS_ne_top
  have hS_bdd : Bornology.IsBounded (S : Set V) := by
    obtain ⟨R, hR⟩ := (Aseq N).isBounded.subset_closedBall (0 : V)
    refine Metric.isBounded_closedBall (x := (0 : V)) (r := 1 + max R 0) |>.subset fun y hy ↦ ?_
    have hSN_lt : Metric.hausdorffEDist (S : Set V) (Aseq N : Set V) < 1 := by
      rwa [Metric.hausdorffEDist_comm]
    obtain ⟨x, hx, dyx⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hy hSN_lt
    have dyx_real : dist y x < 1 := by
      rwa [edist_dist, ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at dyx
    rw [Metric.mem_closedBall]
    calc
      dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
      _ ≤ 1 + max R 0 := add_le_add dyx_real.le ((hR hx).trans (le_max_left R 0))
  have hS_conv : Convex ℝ (S : Set V) := by
    intro x hx y hy a b ha hb hab
    rw [S.isClosed.mem_iff_infDist_zero hS_ne]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
    rw [zero_add]
    have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
    obtain ⟨n, hn⟩ := hed (ENNReal.ofReal (ε / 2)) hε_pos
    have hed_n : Metric.hausdorffEDist (Aseq n : Set V) S < ENNReal.ofReal (ε / 2) := by
      simpa [← hAseq n, Closeds.edist_eq, coe_toCloseds] using hn n le_rfl
    have hfin_n : Metric.hausdorffEDist (Aseq n : Set V) S ≠ ⊤ :=
      ne_top_of_lt (hed_n.trans ENNReal.ofReal_lt_top)
    have hdist_n : Metric.hausdorffDist (Aseq n : Set V) S < ε / 2 := by
      rw [Metric.hausdorffDist, ← ENNReal.toReal_ofReal (half_pos hε).le]
      exact (ENNReal.toReal_lt_toReal hfin_n ENNReal.ofReal_ne_top).mpr hed_n
    have hdist_comm : Metric.hausdorffDist (S : Set V) (Aseq n : Set V) < ε / 2 := by
      rwa [Metric.hausdorffDist_comm]
    have hfin_comm : Metric.hausdorffEDist (S : Set V) (Aseq n : Set V) ≠ ⊤ := by
      rwa [Metric.hausdorffEDist_comm]
    obtain ⟨xn, hxn, dxn⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx hdist_comm hfin_comm
    obtain ⟨yn, hyn, dyn⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy hdist_comm hfin_comm
    have hzn : a • xn + b • yn ∈ (Aseq n : Set V) := (Aseq n).convex hxn hyn ha hb hab
    obtain ⟨z, hz, dz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hzn hdist_n hfin_n
    refine (Metric.infDist_le_dist_of_mem hz).trans ?_
    calc
      dist (a • x + b • y) z
        ≤ dist (a • x + b • y) (a • xn + b • yn) + dist (a • xn + b • yn) z :=
          dist_triangle _ _ _
      _ = ‖a • (x - xn) + b • (y - yn)‖ + dist (a • xn + b • yn) z := by
          rw [dist_eq_norm, add_sub_add_comm, ← smul_sub, ← smul_sub]
      _ ≤ ‖a • (x - xn)‖ + ‖b • (y - yn)‖ + dist (a • xn + b • yn) z := by
          gcongr; exact norm_add_le _ _
      _ = a * dist x xn + b * dist y yn + dist (a • xn + b • yn) z := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
            ← dist_eq_norm, ← dist_eq_norm]
      _ ≤ a * (ε / 2) + b * (ε / 2) + ε / 2 := by gcongr
      _ = ε := by linear_combination (ε / 2) * hab
  exact ⟨⟨S, hS_conv, S.isClosed, hS_bdd, hS_ne⟩, rfl⟩

/-- `ClosedBoundedConvex.toCloseds` is a closed topological embedding into
`TopologicalSpace.Closeds V`. -/
theorem isClosedEmbedding_toCloseds :
    Topology.IsClosedEmbedding (toCloseds (V := V)) where
  __ := isometry_toCloseds.isEmbedding
  isClosed_range := isClosed_range_toCloseds

/-- If `V` is a complete real normed space, then `ClosedBoundedConvex V` is a complete metric
space under the Hausdorff distance. -/
instance instCompleteSpace [CompleteSpace V] : CompleteSpace (ClosedBoundedConvex V) :=
  isometry_toCloseds.isUniformInducing.completeSpace
    isClosedEmbedding_toCloseds.isClosed_range.isComplete

end MetricCompleteness

end ClosedBoundedConvex

/-! ### Isometric Cone Embedding of `ConvexBody V` and Compact-Envelope Selection -/

namespace ConvexBody

section Embedding

variable [SeminormedAddCommGroup V] [NormedSpace ℝ V] [T2Space V]

/-- Embed a compact convex body `K : ConvexBody V` into `ClosedBoundedConvex V`. -/
def toClosedBoundedConvex (K : ConvexBody V) : ClosedBoundedConvex V :=
  ⟨K.carrier, K.convex, K.isClosed, K.isBounded, K.nonempty⟩

/-- Definitional unfolding of `ConvexBody.toClosedBoundedConvex`. -/
theorem toClosedBoundedConvex_def (K : ConvexBody V) :
    K.toClosedBoundedConvex = ⟨K.carrier, K.convex, K.isClosed, K.isBounded, K.nonempty⟩ := by
  rfl

/-- The underlying set of `K.toClosedBoundedConvex` coincides with that of `K`. -/
@[simp, grind =]
theorem coe_toClosedBoundedConvex (K : ConvexBody V) :
    (K.toClosedBoundedConvex : Set V) = (K : Set V) := by
  rfl

/-- Membership in `K.toClosedBoundedConvex` coincides with membership in `K`. -/
@[simp, grind =]
theorem mem_toClosedBoundedConvex {K : ConvexBody V} {x : V} :
    x ∈ K.toClosedBoundedConvex ↔ x ∈ K := by
  rfl

/-- `ConvexBody.toClosedBoundedConvex` is injective. -/
theorem toClosedBoundedConvex_injective :
    Function.Injective (toClosedBoundedConvex (V := V)) :=
  fun _ _ h ↦ ConvexBody.ext <|
    congrArg (SetLike.coe : ClosedBoundedConvex V → Set V) h

/-- `ConvexBody.toClosedBoundedConvex` reflects and preserves subset inclusion. -/
@[simp]
theorem toClosedBoundedConvex_le_iff {K L : ConvexBody V} :
    K.toClosedBoundedConvex ≤ L.toClosedBoundedConvex ↔ K ≤ L := by
  rfl

/-- `ConvexBody.toClosedBoundedConvex` is an isometry with respect to the Hausdorff metrics. -/
theorem isometry_toClosedBoundedConvex :
    Isometry (toClosedBoundedConvex (V := V)) :=
  fun K L ↦ by
    rw [edist_dist, edist_dist, ← ClosedBoundedConvex.hausdorffDist_coe,
      coe_toClosedBoundedConvex, coe_toClosedBoundedConvex, ConvexBody.hausdorffDist_coe]

/-- The Hausdorff distance between `K.toClosedBoundedConvex` and `L.toClosedBoundedConvex` equals
`dist K L`. -/
@[simp, grind =]
theorem dist_toClosedBoundedConvex (K L : ConvexBody V) :
    dist K.toClosedBoundedConvex L.toClosedBoundedConvex = dist K L :=
  isometry_toClosedBoundedConvex.dist_eq K L

/-- `ConvexBody.toClosedBoundedConvex` preserves `0`. -/
@[simp]
theorem toClosedBoundedConvex_zero :
    (0 : ConvexBody V).toClosedBoundedConvex = 0 :=
  ClosedBoundedConvex.ext (by rfl)

/-- `ConvexBody.toClosedBoundedConvex` preserves Minkowski addition (since the Minkowski sum of
two compact sets is compact, hence closed). -/
@[simp]
theorem toClosedBoundedConvex_add (K L : ConvexBody V) :
    (K + L).toClosedBoundedConvex = K.toClosedBoundedConvex + L.toClosedBoundedConvex := by
  refine ClosedBoundedConvex.ext ?_
  rw [coe_toClosedBoundedConvex, ClosedBoundedConvex.coe_add, coe_toClosedBoundedConvex,
    coe_toClosedBoundedConvex, ConvexBody.coe_add]
  exact (K.isCompact.add L.isCompact).isClosed.closure_eq.symm

/-- `ConvexBody.toClosedBoundedConvex` preserves real scalar dilation. -/
@[simp]
theorem toClosedBoundedConvex_smul (c : ℝ) (K : ConvexBody V) :
    (c • K).toClosedBoundedConvex = c • K.toClosedBoundedConvex :=
  ClosedBoundedConvex.ext (by rfl)

/-- `ConvexBody.toClosedBoundedConvex` preserves nonnegative real scalar dilation. -/
theorem toClosedBoundedConvex_smul_nnreal (c : ℝ≥0) (K : ConvexBody V) :
    (c • K).toClosedBoundedConvex = c • K.toClosedBoundedConvex :=
  ClosedBoundedConvex.ext (by rfl)

/-- `ConvexBody.toClosedBoundedConvex` sends singletons to singletons. -/
@[simp]
theorem toClosedBoundedConvex_singleton (v : V) :
    (ConvexBody.singleton v).toClosedBoundedConvex = ClosedBoundedConvex.singleton v :=
  ClosedBoundedConvex.ext (by rfl)

end Embedding

end ConvexBody

namespace ClosedBoundedConvex

section BlaschkeCompactness

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Compact-envelope Blaschke selection in `ClosedBoundedConvex V`**: for any compact envelope
`W ⊆ V`, the set `{A : ClosedBoundedConvex V | (A : Set V) ⊆ W}` is compact in the Hausdorff
metric. -/
theorem isCompact_setOf_subset {W : Set V} (hW : IsCompact W) :
    IsCompact {A : ClosedBoundedConvex V | (A : Set V) ⊆ W} := by
  have h_eq : {A : ClosedBoundedConvex V | (A : Set V) ⊆ W} =
      ConvexBody.toClosedBoundedConvex '' {K : ConvexBody V | (K : Set V) ⊆ W} := by
    ext A
    refine ⟨fun hAW ↦ ?_, ?_⟩
    · refine ⟨⟨A, A.convex, hW.of_isClosed_subset A.isClosed hAW, A.nonempty⟩, hAW, ?_⟩
      exact ClosedBoundedConvex.ext (by rfl)
    · rintro ⟨K, hKW, rfl⟩
      exact hKW
  rw [h_eq]
  exact (ConvexBody.isCompact_setOf_subset hW).image
    ConvexBody.isometry_toClosedBoundedConvex.continuous

/-- Finite-dimensional closed-bounded-envelope Blaschke selection in `ClosedBoundedConvex V`. -/
theorem isCompact_setOf_subset_of_isClosed_of_isBounded [FiniteDimensional ℝ V] {B : Set V}
    (hB_cl : IsClosed B) (hB_bdd : Bornology.IsBounded B) :
    IsCompact {A : ClosedBoundedConvex V | (A : Set V) ⊆ B} :=
  isCompact_setOf_subset (Metric.isCompact_of_isClosed_isBounded hB_cl hB_bdd)

end BlaschkeCompactness

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- In infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) 2`, the closed unit ball
`ClosedBoundedConvex.closedBall 0 zero_le_one` is closed, bounded, and convex, yet NOT compact. -/
theorem not_isCompact_coe_closedBall_lpTwo :
    ¬ IsCompact ((closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) zero_le_one :
      ClosedBoundedConvex (lp (fun _ : ℕ ↦ ℝ) 2)) : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro hcomp
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_mem : ∀ n, e n ∈
      ((closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) zero_le_one :
        ClosedBoundedConvex (lp (fun _ : ℕ ↦ ℝ) 2)) : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    intro n
    rw [coe_closedBall, Metric.mem_closedBall, dist_zero_right]
    have hp : (0 : ℝ≥0∞) < 2 := by norm_num
    rw [show e n = lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) from rfl,
      lp.norm_single (E := fun _ : ℕ ↦ ℝ) hp n (1 : ℝ), norm_one]
  obtain ⟨x, _, φ, hφ, htend⟩ := hcomp.tendsto_subseq he_mem
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp htend.cauchySeq) (1 / 2) (by norm_num)
  have hne : φ (N + 1) ≠ φ N := (hφ (Nat.lt_succ_self N)).ne'
  have h_dist_lt : dist (e (φ N)) (e (φ (N + 1))) < 1 / 2 :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  have h_coord : (e (φ N) - e (φ (N + 1))) (φ N) = 1 := by
    change (⇑(lp.single (E := fun _ : ℕ ↦ ℝ) 2 (φ N) (1 : ℝ) -
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 (φ (N + 1)) (1 : ℝ))) (φ N) = 1
    rw [FunLike.coe_sub, Pi.sub_apply, lp.single_apply_self, lp.single_apply_ne _ _ _ hne.symm,
      sub_zero]
  have h_ge_one : (1 : ℝ) ≤ dist (e (φ N)) (e (φ (N + 1))) := by
    rw [dist_eq_norm]
    calc
      (1 : ℝ) = ‖(e (φ N) - e (φ (N + 1))) (φ N)‖ := by rw [h_coord, norm_one]
      _ ≤ ‖e (φ N) - e (φ (N + 1))‖ := lp.norm_apply_le_norm (by norm_num) _ (φ N)
  linarith

/-- Consequently, `closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) zero_le_one` lies outside the range of
`ConvexBody.toClosedBoundedConvex`, witnessing strict generality of `ClosedBoundedConvex` over
`ConvexBody`. -/
theorem not_mem_range_toClosedBoundedConvex_closedBall_lpTwo :
    closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) zero_le_one ∉
      Set.range (ConvexBody.toClosedBoundedConvex (V := lp (fun _ : ℕ ↦ ℝ) 2)) := by
  rintro ⟨K, hK⟩
  apply not_isCompact_coe_closedBall_lpTwo
  rw [← hK, ConvexBody.coe_toClosedBoundedConvex]
  exact K.isCompact

/-- On `ℝ`, the closed ball `closedBall x₀ hr` has metric diameter `2 * r`. -/
theorem diam_closedBall_real (x₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Metric.diam ((closedBall x₀ hr : ClosedBoundedConvex ℝ) : Set ℝ) = 2 * r := by
  rw [coe_closedBall, Real.closedBall_eq_Icc, Real.diam_Icc (by linarith)]
  ring

/-- On `ℝ`, the closed ball `closedBall 0 hr` has `normSet = r`. -/
theorem normSet_closedBall_zero_real {r : ℝ} (hr : 0 ≤ r) :
    normSet ((closedBall (0 : ℝ) hr : ClosedBoundedConvex ℝ) : Set ℝ) = r := by
  refine le_antisymm ?_ ?_
  · rw [normSet_le_iff (closedBall (0 : ℝ) hr).nonempty (closedBall (0 : ℝ) hr).isBounded]
    intro x hx
    simpa [coe_closedBall, Real.dist_eq] using hx
  · have hr_mem : r ∈ ((closedBall (0 : ℝ) hr : ClosedBoundedConvex ℝ) : Set ℝ) := by
      simp [abs_of_nonneg hr]
    have h := norm_le_normSet (closedBall (0 : ℝ) hr).isBounded hr_mem
    simpa [Real.norm_eq_abs, abs_of_nonneg hr] using h

end Witnesses

end ClosedBoundedConvex

namespace Metric

/-- Asymmetry witness for `oneSidedHausdorffDist` on `ℝ`:
`oneSidedHausdorffDist {0} (Set.Icc 0 1) = 1`. -/
theorem oneSidedHausdorffDist_singleton_zero_Icc_zero_one :
    oneSidedHausdorffDist ({0} : Set ℝ) (Set.Icc 0 1) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [oneSidedHausdorffDist_le_iff (Set.singleton_nonempty 0) (Metric.isBounded_Icc 0 1)
      zero_le_one]
    intro b hb
    rw [infDist_singleton, Real.dist_eq, sub_zero, abs_of_nonneg hb.1]
    exact hb.2
  · have h_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h_le : infDist (1 : ℝ) ({0} : Set ℝ) ≤
        oneSidedHausdorffDist ({0} : Set ℝ) (Set.Icc 0 1) :=
      (oneSidedHausdorffDist_le_iff (Set.singleton_nonempty 0) (Metric.isBounded_Icc 0 1)
        oneSidedHausdorffDist_nonneg).mp le_rfl 1 h_mem
    simpa [infDist_singleton, Real.dist_eq] using h_le

/-- Asymmetry witness for `oneSidedHausdorffDist` on `ℝ`:
`oneSidedHausdorffDist (Set.Icc 0 1) {0} = 0`. -/
theorem oneSidedHausdorffDist_Icc_zero_one_singleton_zero :
    oneSidedHausdorffDist (Set.Icc (0 : ℝ) 1) ({0} : Set ℝ) = 0 := by
  refine le_antisymm ?_ oneSidedHausdorffDist_nonneg
  rw [oneSidedHausdorffDist_le_iff (nonempty_Icc.mpr zero_le_one) Bornology.isBounded_singleton
    le_rfl]
  intro b hb
  obtain rfl := Set.mem_singleton_iff.mp hb
  exact (infDist_zero_of_mem (Set.left_mem_Icc.mpr (zero_le_one (α := ℝ)))).le

end Metric
