module

public import PaperLib.Geometry.Convex.JohnUniqueness

/-!
# Inclusion Representations, Closed Balls, Sphere Orders, and Ellipsoid Orders

This module defines closed metric balls of nonnegative radius (`PaperLib.Metric.IsClosedBall`),
set-inclusion representations of preorders and partially ordered sets
(`PaperLib.Order.IsInclusionRep`), and Euclidean sphere and ellipsoid containment orders
(`PaperLib.Order.IsSphereOrderIn`, `PaperLib.Order.IsSphereOrder`,
`PaperLib.Order.IsEllipsoidOrderIn`, `PaperLib.Order.IsEllipsoidOrder`). All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Metric.IsClosedBall`: predicate asserting that a subset of a pseudo-metric space is a
  closed ball of nonnegative radius.
- `PaperLib.Order.IsInclusionRep`: predicate asserting that `F : P → Set α` satisfies
  `x ≤ y ↔ F x ⊆ F y`.
- `PaperLib.Order.IsInclusionRep.orderEmbedding`: order embedding `P ↪o Set α` induced by an
  inclusion representation of a partial order.
- `PaperLib.Order.IsSphereOrderIn`, `PaperLib.Order.IsSphereOrder`: Euclidean closed-ball
  inclusion representability in `ℝ^k` and in some `ℝ^k` (`k ≥ 1`).
- `PaperLib.Order.IsEllipsoidOrderIn`, `PaperLib.Order.IsEllipsoidOrder`: affine ellipsoid
  inclusion representability in `ℝ^k` and in some `ℝ^k` (`k ≥ 1`).

## Main results

- `PaperLib.Metric.isClosedBall_closedBall`, `PaperLib.Metric.isClosedBall_singleton`,
  `PaperLib.Metric.not_isClosedBall_empty`, `PaperLib.Metric.IsClosedBall.nonempty`,
  `PaperLib.Metric.IsClosedBall.convex`, `PaperLib.Metric.IsClosedBall.isCompact`: basic properties
  of closed balls of nonnegative radius.
- `PaperLib.Order.IsInclusionRep.injective`, `PaperLib.Order.IsInclusionRep.comp_orderEmbedding`,
  `PaperLib.Order.IsInclusionRep.image_of_injective`, `PaperLib.Order.isInclusionRep_Iic`:
  injectivity, functoriality, and principal down-set representation.
- `PaperLib.Order.IsSphereOrderIn.of_orderEmbedding`, `PaperLib.OrderIso.isSphereOrderIn_iff`,
  `PaperLib.Order.IsSphereOrder.of_orderEmbedding`, `PaperLib.OrderIso.isSphereOrder_iff`,
  `PaperLib.Order.IsEllipsoidOrderIn.of_orderEmbedding`, `PaperLib.OrderIso.isEllipsoidOrderIn_iff`,
  `PaperLib.Order.IsEllipsoidOrder.of_orderEmbedding`, `PaperLib.OrderIso.isEllipsoidOrder_iff`:
  hereditary pullback along order embeddings and invariance under order isomorphisms.

## References

* G. Brightwell and P. M. Winkler, *Sphere orders*, Order **6** (1989), 235–240,
  doi:10.1007/bf00563524.
* P. C. Fishburn and W. T. Trotter, *Geometric containment orders: a survey*, Order **15** (1998),
  167–182, doi:10.1023/a:1006110326269.
* Kira Adaricheva, Arav Agarwal, Na'ama Nevo, *Representation of convex geometries of convex
  dimension 3 by spheres*, arXiv:2308.07384 (2023) (source licensed under CC BY 4.0).
-/

public section

open Function Set

namespace PaperLib.Metric

section ClosedBall

variable {E : Type*} [PseudoMetricSpace E]

/-- A subset `S` of a pseudo-metric space `E` is a closed ball if `S = Metric.closedBall c r` for
some center `c : E` and nonnegative radius `0 ≤ r` (allowing `r = 0` for singletons, while
excluding negative radii so every closed ball is nonempty). -/
@[expose]
def IsClosedBall (S : Set E) : Prop :=
  ∃ (c : E) (r : ℝ), 0 ≤ r ∧ S = Metric.closedBall c r

/-- Definitional equality for `PaperLib.Metric.IsClosedBall`. -/
theorem isClosedBall_def (S : Set E) :
    IsClosedBall S = ∃ (c : E) (r : ℝ), 0 ≤ r ∧ S = Metric.closedBall c r :=
  rfl

/-- Logical characterization of `PaperLib.Metric.IsClosedBall`. -/
@[grind =]
theorem isClosedBall_iff {S : Set E} :
    IsClosedBall S ↔ ∃ (c : E) (r : ℝ), 0 ≤ r ∧ S = Metric.closedBall c r :=
  Iff.rfl

/-- Every `Metric.closedBall c r` with `0 ≤ r` satisfies `PaperLib.Metric.IsClosedBall`. -/
theorem isClosedBall_closedBall (c : E) {r : ℝ} (hr : 0 ≤ r) :
    IsClosedBall (Metric.closedBall c r) :=
  ⟨c, r, hr, rfl⟩

/-- Every singleton `{c}` in a metric space is a closed ball of radius `0`. -/
@[simp]
theorem isClosedBall_singleton {X : Type*} [MetricSpace X] (c : X) :
    IsClosedBall ({c} : Set X) :=
  ⟨c, 0, le_rfl, Metric.closedBall_zero.symm⟩

/-- Every set satisfying `PaperLib.Metric.IsClosedBall` is nonempty. -/
theorem IsClosedBall.nonempty {S : Set E} (hS : IsClosedBall S) : S.Nonempty := by
  rcases hS with ⟨c, r, hr, rfl⟩
  exact ⟨c, Metric.mem_closedBall_self hr⟩

/-- The empty set is never a closed ball of nonnegative radius. -/
@[simp]
theorem not_isClosedBall_empty : ¬ IsClosedBall (∅ : Set E) :=
  fun h ↦ not_nonempty_empty h.nonempty

/-- In a real seminormed vector space, every closed ball is convex. -/
theorem IsClosedBall.convex {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} (hS : IsClosedBall S) : Convex ℝ S := by
  rcases hS with ⟨c, r, _, rfl⟩
  exact convex_closedBall c r

/-- In a proper pseudo-metric space, every closed ball is compact. -/
theorem IsClosedBall.isCompact [ProperSpace E] {S : Set E} (hS : IsClosedBall S) :
    IsCompact S := by
  rcases hS with ⟨c, r, _, rfl⟩
  exact isCompact_closedBall c r

end ClosedBall

end PaperLib.Metric

namespace PaperLib.Order

/-! ### Inclusion Representations -/

section InclusionRep

variable {P Q α β : Type*}

/-- A map `F : P → Set α` is an inclusion representation of `(P, ≤)` if `x ≤ y ↔ F x ⊆ F y` for
all `x, y : P`. -/
@[expose]
def IsInclusionRep [LE P] (F : P → Set α) : Prop :=
  ∀ ⦃x y : P⦄, x ≤ y ↔ F x ⊆ F y

/-- Definitional equality for `PaperLib.Order.IsInclusionRep`. -/
theorem isInclusionRep_def [LE P] (F : P → Set α) :
    IsInclusionRep F = ∀ ⦃x y : P⦄, x ≤ y ↔ F x ⊆ F y :=
  rfl

/-- Logical characterization of `PaperLib.Order.IsInclusionRep`. -/
@[grind =]
theorem isInclusionRep_iff [LE P] {F : P → Set α} :
    IsInclusionRep F ↔ ∀ ⦃x y : P⦄, x ≤ y ↔ F x ⊆ F y :=
  Iff.rfl

/-- Order-inclusion biconditional for an inclusion representation. -/
theorem IsInclusionRep.le_iff_subset [LE P] {F : P → Set α} (hF : IsInclusionRep F) {x y : P} :
    x ≤ y ↔ F x ⊆ F y :=
  @hF x y

/-- Monotonicity of an inclusion representation: `x ≤ y → F x ⊆ F y`. -/
theorem IsInclusionRep.subset_of_le [LE P] {F : P → Set α} (hF : IsInclusionRep F) {x y : P}
    (hxy : x ≤ y) : F x ⊆ F y :=
  (@hF x y).mp hxy

/-- Order reflection of an inclusion representation: `F x ⊆ F y → x ≤ y`. -/
theorem IsInclusionRep.le_of_subset [LE P] {F : P → Set α} (hF : IsInclusionRep F) {x y : P}
    (hsub : F x ⊆ F y) : x ≤ y :=
  (@hF x y).mpr hsub

/-- On a partially ordered type `P`, every inclusion representation `F : P → Set α` is injective. -/
theorem IsInclusionRep.injective [PartialOrder P] {F : P → Set α} (hF : IsInclusionRep F) :
    Injective F :=
  fun _ _ hEq ↦ le_antisymm (hF.le_of_subset hEq.subset) (hF.le_of_subset hEq.superset)

/-- On a partially ordered type `P`, an inclusion representation `F : P → Set α` bundles as an
order embedding `P ↪o Set α`. -/
@[expose]
def IsInclusionRep.orderEmbedding [PartialOrder P] {F : P → Set α} (hF : IsInclusionRep F) :
    P ↪o Set α where
  toFun := F
  inj' := hF.injective
  map_rel_iff' := @fun x y ↦ (@hF x y).symm

/-- Coercion of `PaperLib.Order.IsInclusionRep.orderEmbedding` to the underlying map. -/
@[simp]
theorem IsInclusionRep.coe_orderEmbedding [PartialOrder P] {F : P → Set α}
    (hF : IsInclusionRep F) : ⇑hF.orderEmbedding = F :=
  rfl

/-- Pulling back an inclusion representation along an order embedding yields an inclusion
representation. -/
theorem IsInclusionRep.comp_orderEmbedding [Preorder P] [Preorder Q] {F : P → Set α}
    (hF : IsInclusionRep F) (e : Q ↪o P) : IsInclusionRep (F ∘ e) :=
  fun x y ↦ e.map_rel_iff.symm.trans (@hF (e x) (e y))

/-- Pushing an inclusion representation forward by set image along an injective map yields an
inclusion representation. -/
theorem IsInclusionRep.image_of_injective [LE P] {F : P → Set α} (hF : IsInclusionRep F)
    {g : α → β} (hg : Injective g) : IsInclusionRep (fun x ↦ g '' F x) :=
  fun x y ↦ (@hF x y).trans (image_subset_image_iff hg).symm

/-- On any preorder `P`, the principal down-set map `x ↦ Set.Iic x = {y : P | y ≤ x}` is an
inclusion representation. -/
theorem isInclusionRep_Iic [Preorder P] : IsInclusionRep (Set.Iic : P → Set P) :=
  fun _ _ ↦ Iic_subset_Iic.symm

end InclusionRep

/-! ### Sphere Orders and Ellipsoid Orders -/

section GeometricOrders

/-- A type `P` equipped with `(· ≤ ·)` is a sphere order in `ℝ^k` if it admits an inclusion
representation assigning a closed Euclidean ball (`PaperLib.Metric.IsClosedBall`) in
`EuclideanSpace ℝ (Fin k)` to each element of `P`. -/
@[expose]
def IsSphereOrderIn (k : ℕ) (P : Type*) [LE P] : Prop :=
  ∃ F : P → Set (EuclideanSpace ℝ (Fin k)),
    (∀ x, PaperLib.Metric.IsClosedBall (F x)) ∧ IsInclusionRep F

/-- Definitional equality for `PaperLib.Order.IsSphereOrderIn`. -/
theorem isSphereOrderIn_def (k : ℕ) (P : Type*) [LE P] :
    IsSphereOrderIn k P =
      ∃ F : P → Set (EuclideanSpace ℝ (Fin k)),
        (∀ x, PaperLib.Metric.IsClosedBall (F x)) ∧ IsInclusionRep F :=
  rfl

/-- Logical characterization of `PaperLib.Order.IsSphereOrderIn`. -/
@[grind =]
theorem isSphereOrderIn_iff {k : ℕ} {P : Type*} [LE P] :
    IsSphereOrderIn k P ↔
      ∃ F : P → Set (EuclideanSpace ℝ (Fin k)),
        (∀ x, PaperLib.Metric.IsClosedBall (F x)) ∧ IsInclusionRep F :=
  Iff.rfl

/-- A type `P` equipped with `(· ≤ ·)` is a sphere order if there exists `k ≥ 1` such that `P` is
a sphere order in `ℝ^k`. -/
@[expose]
def IsSphereOrder (P : Type*) [LE P] : Prop :=
  ∃ k ≥ 1, IsSphereOrderIn k P

/-- Definitional equality for `PaperLib.Order.IsSphereOrder`. -/
theorem isSphereOrder_def (P : Type*) [LE P] :
    IsSphereOrder P = ∃ k ≥ 1, IsSphereOrderIn k P :=
  rfl

/-- Logical characterization of `PaperLib.Order.IsSphereOrder`. -/
@[grind =]
theorem isSphereOrder_iff {P : Type*} [LE P] :
    IsSphereOrder P ↔ ∃ k ≥ 1, IsSphereOrderIn k P :=
  Iff.rfl

/-- Any sphere order in `ℝ^k` with `1 ≤ k` is a sphere order. -/
theorem IsSphereOrderIn.isSphereOrder {k : ℕ} {P : Type*} [LE P] (hk : 1 ≤ k)
    (h : IsSphereOrderIn k P) : IsSphereOrder P :=
  ⟨k, hk, h⟩

/-- Sphere-order representability in `ℝ^k` pulls back along order embeddings. -/
theorem IsSphereOrderIn.of_orderEmbedding {k : ℕ} {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ↪o Q) (h : IsSphereOrderIn k Q) : IsSphereOrderIn k P := by
  rcases h with ⟨F, hball, hrep⟩
  exact ⟨F ∘ e, fun x ↦ hball (e x), hrep.comp_orderEmbedding e⟩

/-- Sphere-order representability pulls back along order embeddings. -/
theorem IsSphereOrder.of_orderEmbedding {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ↪o Q) (h : IsSphereOrder Q) : IsSphereOrder P := by
  rcases h with ⟨k, hk, hQ⟩
  exact ⟨k, hk, hQ.of_orderEmbedding e⟩

/-- A type `P` equipped with `(· ≤ ·)` is an ellipsoid order in `ℝ^k` if it admits an inclusion
representation assigning an affine ellipsoid (`Convex.IsEllipsoid`) in
`EuclideanSpace ℝ (Fin k)` to each element of `P`. -/
@[expose]
def IsEllipsoidOrderIn (k : ℕ) (P : Type*) [LE P] : Prop :=
  ∃ F : P → Set (EuclideanSpace ℝ (Fin k)), (∀ x, Convex.IsEllipsoid (F x)) ∧ IsInclusionRep F

/-- Definitional equality for `PaperLib.Order.IsEllipsoidOrderIn`. -/
theorem isEllipsoidOrderIn_def (k : ℕ) (P : Type*) [LE P] :
    IsEllipsoidOrderIn k P =
      ∃ F : P → Set (EuclideanSpace ℝ (Fin k)),
        (∀ x, Convex.IsEllipsoid (F x)) ∧ IsInclusionRep F :=
  rfl

/-- Logical characterization of `PaperLib.Order.IsEllipsoidOrderIn`. -/
@[grind =]
theorem isEllipsoidOrderIn_iff {k : ℕ} {P : Type*} [LE P] :
    IsEllipsoidOrderIn k P ↔
      ∃ F : P → Set (EuclideanSpace ℝ (Fin k)),
        (∀ x, Convex.IsEllipsoid (F x)) ∧ IsInclusionRep F :=
  Iff.rfl

/-- A type `P` equipped with `(· ≤ ·)` is an ellipsoid order if there exists `k ≥ 1` such that `P`
is an ellipsoid order in `ℝ^k`. -/
@[expose]
def IsEllipsoidOrder (P : Type*) [LE P] : Prop :=
  ∃ k ≥ 1, IsEllipsoidOrderIn k P

/-- Definitional equality for `PaperLib.Order.IsEllipsoidOrder`. -/
theorem isEllipsoidOrder_def (P : Type*) [LE P] :
    IsEllipsoidOrder P = ∃ k ≥ 1, IsEllipsoidOrderIn k P :=
  rfl

/-- Logical characterization of `PaperLib.Order.IsEllipsoidOrder`. -/
@[grind =]
theorem isEllipsoidOrder_iff {P : Type*} [LE P] :
    IsEllipsoidOrder P ↔ ∃ k ≥ 1, IsEllipsoidOrderIn k P :=
  Iff.rfl

/-- Any ellipsoid order in `ℝ^k` with `1 ≤ k` is an ellipsoid order. -/
theorem IsEllipsoidOrderIn.isEllipsoidOrder {k : ℕ} {P : Type*} [LE P] (hk : 1 ≤ k)
    (h : IsEllipsoidOrderIn k P) : IsEllipsoidOrder P :=
  ⟨k, hk, h⟩

/-- Ellipsoid-order representability in `ℝ^k` pulls back along order embeddings. -/
theorem IsEllipsoidOrderIn.of_orderEmbedding {k : ℕ} {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ↪o Q) (h : IsEllipsoidOrderIn k Q) : IsEllipsoidOrderIn k P := by
  rcases h with ⟨F, hell, hrep⟩
  exact ⟨F ∘ e, fun x ↦ hell (e x), hrep.comp_orderEmbedding e⟩

/-- Ellipsoid-order representability pulls back along order embeddings. -/
theorem IsEllipsoidOrder.of_orderEmbedding {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ↪o Q) (h : IsEllipsoidOrder Q) : IsEllipsoidOrder P := by
  rcases h with ⟨k, hk, hQ⟩
  exact ⟨k, hk, hQ.of_orderEmbedding e⟩

end GeometricOrders

end PaperLib.Order

namespace PaperLib.OrderIso

section GeometricOrderIso

/-- Invariance of `PaperLib.Order.IsSphereOrderIn` under order isomorphisms. -/
theorem isSphereOrderIn_iff {k : ℕ} {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) :
    PaperLib.Order.IsSphereOrderIn k P ↔ PaperLib.Order.IsSphereOrderIn k Q :=
  ⟨fun h ↦ h.of_orderEmbedding e.symm.toOrderEmbedding,
    fun h ↦ h.of_orderEmbedding e.toOrderEmbedding⟩

/-- Invariance of `PaperLib.Order.IsSphereOrder` under order isomorphisms. -/
theorem isSphereOrder_iff {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) :
    PaperLib.Order.IsSphereOrder P ↔ PaperLib.Order.IsSphereOrder Q :=
  ⟨fun h ↦ h.of_orderEmbedding e.symm.toOrderEmbedding,
    fun h ↦ h.of_orderEmbedding e.toOrderEmbedding⟩

/-- Invariance of `PaperLib.Order.IsEllipsoidOrderIn` under order isomorphisms. -/
theorem isEllipsoidOrderIn_iff {k : ℕ} {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) :
    PaperLib.Order.IsEllipsoidOrderIn k P ↔ PaperLib.Order.IsEllipsoidOrderIn k Q :=
  ⟨fun h ↦ h.of_orderEmbedding e.symm.toOrderEmbedding,
    fun h ↦ h.of_orderEmbedding e.toOrderEmbedding⟩

/-- Invariance of `PaperLib.Order.IsEllipsoidOrder` under order isomorphisms. -/
theorem isEllipsoidOrder_iff {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) :
    PaperLib.Order.IsEllipsoidOrder P ↔ PaperLib.Order.IsEllipsoidOrder Q :=
  ⟨fun h ↦ h.of_orderEmbedding e.symm.toOrderEmbedding,
    fun h ↦ h.of_orderEmbedding e.toOrderEmbedding⟩

end GeometricOrderIso

end PaperLib.OrderIso
