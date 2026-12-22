module

public import PaperLib.Topology.Coarse.Hyperballean
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Coarse Groups and Group Ideals

This module develops the theory of left and right coarse groups (also called coarse structures
compatible with a group operation) and group ideals on top of `CoarseSpace` and `IsAsymorphism`,
following Protasov–Protasova, Nicas–Rosenthal, and Dikranjan–Zava, in both multiplicative
(`[Group G]`) and additive (`[AddGroup G]`, via `@[to_additive]`) forms.

## Main declarations

- **Left and right coarse groups**: `CoarseSpace.leftTranslateRel`, `CoarseSpace.rightTranslateRel`,
  `CoarseSpace.IsLeftGroupCoarse`, `CoarseSpace.IsRightGroupCoarse`,
  `CoarseSpace.isLeftGroupCoarse_iff_uniformlyBornologous`,
  `CoarseSpace.isRightGroupCoarse_iff_uniformlyBornologous` (and their additive counterparts
  `CoarseSpace.IsLeftAddGroupCoarse`, `CoarseSpace.IsRightAddGroupCoarse`, etc.).
- **Group ideals**: `CoarseSpace.GroupIdeal`, `CoarseSpace.GroupIdeal.instSetLike`,
  `CoarseSpace.GroupIdeal.empty_mem`, `CoarseSpace.GroupIdeal.toSubgroup` (and additive
  `CoarseSpace.AddGroupIdeal`, `CoarseSpace.AddGroupIdeal.toAddSubgroup`).
- **Entourages and ideal-induced coarse structures**: `CoarseSpace.leftGroupEntourage`,
  `CoarseSpace.rightGroupEntourage`, `CoarseSpace.ofGroupIdealLeft`,
  `CoarseSpace.ofGroupIdealRight`, `CoarseSpace.isControlled_ofGroupIdealLeft_iff`,
  `CoarseSpace.isBase_ofGroupIdealLeft`, `CoarseSpace.isLeftGroupCoarse_ofGroupIdealLeft`,
  `CoarseSpace.isControlled_ofGroupIdealRight_iff`, `CoarseSpace.isBase_ofGroupIdealRight`,
  `CoarseSpace.isRightGroupCoarse_ofGroupIdealRight` (and additive counterparts
  `CoarseSpace.leftAddGroupEntourage`, `CoarseSpace.ofAddGroupIdealLeft`, etc.).
- **Inversion asymorphism**: `CoarseSpace.isAsymorphism_inv_ofGroupIdealLeft_right`
  (and `CoarseSpace.isAsymorphism_neg_ofAddGroupIdealLeft_right`).
- **Nicas–Rosenthal characterization**: `CoarseSpace.groupIdealOfCoarse`,
  `CoarseSpace.mem_groupIdealOfCoarse_iff`, `CoarseSpace.mem_groupIdealOfCoarse_iff_isControlled`,
  `CoarseSpace.eq_ofGroupIdealLeft_groupIdealOfCoarse`,
  `CoarseSpace.groupIdealOfCoarse_ofGroupIdealLeft`,
  `CoarseSpace.isLeftGroupCoarse_iff_exists_groupIdeal` (and additive counterparts).
- **Standard group ideals**: `CoarseSpace.GroupIdeal.bot`, `CoarseSpace.GroupIdeal.top`,
  `CoarseSpace.GroupIdeal.finitary`, `CoarseSpace.GroupIdeal.ofPseudoMetric`,
  `CoarseSpace.ofGroupIdealLeft_bot`, `CoarseSpace.ofGroupIdealLeft_top`,
  `CoarseSpace.isControlled_ofGroupIdealLeft_finitary_iff`,
  `CoarseSpace.ofGroupIdealLeft_ofPseudoMetric_eq` (and additive counterparts).
- **Closure properties**: `CoarseSpace.IsLeftGroupCoarse.prod`,
  `CoarseSpace.IsLeftGroupCoarse.subgroup`, `CoarseSpace.isLeftGroupCoarse_bot`,
  `CoarseSpace.isLeftGroupCoarse_top` (and additive counterparts).

## Axiom audit

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Najmeh Khajoei, *Unified dynamical systems on coarse spaces*, arXiv:2105.02729 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Set
open scoped SetRel

namespace CoarseSpace

/-! ### 1. Left and Right Coarse Groups -/

section CoarseGroupClass

/-- The union of all left translates `(g * ·, g * ·) '' E` of a binary relation `E` on a group `G`.
-/
@[to_additive leftAddTranslateRel /-- The union of all left translates `(g + ·, g + ·) '' E` of a
binary relation `E` on an additive group `G`. -/]
def leftTranslateRel {G : Type*} [Group G] (E : SetRel G G) : SetRel G G :=
  {p : G × G | ∃ g : G, ∃ q ∈ E, p = (g * q.1, g * q.2)}

/-- Definitional unfolding of `CoarseSpace.leftTranslateRel`. -/
@[to_additive leftAddTranslateRel_def /-- Definitional unfolding of
`CoarseSpace.leftAddTranslateRel`. -/]
theorem leftTranslateRel_def {G : Type*} [Group G] (E : SetRel G G) :
    leftTranslateRel E = {p : G × G | ∃ g : G, ∃ q ∈ E, p = (g * q.1, g * q.2)} :=
  by rfl

/-- Membership characterization of `CoarseSpace.leftTranslateRel`. -/
@[to_additive (attr := simp, grind =) mem_leftAddTranslateRel_iff /-- Membership characterization
of `CoarseSpace.leftAddTranslateRel`. -/]
theorem mem_leftTranslateRel_iff {G : Type*} [Group G] {E : SetRel G G} {p : G × G} :
    p ∈ leftTranslateRel E ↔ ∃ g : G, ∃ q ∈ E, p = (g * q.1, g * q.2) :=
  Iff.rfl

/-- `leftTranslateRel E` is the indexed union of all left-multiplication images of `E`. -/
@[to_additive leftAddTranslateRel_eq_iUnion /-- `leftAddTranslateRel E` is the indexed union of
all left-addition images of `E`. -/]
theorem leftTranslateRel_eq_iUnion {G : Type*} [Group G] (E : SetRel G G) :
    leftTranslateRel E = ⋃ g : G, Prod.map (g * ·) (g * ·) '' E := by
  ext p
  simp only [mem_leftTranslateRel_iff, mem_iUnion, mem_image]
  exact ⟨fun ⟨g, q, hq, hEq⟩ ↦ ⟨g, q, hq, hEq.symm⟩,
    fun ⟨g, q, hq, hEq⟩ ↦ ⟨g, q, hq, hEq.symm⟩⟩

/-- The union of all right translates `(· * g, · * g) '' E` of a binary relation `E` on a group
`G`. -/
@[to_additive rightAddTranslateRel /-- The union of all right translates `(· + g, · + g) '' E` of
a binary relation `E` on an additive group `G`. -/]
def rightTranslateRel {G : Type*} [Group G] (E : SetRel G G) : SetRel G G :=
  {p : G × G | ∃ g : G, ∃ q ∈ E, p = (q.1 * g, q.2 * g)}

/-- Definitional unfolding of `CoarseSpace.rightTranslateRel`. -/
@[to_additive rightAddTranslateRel_def /-- Definitional unfolding of
`CoarseSpace.rightAddTranslateRel`. -/]
theorem rightTranslateRel_def {G : Type*} [Group G] (E : SetRel G G) :
    rightTranslateRel E = {p : G × G | ∃ g : G, ∃ q ∈ E, p = (q.1 * g, q.2 * g)} :=
  by rfl

/-- Membership characterization of `CoarseSpace.rightTranslateRel`. -/
@[to_additive (attr := simp, grind =) mem_rightAddTranslateRel_iff /-- Membership characterization
of `CoarseSpace.rightAddTranslateRel`. -/]
theorem mem_rightTranslateRel_iff {G : Type*} [Group G] {E : SetRel G G} {p : G × G} :
    p ∈ rightTranslateRel E ↔ ∃ g : G, ∃ q ∈ E, p = (q.1 * g, q.2 * g) :=
  Iff.rfl

/-- `rightTranslateRel E` is the indexed union of all right-multiplication images of `E`. -/
@[to_additive rightAddTranslateRel_eq_iUnion /-- `rightAddTranslateRel E` is the indexed union of
all right-addition images of `E`. -/]
theorem rightTranslateRel_eq_iUnion {G : Type*} [Group G] (E : SetRel G G) :
    rightTranslateRel E = ⋃ g : G, Prod.map (· * g) (· * g) '' E := by
  ext p
  simp only [mem_rightTranslateRel_iff, mem_iUnion, mem_image]
  exact ⟨fun ⟨g, q, hq, hEq⟩ ↦ ⟨g, q, hq, hEq.symm⟩,
    fun ⟨g, q, hq, hEq⟩ ↦ ⟨g, q, hq, hEq.symm⟩⟩

/-- A `CoarseSpace` on a group `G` is a **left coarse group** if the union of all left translates
of every controlled entourage is again controlled. -/
class IsLeftGroupCoarse (G : Type*) [Group G] [CoarseSpace G] : Prop where
  /-- Left translations of any controlled entourage have a controlled union. -/
  left_mul_controlled : ∀ ⦃E : SetRel G G⦄, IsControlled E → IsControlled (leftTranslateRel E)

/-- A `CoarseSpace` on an additive group `G` is a **left additive coarse group** if the union of
all left translates of every controlled entourage is again controlled. -/
class IsLeftAddGroupCoarse (G : Type*) [AddGroup G] [CoarseSpace G] : Prop where
  /-- Left translations of any controlled entourage have a controlled union. -/
  left_add_controlled : ∀ ⦃E : SetRel G G⦄, IsControlled E → IsControlled (leftAddTranslateRel E)

attribute [to_additive] IsLeftGroupCoarse

/-- A `CoarseSpace` on a group `G` is a **right coarse group** if the union of all right translates
of every controlled entourage is again controlled. -/
class IsRightGroupCoarse (G : Type*) [Group G] [CoarseSpace G] : Prop where
  /-- Right translations of any controlled entourage have a controlled union. -/
  right_mul_controlled : ∀ ⦃E : SetRel G G⦄, IsControlled E → IsControlled (rightTranslateRel E)

/-- A `CoarseSpace` on an additive group `G` is a **right additive coarse group** if the union of
all right translates of every controlled entourage is again controlled. -/
class IsRightAddGroupCoarse (G : Type*) [AddGroup G] [CoarseSpace G] : Prop where
  /-- Right translations of any controlled entourage have a controlled union. -/
  right_add_controlled : ∀ ⦃E : SetRel G G⦄, IsControlled E → IsControlled (rightAddTranslateRel E)

attribute [to_additive] IsRightGroupCoarse

/-- A coarse structure on a group `G` makes `G` a left coarse group if and only if the family of
left translations `fun x ↦ g * x` is uniformly bornologous. -/
@[to_additive /-- A coarse structure on an additive group `G` makes `G` a left additive coarse
group if and only if the family of left translations `fun x ↦ g + x` is uniformly bornologous. -/]
theorem isLeftGroupCoarse_iff_uniformlyBornologous {G : Type*} [Group G] [CoarseSpace G] :
    IsLeftGroupCoarse G ↔
      ∀ ⦃E : SetRel G G⦄, IsControlled E →
        ∃ F : SetRel G G, IsControlled F ∧ ∀ g : G, Prod.map (g * ·) (g * ·) '' E ⊆ F := by
  constructor
  · intro h E hE
    refine ⟨leftTranslateRel E, h.left_mul_controlled hE, fun g p hp ↦ ?_⟩
    rw [leftTranslateRel_eq_iUnion]
    exact mem_iUnion.mpr ⟨g, hp⟩
  · intro h
    refine ⟨fun E hE ↦ ?_⟩
    obtain ⟨F, hF, hsub⟩ := h hE
    refine hF.mono ?_
    rw [leftTranslateRel_eq_iUnion]
    exact iUnion_subset hsub

/-- A coarse structure on a group `G` makes `G` a right coarse group if and only if the family of
right translations `fun x ↦ x * g` is uniformly bornologous. -/
@[to_additive /-- A coarse structure on an additive group `G` makes `G` a right additive coarse
group if and only if the family of right translations `fun x ↦ x + g` is uniformly bornologous. -/]
theorem isRightGroupCoarse_iff_uniformlyBornologous {G : Type*} [Group G] [CoarseSpace G] :
    IsRightGroupCoarse G ↔
      ∀ ⦃E : SetRel G G⦄, IsControlled E →
        ∃ F : SetRel G G, IsControlled F ∧ ∀ g : G, Prod.map (· * g) (· * g) '' E ⊆ F := by
  constructor
  · intro h E hE
    refine ⟨rightTranslateRel E, h.right_mul_controlled hE, fun g p hp ↦ ?_⟩
    rw [rightTranslateRel_eq_iUnion]
    exact mem_iUnion.mpr ⟨g, hp⟩
  · intro h
    refine ⟨fun E hE ↦ ?_⟩
    obtain ⟨F, hF, hsub⟩ := h hE
    refine hF.mono ?_
    rw [rightTranslateRel_eq_iUnion]
    exact iUnion_subset hsub

end CoarseGroupClass

/-! ### 2. Group Ideals -/

section GroupIdeals

/-- A **group ideal** on a group `G` (in the sense of Protasov–Protasova and Dikranjan–Zava) is a
family of subsets of `G` containing `{1}` and closed under subsets, finite unions, pointwise
products, and pointwise inverses. -/
structure GroupIdeal (G : Type*) [Group G] where
  /-- The underlying family of subsets of `G`. -/
  sets : Set (Set G)
  /-- The identity singleton `{1}` belongs to the group ideal. -/
  singleton_one_mem : ({1} : Set G) ∈ sets
  /-- Group ideals are closed downward under inclusion. -/
  subset_mem : ∀ ⦃H K : Set G⦄, H ∈ sets → K ⊆ H → K ∈ sets
  /-- Group ideals are closed under binary unions. -/
  union_mem : ∀ ⦃H K : Set G⦄, H ∈ sets → K ∈ sets → H ∪ K ∈ sets
  /-- Group ideals are closed under pointwise products. -/
  mul_mem : ∀ ⦃H K : Set G⦄, H ∈ sets → K ∈ sets →
    {x : G | ∃ h ∈ H, ∃ k ∈ K, x = h * k} ∈ sets
  /-- Group ideals are closed under pointwise inversion. -/
  inv_mem : ∀ ⦃H : Set G⦄, H ∈ sets → (Inv.inv '' H) ∈ sets

/-- An **additive group ideal** on an additive group `G` is a family of subsets of `G` containing
`{0}` and closed under subsets, finite unions, pointwise sums, and pointwise negations. -/
structure AddGroupIdeal (G : Type*) [AddGroup G] where
  /-- The underlying family of subsets of `G`. -/
  sets : Set (Set G)
  /-- The zero singleton `{0}` belongs to the additive group ideal. -/
  singleton_zero_mem : ({0} : Set G) ∈ sets
  /-- Additive group ideals are closed downward under inclusion. -/
  subset_mem : ∀ ⦃H K : Set G⦄, H ∈ sets → K ⊆ H → K ∈ sets
  /-- Additive group ideals are closed under binary unions. -/
  union_mem : ∀ ⦃H K : Set G⦄, H ∈ sets → K ∈ sets → H ∪ K ∈ sets
  /-- Additive group ideals are closed under pointwise sums. -/
  add_mem : ∀ ⦃H K : Set G⦄, H ∈ sets → K ∈ sets →
    {x : G | ∃ h ∈ H, ∃ k ∈ K, x = h + k} ∈ sets
  /-- Additive group ideals are closed under pointwise negation. -/
  neg_mem : ∀ ⦃H : Set G⦄, H ∈ sets → (Neg.neg '' H) ∈ sets

attribute [to_additive] GroupIdeal

/-- `SetLike` instance viewing a `GroupIdeal G` as its family of subsets of `G`. -/
@[to_additive /-- `SetLike` instance viewing an `AddGroupIdeal G` as its
family of subsets of `G`. -/]
instance GroupIdeal.instSetLike {G : Type*} [Group G] : SetLike (GroupIdeal G) (Set G) where
  coe I := I.sets
  coe_injective I J h := by
    cases I
    cases J
    simpa using h

/-- Extensionality for `CoarseSpace.GroupIdeal`. -/
@[to_additive (attr := ext) /-- Extensionality for
`CoarseSpace.AddGroupIdeal`. -/]
theorem GroupIdeal.ext {G : Type*} [Group G] {I J : GroupIdeal G}
    (h : ∀ H : Set G, H ∈ I ↔ H ∈ J) : I = J :=
  SetLike.ext h

/-- Membership in `I.sets` is equivalent to membership in `I`. -/
@[to_additive (attr := simp) /-- Membership in `I.sets` is equivalent
to membership in `I`. -/]
theorem GroupIdeal.mem_sets_iff {G : Type*} [Group G] {I : GroupIdeal G} {H : Set G} :
    H ∈ I.sets ↔ H ∈ I :=
  Iff.rfl

/-- The empty set belongs to every group ideal. -/
@[to_additive (attr := simp) /-- The empty set belongs to every additive
group ideal. -/]
theorem GroupIdeal.empty_mem {G : Type*} [Group G] (I : GroupIdeal G) : (∅ : Set G) ∈ I :=
  I.subset_mem I.singleton_one_mem (empty_subset _)

/-- The union `⋃₀ I.sets` of all members of a group ideal `I` forms a subgroup of `G`. -/
@[to_additive /-- The union `⋃₀ I.sets` of all members of an additive
group ideal `I` forms an additive subgroup of `G`. -/]
def GroupIdeal.toSubgroup {G : Type*} [Group G] (I : GroupIdeal G) : Subgroup G where
  carrier := ⋃₀ I.sets
  one_mem' := ⟨{1}, I.singleton_one_mem, mem_singleton 1⟩
  mul_mem' := by
    rintro x y ⟨H, hH, hx⟩ ⟨K, hK, hy⟩
    exact ⟨{z : G | ∃ h ∈ H, ∃ k ∈ K, z = h * k}, I.mul_mem hH hK, x, hx, y, hy, rfl⟩
  inv_mem' := by
    rintro x ⟨H, hH, hx⟩
    exact ⟨Inv.inv '' H, I.inv_mem hH, x, hx, rfl⟩

/-- The underlying set of `I.toSubgroup` is `⋃₀ I.sets`. -/
@[to_additive (attr := simp) /-- The underlying set of
`I.toAddSubgroup` is `⋃₀ I.sets`. -/]
theorem GroupIdeal.coe_toSubgroup {G : Type*} [Group G] (I : GroupIdeal G) :
    (I.toSubgroup : Set G) = ⋃₀ I.sets :=
  by rfl

/-- Membership characterization for `GroupIdeal.toSubgroup`. -/
@[to_additive (attr := simp, grind =) /-- Membership
characterization for `AddGroupIdeal.toAddSubgroup`. -/]
theorem GroupIdeal.mem_toSubgroup_iff {G : Type*} [Group G] {I : GroupIdeal G} {x : G} :
    x ∈ I.toSubgroup ↔ ∃ H ∈ I, x ∈ H :=
  Iff.rfl

end GroupIdeals

/-! ### 3. Group Entourages and Coarse Structures from Group Ideals -/

section GroupEntourages

/-- The left-invariant entourage `{(g, g * h) | g ∈ G, h ∈ H}` associated with a subset `H ⊆ G`. -/
@[to_additive /-- The left-invariant entourage `{(g, g + h) | g ∈ G, h ∈ H}`
associated with a subset `H ⊆ G`. -/]
def leftGroupEntourage {G : Type*} [Group G] (H : Set G) : SetRel G G :=
  {p : G × G | ∃ h ∈ H, p.2 = p.1 * h}

/-- Definitional unfolding of `CoarseSpace.leftGroupEntourage`. -/
@[to_additive /-- Definitional unfolding of
`CoarseSpace.leftAddGroupEntourage`. -/]
theorem leftGroupEntourage_def {G : Type*} [Group G] (H : Set G) :
    leftGroupEntourage H = {p : G × G | ∃ h ∈ H, p.2 = p.1 * h} :=
  by rfl

/-- Membership characterization of `CoarseSpace.leftGroupEntourage`. -/
@[to_additive (attr := simp, grind =) /-- Membership characterization
of `CoarseSpace.leftAddGroupEntourage`. -/]
theorem mem_leftGroupEntourage_iff {G : Type*} [Group G] {H : Set G} {p : G × G} :
    p ∈ leftGroupEntourage H ↔ ∃ h ∈ H, p.2 = p.1 * h :=
  Iff.rfl

/-- Equivalent membership characterization of `leftGroupEntourage H` via `p.1⁻¹ * p.2 ∈ H`. -/
@[to_additive /-- Equivalent membership characterization of
`leftAddGroupEntourage H` via `-p.1 + p.2 ∈ H`. -/]
theorem mem_leftGroupEntourage_iff_inv_mul {G : Type*} [Group G] {H : Set G} {p : G × G} :
    p ∈ leftGroupEntourage H ↔ p.1⁻¹ * p.2 ∈ H := by
  constructor
  · rintro ⟨h, hh, hEq⟩
    simpa [hEq] using hh
  · intro hp
    exact ⟨p.1⁻¹ * p.2, hp, by simp⟩

/-- The image of a singleton `{g}` under `leftGroupEntourage H` is the left translate `g • H`. -/
@[to_additive (attr := simp) /-- The image of a singleton
`{g}` under `leftAddGroupEntourage H` is the left translate `(g + ·) '' H`. -/]
theorem leftGroupEntourage_image_singleton {G : Type*} [Group G] (H : Set G) (g : G) :
    (leftGroupEntourage H).image {g} = (g * ·) '' H := by
  ext y
  simp only [SetRel.mem_image, mem_singleton_iff, exists_eq_left, mem_leftGroupEntourage_iff,
    mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, hh, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, hh, rfl⟩

/-- The image of `{1}` under `leftGroupEntourage H` is `H`. -/
@[to_additive /-- The image of `{0}` under `leftAddGroupEntourage H` is `H`. -/]
theorem leftGroupEntourage_image_one {G : Type*} [Group G] (H : Set G) :
    (leftGroupEntourage H).image {1} = H := by
  rw [leftGroupEntourage_image_singleton]
  simp

/-- Monotonicity of `CoarseSpace.leftGroupEntourage`. -/
@[to_additive /-- Monotonicity of
`CoarseSpace.leftAddGroupEntourage`. -/]
theorem leftGroupEntourage_mono {G : Type*} [Group G] {H K : Set G} (hHK : H ⊆ K) :
    leftGroupEntourage H ⊆ leftGroupEntourage K := fun _ ⟨h, hh, hEq⟩ ↦ ⟨h, hHK hh, hEq⟩

/-- The left group entourage of `{1}` is the identity relation. -/
@[to_additive (attr := simp) /-- The left additive group
entourage of `{0}` is the identity relation. -/]
theorem leftGroupEntourage_singleton_one {G : Type*} [Group G] :
    leftGroupEntourage ({1} : Set G) = SetRel.id := by
  ext ⟨x, y⟩
  simp [SetRel.mem_id, eq_comm]

/-- `leftGroupEntourage` preserves binary unions. -/
@[to_additive /-- `leftAddGroupEntourage` preserves binary unions. -/]
theorem leftGroupEntourage_union {G : Type*} [Group G] (H K : Set G) :
    leftGroupEntourage (H ∪ K) = leftGroupEntourage H ∪ leftGroupEntourage K := by
  ext p
  simp only [mem_union, mem_leftGroupEntourage_iff_inv_mul]

/-- The relational inverse of `leftGroupEntourage H` is `leftGroupEntourage (Inv.inv '' H)`. -/
@[to_additive leftAddGroupEntourage_inv /-- The relational inverse of `leftAddGroupEntourage H` is
`leftAddGroupEntourage (Neg.neg '' H)`. -/]
theorem leftGroupEntourage_inv {G : Type*} [Group G] (H : Set G) :
    (leftGroupEntourage H).inv = leftGroupEntourage (Inv.inv '' H) := by
  ext ⟨x, y⟩
  simp only [SetRel.mem_inv, mem_leftGroupEntourage_iff_inv_mul, mem_image]
  constructor
  · intro h
    refine ⟨y⁻¹ * x, h, ?_⟩
    simp
  · rintro ⟨h, hh, hEq⟩
    have hEq' : y⁻¹ * x = h := by
      have := congrArg Inv.inv hEq
      simpa using this.symm
    rwa [hEq']

/-- Relational composition of left group entourages corresponds to pointwise product of subsets. -/
@[to_additive /-- Relational composition of left additive group
entourages corresponds to pointwise sum of subsets. -/]
theorem leftGroupEntourage_comp {G : Type*} [Group G] (H K : Set G) :
    leftGroupEntourage H ○ leftGroupEntourage K =
      leftGroupEntourage {x : G | ∃ h ∈ H, ∃ k ∈ K, x = h * k} := by
  ext ⟨x, z⟩
  simp only [SetRel.mem_comp, mem_leftGroupEntourage_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨h, hh, rfl⟩, ⟨k, hk, rfl⟩⟩
    exact ⟨h * k, ⟨h, hh, k, hk, rfl⟩, mul_assoc x h k⟩
  · rintro ⟨_, ⟨h, hh, k, hk, rfl⟩, rfl⟩
    exact ⟨x * h, ⟨h, hh, rfl⟩, ⟨k, hk, (mul_assoc x h k).symm⟩⟩

/-- Every left group entourage is invariant under `leftTranslateRel`. -/
@[to_additive (attr := simp) leftAddTranslateRel_leftAddGroupEntourage /-- Every left additive
group entourage is invariant under `leftAddTranslateRel`. -/]
theorem leftTranslateRel_leftGroupEntourage {G : Type*} [Group G] (H : Set G) :
    leftTranslateRel (leftGroupEntourage H) = leftGroupEntourage H := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨g, ⟨a, b⟩, hab, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    rw [mem_leftGroupEntourage_iff_inv_mul] at hab ⊢
    simpa [mul_assoc] using hab
  · intro h
    exact ⟨1, (x, y), h, by simp⟩

/-- The right-invariant entourage `{(g, h * g) | g ∈ G, h ∈ H}` associated with a subset `H ⊆ G`.
-/
@[to_additive /-- The right-invariant entourage `{(g, h + g) | g ∈ G, h ∈ H}`
associated with a subset `H ⊆ G`. -/]
def rightGroupEntourage {G : Type*} [Group G] (H : Set G) : SetRel G G :=
  {p : G × G | ∃ h ∈ H, p.2 = h * p.1}

/-- Definitional unfolding of `CoarseSpace.rightGroupEntourage`. -/
@[to_additive /-- Definitional unfolding of
`CoarseSpace.rightAddGroupEntourage`. -/]
theorem rightGroupEntourage_def {G : Type*} [Group G] (H : Set G) :
    rightGroupEntourage H = {p : G × G | ∃ h ∈ H, p.2 = h * p.1} :=
  by rfl

/-- Membership characterization of `CoarseSpace.rightGroupEntourage`. -/
@[to_additive (attr := simp, grind =) /-- Membership
characterization of `CoarseSpace.rightAddGroupEntourage`. -/]
theorem mem_rightGroupEntourage_iff {G : Type*} [Group G] {H : Set G} {p : G × G} :
    p ∈ rightGroupEntourage H ↔ ∃ h ∈ H, p.2 = h * p.1 :=
  Iff.rfl

/-- Equivalent membership characterization of `rightGroupEntourage H` via `p.2 * p.1⁻¹ ∈ H`. -/
@[to_additive /-- Equivalent membership characterization of
`rightAddGroupEntourage H` via `p.2 + -p.1 ∈ H`. -/]
theorem mem_rightGroupEntourage_iff_mul_inv {G : Type*} [Group G] {H : Set G} {p : G × G} :
    p ∈ rightGroupEntourage H ↔ p.2 * p.1⁻¹ ∈ H := by
  constructor
  · rintro ⟨h, hh, hEq⟩
    simpa [hEq] using hh
  · intro hp
    exact ⟨p.2 * p.1⁻¹, hp, by simp⟩

/-- The image of a singleton `{g}` under `rightGroupEntourage H` is the right translate
`(· * g) '' H`. -/
@[to_additive (attr := simp) /-- The image of a singleton
`{g}` under `rightAddGroupEntourage H` is the right translate `(· + g) '' H`. -/]
theorem rightGroupEntourage_image_singleton {G : Type*} [Group G] (H : Set G) (g : G) :
    (rightGroupEntourage H).image {g} = (· * g) '' H := by
  ext y
  simp only [SetRel.mem_image, mem_singleton_iff, exists_eq_left, mem_rightGroupEntourage_iff,
    mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, hh, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, hh, rfl⟩

/-- The image of `{1}` under `rightGroupEntourage H` is `H`. -/
@[to_additive /-- The image of `{0}` under `rightAddGroupEntourage H` is `H`. -/]
theorem rightGroupEntourage_image_one {G : Type*} [Group G] (H : Set G) :
    (rightGroupEntourage H).image {1} = H := by
  rw [rightGroupEntourage_image_singleton]
  simp

/-- The right group entourage of `{1}` is the identity relation. -/
@[to_additive (attr := simp) /-- The right additive group
entourage of `{0}` is the identity relation. -/]
theorem rightGroupEntourage_singleton_one {G : Type*} [Group G] :
    rightGroupEntourage ({1} : Set G) = SetRel.id := by
  ext ⟨x, y⟩
  simp [SetRel.mem_id, eq_comm]

/-- `rightGroupEntourage` preserves binary unions. -/
@[to_additive /-- `rightAddGroupEntourage` preserves binary unions. -/]
theorem rightGroupEntourage_union {G : Type*} [Group G] (H K : Set G) :
    rightGroupEntourage (H ∪ K) = rightGroupEntourage H ∪ rightGroupEntourage K := by
  ext p
  simp only [mem_union, mem_rightGroupEntourage_iff_mul_inv]

/-- The relational inverse of `rightGroupEntourage H` is `rightGroupEntourage (Inv.inv '' H)`. -/
@[to_additive rightAddGroupEntourage_inv /-- The relational inverse of `rightAddGroupEntourage H`
is `rightAddGroupEntourage (Neg.neg '' H)`. -/]
theorem rightGroupEntourage_inv {G : Type*} [Group G] (H : Set G) :
    (rightGroupEntourage H).inv = rightGroupEntourage (Inv.inv '' H) := by
  ext ⟨x, y⟩
  simp only [SetRel.mem_inv, mem_rightGroupEntourage_iff_mul_inv, mem_image]
  constructor
  · intro h
    refine ⟨x * y⁻¹, h, ?_⟩
    simp
  · rintro ⟨h, hh, hEq⟩
    have hEq' : x * y⁻¹ = h := by
      have := congrArg Inv.inv hEq
      simpa using this.symm
    rwa [hEq']

/-- Relational composition of right group entourages corresponds to reversed pointwise product. -/
@[to_additive /-- Relational composition of right additive group
entourages corresponds to reversed pointwise sum. -/]
theorem rightGroupEntourage_comp {G : Type*} [Group G] (H K : Set G) :
    rightGroupEntourage H ○ rightGroupEntourage K =
      rightGroupEntourage {x : G | ∃ k ∈ K, ∃ h ∈ H, x = k * h} := by
  ext ⟨x, z⟩
  simp only [SetRel.mem_comp, mem_rightGroupEntourage_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨h, hh, rfl⟩, ⟨k, hk, rfl⟩⟩
    exact ⟨k * h, ⟨k, hk, h, hh, rfl⟩, (mul_assoc k h x).symm⟩
  · rintro ⟨_, ⟨k, hk, h, hh, rfl⟩, rfl⟩
    exact ⟨h * x, ⟨h, hh, rfl⟩, ⟨k, hk, mul_assoc k h x⟩⟩

/-- Every right group entourage is invariant under `rightTranslateRel`. -/
@[to_additive (attr := simp) rightAddTranslateRel_rightAddGroupEntourage /-- Every right additive
group entourage is invariant under `rightAddTranslateRel`. -/]
theorem rightTranslateRel_rightGroupEntourage {G : Type*} [Group G] (H : Set G) :
    rightTranslateRel (rightGroupEntourage H) = rightGroupEntourage H := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨g, ⟨a, b⟩, hab, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    rw [mem_rightGroupEntourage_iff_mul_inv] at hab ⊢
    simpa [mul_assoc] using hab
  · intro h
    exact ⟨1, (x, y), h, by simp⟩

/-- The left coarse structure on `G` generated by a group ideal `I`, with base
`leftGroupEntourage '' I.sets`. -/
@[to_additive (attr := instance_reducible) /-- The left coarse structure on an
additive group `G` generated by an additive group ideal `I`, with base
`leftAddGroupEntourage '' I.sets`. -/]
def ofGroupIdealLeft {G : Type*} [Group G] (I : GroupIdeal G) : CoarseSpace G :=
  ofBase (leftGroupEntourage '' I.sets)
    ⟨leftGroupEntourage {1}, {1}, I.singleton_one_mem, rfl⟩
    ⟨leftGroupEntourage {1}, ⟨{1}, I.singleton_one_mem, rfl⟩,
      by rw [leftGroupEntourage_singleton_one]⟩
    (by
      rintro _ ⟨H, hH, rfl⟩ _ ⟨K, hK, rfl⟩
      exact ⟨leftGroupEntourage (H ∪ K), ⟨H ∪ K, I.union_mem hH hK, rfl⟩,
        by rw [leftGroupEntourage_union]⟩)
    (by
      rintro _ ⟨H, hH, rfl⟩
      exact ⟨leftGroupEntourage (Inv.inv '' H), ⟨Inv.inv '' H, I.inv_mem hH, rfl⟩,
        by rw [leftGroupEntourage_inv]⟩)
    (by
      rintro _ ⟨H, hH, rfl⟩ _ ⟨K, hK, rfl⟩
      exact ⟨leftGroupEntourage {x : G | ∃ h ∈ H, ∃ k ∈ K, x = h * k},
        ⟨_, I.mul_mem hH hK, rfl⟩, by rw [leftGroupEntourage_comp]⟩)

/-- Controlled entourages in `ofGroupIdealLeft I` are subsets of `leftGroupEntourage H` for
`H ∈ I`. -/
@[to_additive (attr := simp) /-- Controlled entourages in
`ofAddGroupIdealLeft I` are subsets of `leftAddGroupEntourage H` for `H ∈ I`. -/]
theorem isControlled_ofGroupIdealLeft_iff {G : Type*} [Group G] {I : GroupIdeal G}
    {E : SetRel G G} :
    @IsControlled G (ofGroupIdealLeft I) E ↔ ∃ H ∈ I, E ⊆ leftGroupEntourage H := by
  change (∃ E' ∈ leftGroupEntourage '' I.sets, E ⊆ E') ↔ _
  constructor
  · rintro ⟨_, ⟨H, hH, rfl⟩, hsub⟩
    exact ⟨H, hH, hsub⟩
  · rintro ⟨H, hH, hsub⟩
    exact ⟨leftGroupEntourage H, ⟨H, hH, rfl⟩, hsub⟩

/-- The family `leftGroupEntourage '' I.sets` is a coarse base for `ofGroupIdealLeft I`. -/
@[to_additive /-- The family `leftAddGroupEntourage '' I.sets` is a
coarse base for `ofAddGroupIdealLeft I`. -/]
theorem isBase_ofGroupIdealLeft {G : Type*} [Group G] (I : GroupIdeal G) :
    @IsBase G (ofGroupIdealLeft I) (leftGroupEntourage '' I.sets) :=
  isBase_ofBase _ _ _ _ _

/-- `ofGroupIdealLeft I` makes `G` a left coarse group. -/
@[to_additive /-- `ofAddGroupIdealLeft I` makes `G` a
left additive coarse group. -/]
theorem isLeftGroupCoarse_ofGroupIdealLeft {G : Type*} [Group G] (I : GroupIdeal G) :
    @IsLeftGroupCoarse G _ (ofGroupIdealLeft I) := by
  let : CoarseSpace G := ofGroupIdealLeft I
  refine ⟨fun E hE ↦ ?_⟩
  obtain ⟨H, hH, hsub⟩ := isControlled_ofGroupIdealLeft_iff.mp hE
  refine isControlled_ofGroupIdealLeft_iff.mpr ⟨H, hH, ?_⟩
  rw [← leftTranslateRel_leftGroupEntourage H]
  rintro p ⟨g, q, hq, rfl⟩
  exact ⟨g, q, hsub hq, rfl⟩

/-- The right coarse structure on `G` generated by a group ideal `I`, with base
`rightGroupEntourage '' I.sets`. -/
@[to_additive (attr := instance_reducible) /-- The right coarse structure on
an additive group `G` generated by an additive group ideal `I`, with base
`rightAddGroupEntourage '' I.sets`. -/]
def ofGroupIdealRight {G : Type*} [Group G] (I : GroupIdeal G) : CoarseSpace G :=
  ofBase (rightGroupEntourage '' I.sets)
    ⟨rightGroupEntourage {1}, {1}, I.singleton_one_mem, rfl⟩
    ⟨rightGroupEntourage {1}, ⟨{1}, I.singleton_one_mem, rfl⟩,
      by rw [rightGroupEntourage_singleton_one]⟩
    (by
      rintro _ ⟨H, hH, rfl⟩ _ ⟨K, hK, rfl⟩
      exact ⟨rightGroupEntourage (H ∪ K), ⟨H ∪ K, I.union_mem hH hK, rfl⟩,
        by rw [rightGroupEntourage_union]⟩)
    (by
      rintro _ ⟨H, hH, rfl⟩
      exact ⟨rightGroupEntourage (Inv.inv '' H), ⟨Inv.inv '' H, I.inv_mem hH, rfl⟩,
        by rw [rightGroupEntourage_inv]⟩)
    (by
      rintro _ ⟨H, hH, rfl⟩ _ ⟨K, hK, rfl⟩
      exact ⟨rightGroupEntourage {x : G | ∃ k ∈ K, ∃ h ∈ H, x = k * h},
        ⟨_, I.mul_mem hK hH, rfl⟩, by rw [rightGroupEntourage_comp]⟩)

/-- Controlled entourages in `ofGroupIdealRight I` are subsets of `rightGroupEntourage H` for
`H ∈ I`. -/
@[to_additive (attr := simp) /-- Controlled entourages in
`ofAddGroupIdealRight I` are subsets of `rightAddGroupEntourage H` for `H ∈ I`. -/]
theorem isControlled_ofGroupIdealRight_iff {G : Type*} [Group G] {I : GroupIdeal G}
    {E : SetRel G G} :
    @IsControlled G (ofGroupIdealRight I) E ↔ ∃ H ∈ I, E ⊆ rightGroupEntourage H := by
  change (∃ E' ∈ rightGroupEntourage '' I.sets, E ⊆ E') ↔ _
  constructor
  · rintro ⟨_, ⟨H, hH, rfl⟩, hsub⟩
    exact ⟨H, hH, hsub⟩
  · rintro ⟨H, hH, hsub⟩
    exact ⟨rightGroupEntourage H, ⟨H, hH, rfl⟩, hsub⟩

/-- The family `rightGroupEntourage '' I.sets` is a coarse base for `ofGroupIdealRight I`. -/
@[to_additive /-- The family `rightAddGroupEntourage '' I.sets` is a
coarse base for `ofAddGroupIdealRight I`. -/]
theorem isBase_ofGroupIdealRight {G : Type*} [Group G] (I : GroupIdeal G) :
    @IsBase G (ofGroupIdealRight I) (rightGroupEntourage '' I.sets) :=
  isBase_ofBase _ _ _ _ _

/-- `ofGroupIdealRight I` makes `G` a right coarse group. -/
@[to_additive /-- `ofAddGroupIdealRight I` makes `G` a
right additive coarse group. -/]
theorem isRightGroupCoarse_ofGroupIdealRight {G : Type*} [Group G] (I : GroupIdeal G) :
    @IsRightGroupCoarse G _ (ofGroupIdealRight I) := by
  let : CoarseSpace G := ofGroupIdealRight I
  refine ⟨fun E hE ↦ ?_⟩
  obtain ⟨H, hH, hsub⟩ := isControlled_ofGroupIdealRight_iff.mp hE
  refine isControlled_ofGroupIdealRight_iff.mpr ⟨H, hH, ?_⟩
  rw [← rightTranslateRel_rightGroupEntourage H]
  rintro p ⟨g, q, hq, rfl⟩
  exact ⟨g, q, hsub hq, rfl⟩

/-! ### 4. Inversion Asymorphism -/

/-- Inversion `Equiv.inv G` is an asymorphism between the left and right coarse structures
associated with any group ideal `I`. -/
@[to_additive /-- Negation `Equiv.neg G` is an
asymorphism between the left and right coarse structures associated with any additive group ideal
`I`. -/]
theorem isAsymorphism_inv_ofGroupIdealLeft_right {G : Type*} [Group G] (I : GroupIdeal G) :
    @IsAsymorphism G G (ofGroupIdealLeft I) (ofGroupIdealRight I) (Equiv.inv G) := by
  rw [@isAsymorphism_iff G G (ofGroupIdealLeft I) (ofGroupIdealRight I)]
  constructor
  · intro E hE
    obtain ⟨H, hH, hsub⟩ := isControlled_ofGroupIdealLeft_iff.mp hE
    refine isControlled_ofGroupIdealRight_iff.mpr ⟨Inv.inv '' H, I.inv_mem hH, ?_⟩
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    obtain ⟨h, hh, hEq⟩ := hsub hxy
    dsimp only at hEq
    subst hEq
    exact ⟨h⁻¹, ⟨h, hh, rfl⟩, by simp [Equiv.inv_apply]⟩
  · intro E hE
    obtain ⟨H, hH, hsub⟩ := isControlled_ofGroupIdealRight_iff.mp hE
    refine isControlled_ofGroupIdealLeft_iff.mpr ⟨Inv.inv '' H, I.inv_mem hH, ?_⟩
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    obtain ⟨h, hh, hEq⟩ := hsub hxy
    dsimp only at hEq
    subst hEq
    exact ⟨h⁻¹, ⟨h, hh, rfl⟩, by simp [Equiv.inv_symm, Equiv.inv_apply]⟩

end GroupEntourages

/-! ### 5. Nicas–Rosenthal Characterization -/

section NicasRosenthal

@[to_additive]
private theorem isControlled_leftGroupEntourage_of_eq_image_one {G : Type*} [Group G]
    [CoarseSpace G] [IsLeftGroupCoarse G] {E : SetRel G G} (hE : IsControlled E) :
    IsControlled (leftGroupEntourage (E.image {1})) := by
  refine (IsLeftGroupCoarse.left_mul_controlled hE).mono ?_
  rintro ⟨x, y⟩ ⟨h, hh, hEq⟩
  dsimp only at hEq
  subst hEq
  rw [SetRel.mem_image] at hh
  obtain ⟨u, hu, h1h⟩ := hh
  rw [mem_singleton_iff] at hu
  subst hu
  exact ⟨x, (1, h), h1h, by simp⟩

@[to_additive]
private theorem exists_isControlled_image_one_iff {G : Type*} [Group G] [CoarseSpace G]
    [IsLeftGroupCoarse G] {H : Set G} :
    (∃ E : SetRel G G, IsControlled E ∧ H = E.image {1}) ↔
      IsControlled (leftGroupEntourage H) := by
  constructor
  · rintro ⟨E, hE, rfl⟩
    exact isControlled_leftGroupEntourage_of_eq_image_one hE
  · intro hH
    exact ⟨leftGroupEntourage H, hH, (leftGroupEntourage_image_one H).symm⟩

/-- The group ideal associated with a left coarse group `G`, consisting of all `1`-slices
`E.image {1}` of controlled entourages `E` (equivalently, subsets `H ⊆ G` whose left group
entourage is controlled). -/
@[to_additive /-- The additive group ideal associated with a left additive
coarse group `G`, consisting of all `0`-slices `E.image {0}` of controlled entourages `E`. -/]
def groupIdealOfCoarse (G : Type*) [Group G] [CoarseSpace G] [IsLeftGroupCoarse G] :
    GroupIdeal G where
  sets := {H : Set G | ∃ E : SetRel G G, IsControlled E ∧ H = E.image {1}}
  singleton_one_mem := by
    rw [mem_ofPred_eq, exists_isControlled_image_one_iff, leftGroupEntourage_singleton_one]
    exact isControlled_id
  subset_mem := by
    intro H K hH hKH
    rw [mem_ofPred_eq, exists_isControlled_image_one_iff] at hH ⊢
    exact hH.mono (leftGroupEntourage_mono hKH)
  union_mem := by
    intro H K hH hK
    rw [mem_ofPred_eq, exists_isControlled_image_one_iff] at hH hK ⊢
    rw [leftGroupEntourage_union]
    exact hH.union hK
  mul_mem := by
    intro H K hH hK
    rw [mem_ofPred_eq, exists_isControlled_image_one_iff] at hH hK ⊢
    rw [← leftGroupEntourage_comp]
    exact hH.comp hK
  inv_mem := by
    intro H hH
    rw [mem_ofPred_eq, exists_isControlled_image_one_iff] at hH ⊢
    rw [← leftGroupEntourage_inv]
    exact hH.inv

/-- Membership in `groupIdealOfCoarse G` via `1`-slices of controlled entourages. -/
@[to_additive /-- Membership in `addGroupIdealOfCoarse G` via
`0`-slices of controlled entourages. -/]
theorem mem_groupIdealOfCoarse_iff {G : Type*} [Group G] [CoarseSpace G] [IsLeftGroupCoarse G]
    {H : Set G} :
    H ∈ groupIdealOfCoarse G ↔ ∃ E : SetRel G G, IsControlled E ∧ H = E.image {1} :=
  Iff.rfl

/-- Membership in `groupIdealOfCoarse G` is equivalent to `leftGroupEntourage H` being
controlled. -/
@[to_additive (attr := simp) /-- Membership in
`addGroupIdealOfCoarse G` is equivalent to `leftAddGroupEntourage H` being controlled. -/]
theorem mem_groupIdealOfCoarse_iff_isControlled {G : Type*} [Group G] [CoarseSpace G]
    [IsLeftGroupCoarse G] {H : Set G} :
    H ∈ groupIdealOfCoarse G ↔ IsControlled (leftGroupEntourage H) :=
  exists_isControlled_image_one_iff

/-- Every left coarse group structure is recovered from its associated group ideal. -/
@[to_additive /-- Every left additive coarse group
structure is recovered from its associated additive group ideal. -/]
theorem eq_ofGroupIdealLeft_groupIdealOfCoarse {G : Type*} [Group G] [CoarseSpace G]
    [IsLeftGroupCoarse G] :
    ‹CoarseSpace G› = ofGroupIdealLeft (groupIdealOfCoarse G) := by
  apply le_antisymm
  · rw [le_def]
    intro E hE
    rw [isControlled_ofGroupIdealLeft_iff]
    refine ⟨(leftTranslateRel E).image {1}, ?_, ?_⟩
    · exact mem_groupIdealOfCoarse_iff.mpr
        ⟨leftTranslateRel E, IsLeftGroupCoarse.left_mul_controlled hE, rfl⟩
    · intro p hp
      rw [mem_leftGroupEntourage_iff_inv_mul, SetRel.mem_image]
      refine ⟨1, mem_singleton 1, ?_⟩
      exact ⟨p.1⁻¹, p, hp, by simp⟩
  · rw [le_def]
    intro E hE
    obtain ⟨H, hH, hsub⟩ := isControlled_ofGroupIdealLeft_iff.mp hE
    exact (mem_groupIdealOfCoarse_iff_isControlled.mp hH).mono hsub

/-- Recovering a group ideal from the left coarse structure it induces. -/
@[to_additive (attr := simp) /-- Recovering an additive
group ideal from the left coarse structure it induces. -/]
theorem groupIdealOfCoarse_ofGroupIdealLeft {G : Type*} [Group G] (I : GroupIdeal G) :
    @groupIdealOfCoarse G _ (ofGroupIdealLeft I) (isLeftGroupCoarse_ofGroupIdealLeft I) = I := by
  let : CoarseSpace G := ofGroupIdealLeft I
  let : IsLeftGroupCoarse G := isLeftGroupCoarse_ofGroupIdealLeft I
  ext H
  rw [mem_groupIdealOfCoarse_iff_isControlled, isControlled_ofGroupIdealLeft_iff]
  constructor
  · rintro ⟨K, hK, hsub⟩
    refine I.subset_mem hK ?_
    rw [← leftGroupEntourage_image_one H, ← leftGroupEntourage_image_one K]
    exact fun _ ⟨u, hu, huy⟩ ↦ ⟨u, hu, hsub huy⟩
  · intro hH
    exact ⟨H, hH, Subset.rfl⟩

/-- **Nicas–Rosenthal characterization**: a coarse structure on a group `G` makes `G` a left
coarse group if and only if it is induced by a group ideal on `G`. -/
@[to_additive /-- **Nicas–Rosenthal
characterization**: a coarse structure on an additive group `G` makes `G` a left additive coarse
group if and only if it is induced by an additive group ideal on `G`. -/]
theorem isLeftGroupCoarse_iff_exists_groupIdeal {G : Type*} [Group G] [CoarseSpace G] :
    IsLeftGroupCoarse G ↔ ∃ I : GroupIdeal G, ‹CoarseSpace G› = ofGroupIdealLeft I := by
  constructor
  · intro h
    exact ⟨groupIdealOfCoarse G, eq_ofGroupIdealLeft_groupIdealOfCoarse⟩
  · rintro ⟨I, hI⟩
    rw [hI]
    exact isLeftGroupCoarse_ofGroupIdealLeft I

end NicasRosenthal

/-! ### 6. Standard Group Ideals -/

section StandardGroupIdeals

/-- The smallest group ideal on `G`, consisting of all subsets of `{1}`. -/
@[to_additive /-- The smallest additive group ideal on `G`, consisting of all
subsets of `{0}`. -/]
def GroupIdeal.bot (G : Type*) [Group G] : GroupIdeal G where
  sets := {H : Set G | H ⊆ {1}}
  singleton_one_mem := Subset.rfl
  subset_mem := fun _ _ hH hKH ↦ hKH.trans hH
  union_mem := fun _ _ hH hK ↦ union_subset hH hK
  mul_mem := by
    rintro H K hH hK x ⟨h, hh, k, hk, rfl⟩
    simp [mem_singleton_iff.mp (hH hh), mem_singleton_iff.mp (hK hk)]
  inv_mem := by
    rintro H hH _ ⟨h, hh, rfl⟩
    simp [mem_singleton_iff.mp (hH hh)]

/-- Membership characterization of `GroupIdeal.bot`. -/
@[to_additive (attr := simp) /-- Membership characterization of
`AddGroupIdeal.bot`. -/]
theorem GroupIdeal.mem_bot_iff {G : Type*} [Group G] {H : Set G} :
    H ∈ GroupIdeal.bot G ↔ H ⊆ {1} :=
  Iff.rfl

/-- The left coarse structure induced by `GroupIdeal.bot G` is the discrete coarse structure `⊥`.
-/
@[to_additive (attr := simp) /-- The left coarse structure induced by
`AddGroupIdeal.bot G` is the discrete coarse structure `⊥`. -/]
theorem ofGroupIdealLeft_bot (G : Type*) [Group G] :
    ofGroupIdealLeft (GroupIdeal.bot G) = ⊥ := by
  apply le_antisymm
  · rw [le_def]
    intro E hE
    obtain ⟨H, hH, hsub⟩ := isControlled_ofGroupIdealLeft_iff.mp hE
    rw [isControlled_bot_iff, ← leftGroupEntourage_singleton_one]
    exact hsub.trans (leftGroupEntourage_mono hH)
  · exact bot_le

/-- The largest group ideal on `G`, consisting of all subsets of `G`. -/
@[to_additive /-- The largest additive group ideal on `G`, consisting of all
subsets of `G`. -/]
def GroupIdeal.top (G : Type*) [Group G] : GroupIdeal G where
  sets := univ
  singleton_one_mem := mem_univ _
  subset_mem := fun _ _ _ _ ↦ mem_univ _
  union_mem := fun _ _ _ _ ↦ mem_univ _
  mul_mem := fun _ _ _ _ ↦ mem_univ _
  inv_mem := fun _ _ ↦ mem_univ _

/-- Every subset of `G` belongs to `GroupIdeal.top G`. -/
@[to_additive (attr := simp) /-- Every subset of `G` belongs to
`AddGroupIdeal.top G`. -/]
theorem GroupIdeal.mem_top {G : Type*} [Group G] (H : Set G) : H ∈ GroupIdeal.top G :=
  mem_univ H

/-- The left coarse structure induced by `GroupIdeal.top G` is the indiscrete coarse structure `⊤`.
-/
@[to_additive (attr := simp) /-- The left coarse structure induced by
`AddGroupIdeal.top G` is the indiscrete coarse structure `⊤`. -/]
theorem ofGroupIdealLeft_top (G : Type*) [Group G] :
    ofGroupIdealLeft (GroupIdeal.top G) = ⊤ := by
  apply le_antisymm
  · exact le_top
  · rw [le_def]
    intro E _
    refine isControlled_ofGroupIdealLeft_iff.mpr ⟨univ, GroupIdeal.mem_top univ, ?_⟩
    intro p _
    exact (mem_leftGroupEntourage_iff_inv_mul).mpr (mem_univ _)

/-- The finitary group ideal on `G`, consisting of all finite subsets of `G`. -/
@[to_additive /-- The finitary additive group ideal on `G`, consisting of
all finite subsets of `G`. -/]
def GroupIdeal.finitary (G : Type*) [Group G] : GroupIdeal G where
  sets := {H : Set G | H.Finite}
  singleton_one_mem := finite_singleton 1
  subset_mem := fun _ _ hH hKH ↦ hH.subset hKH
  union_mem := fun _ _ hH hK ↦ hH.union hK
  mul_mem := by
    intro H K hH hK
    have hEq : {x : G | ∃ h ∈ H, ∃ k ∈ K, x = h * k} =
        (fun p : G × G ↦ p.1 * p.2) '' (H ×ˢ K) := by
      ext x
      constructor
      · rintro ⟨h, hh, k, hk, rfl⟩
        exact ⟨(h, k), ⟨hh, hk⟩, rfl⟩
      · rintro ⟨⟨h, k⟩, ⟨hh, hk⟩, rfl⟩
        exact ⟨h, hh, k, hk, rfl⟩
    rw [hEq]
    exact (hH.prod hK).image _
  inv_mem := fun _ hH ↦ hH.image _

/-- Membership characterization of `GroupIdeal.finitary`. -/
@[to_additive (attr := simp) /-- Membership characterization of
`AddGroupIdeal.finitary`. -/]
theorem GroupIdeal.mem_finitary_iff {G : Type*} [Group G] {H : Set G} :
    H ∈ GroupIdeal.finitary G ↔ H.Finite :=
  Iff.rfl

/-- Characterization of controlled entourages for the finitary left group coarse structure. -/
@[to_additive /-- Characterization of controlled
entourages for the finitary left additive group coarse structure. -/]
theorem isControlled_ofGroupIdealLeft_finitary_iff {G : Type*} [Group G] {E : SetRel G G} :
    @IsControlled G (ofGroupIdealLeft (GroupIdeal.finitary G)) E ↔
      ∃ H : Set G, H.Finite ∧ E ⊆ leftGroupEntourage H :=
  isControlled_ofGroupIdealLeft_iff

/-- The group ideal of metrically bounded subsets of a group `G` equipped with a left-invariant
pseudometric. -/
@[to_additive /-- The additive group ideal of metrically bounded
subsets of an additive group `G` equipped with a left-invariant pseudometric. -/]
def GroupIdeal.ofPseudoMetric {G : Type*} [Group G] [PseudoMetricSpace G]
    (hinv : ∀ g x y : G, dist (g * x) (g * y) = dist x y) : GroupIdeal G where
  sets := {H : Set G | ∃ R ≥ 0, ∀ x ∈ H, dist (1 : G) x ≤ R}
  singleton_one_mem := ⟨0, le_rfl, fun x hx ↦ by simp [mem_singleton_iff.mp hx]⟩
  subset_mem := fun _ _ ⟨R, hR, hH⟩ hKH ↦ ⟨R, hR, fun x hx ↦ hH x (hKH hx)⟩
  union_mem := by
    rintro H K ⟨R₁, hR₁, hH⟩ ⟨R₂, hR₂, hK⟩
    refine ⟨max R₁ R₂, le_max_of_le_left hR₁, fun x hx ↦ ?_⟩
    rcases hx with hxH | hxK
    · exact (hH x hxH).trans (le_max_left R₁ R₂)
    · exact (hK x hxK).trans (le_max_right R₁ R₂)
  mul_mem := by
    rintro H K ⟨R₁, hR₁, hH⟩ ⟨R₂, hR₂, hK⟩
    refine ⟨R₁ + R₂, add_nonneg hR₁ hR₂, ?_⟩
    rintro _ ⟨h, hh, k, hk, rfl⟩
    calc
      dist (1 : G) (h * k) ≤ dist (1 : G) h + dist h (h * k) := dist_triangle 1 h (h * k)
      _ = dist (1 : G) h + dist (h * 1) (h * k) := by rw [mul_one]
      _ = dist (1 : G) h + dist (1 : G) k := by rw [hinv]
      _ ≤ R₁ + R₂ := add_le_add (hH h hh) (hK k hk)
  inv_mem := by
    rintro H ⟨R, hR, hH⟩
    refine ⟨R, hR, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    have hdist : dist (1 : G) h⁻¹ = dist (1 : G) h := by
      rw [← hinv h 1 h⁻¹, mul_one, mul_inv_cancel, dist_comm]
    rw [hdist]
    exact hH h hh

/-- Membership characterization of `GroupIdeal.ofPseudoMetric`. -/
@[to_additive (attr := simp) /-- Membership characterization
of `AddGroupIdeal.ofPseudoMetric`. -/]
theorem GroupIdeal.mem_ofPseudoMetric_iff {G : Type*} [Group G] [PseudoMetricSpace G]
    {hinv : ∀ g x y : G, dist (g * x) (g * y) = dist x y} {H : Set G} :
    H ∈ GroupIdeal.ofPseudoMetric hinv ↔ ∃ R ≥ 0, ∀ x ∈ H, dist (1 : G) x ≤ R :=
  Iff.rfl

/-- On a group with a left-invariant pseudometric, the left coarse structure generated by
`GroupIdeal.ofPseudoMetric hinv` coincides with `ofPseudoMetricSpace G`. -/
@[to_additive /-- On an additive group with a left-invariant
pseudometric, the left coarse structure generated by `AddGroupIdeal.ofPseudoMetric hinv` coincides
with `ofPseudoMetricSpace G`. -/]
theorem ofGroupIdealLeft_ofPseudoMetric_eq {G : Type*} [Group G] [PseudoMetricSpace G]
    (hinv : ∀ g x y : G, dist (g * x) (g * y) = dist x y) :
    ofGroupIdealLeft (GroupIdeal.ofPseudoMetric hinv) = ofPseudoMetricSpace G := by
  apply le_antisymm
  · rw [le_def]
    intro E hE
    obtain ⟨H, ⟨R, hR, hH⟩, hsub⟩ := isControlled_ofGroupIdealLeft_iff.mp hE
    refine isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR, fun p hp ↦ ?_⟩
    obtain ⟨h, hh, hEq⟩ := hsub hp
    rw [hEq]
    calc
      dist p.1 (p.1 * h) = dist (p.1 * 1) (p.1 * h) := by rw [mul_one]
      _ = dist (1 : G) h := hinv p.1 1 h
      _ ≤ R := hH h hh
  · rw [le_def]
    intro E hE
    obtain ⟨R, hR, hER⟩ := isControlled_ofPseudoMetricSpace_iff.mp hE
    refine isControlled_ofGroupIdealLeft_iff.mpr
      ⟨{h : G | dist (1 : G) h ≤ R}, ⟨R, hR, fun _ hx ↦ hx⟩, fun p hp ↦ ?_⟩
    rw [mem_leftGroupEntourage_iff_inv_mul, mem_ofPred_eq]
    calc
      dist (1 : G) (p.1⁻¹ * p.2) = dist (p.1 * 1) (p.1 * (p.1⁻¹ * p.2)) := (hinv p.1 _ _).symm
      _ = dist p.1 p.2 := by simp
      _ ≤ R := hER p hp

/-- A group equipped with a left-invariant pseudometric is a left coarse group under
`ofPseudoMetricSpace G`. -/
@[to_additive /-- An additive group equipped with a
left-invariant pseudometric is a left additive coarse group under `ofPseudoMetricSpace G`. -/]
theorem isLeftGroupCoarse_ofPseudoMetricSpace {G : Type*} [Group G] [PseudoMetricSpace G]
    (hinv : ∀ g x y : G, dist (g * x) (g * y) = dist x y) :
    @IsLeftGroupCoarse G _ (ofPseudoMetricSpace G) := by
  rw [← ofGroupIdealLeft_ofPseudoMetric_eq hinv]
  exact isLeftGroupCoarse_ofGroupIdealLeft _

end StandardGroupIdeals

/-! ### 7. Product, Subgroup, and Extremal Closure Properties -/

section Closure

/-- The product of two left coarse groups is a left coarse group. -/
@[to_additive IsLeftAddGroupCoarse.prod /-- The product of two left additive coarse groups is a
left additive coarse group. -/]
instance IsLeftGroupCoarse.prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [CoarseSpace G₁] [CoarseSpace G₂] [IsLeftGroupCoarse G₁] [IsLeftGroupCoarse G₂] :
    IsLeftGroupCoarse (G₁ × G₂) where
  left_mul_controlled := by
    intro E hE
    rw [isControlled_prod_iff] at hE ⊢
    refine ⟨(IsLeftGroupCoarse.left_mul_controlled hE.1).mono ?_,
      (IsLeftGroupCoarse.left_mul_controlled hE.2).mono ?_⟩
    · rintro _ ⟨⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩, ⟨⟨g₁, g₂⟩, ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, hab, hEq⟩, rfl⟩
      obtain ⟨hEq₁, hEq₂⟩ := Prod.mk.inj hEq
      have hx₁ : x₁ = g₁ * a₁ := congrArg Prod.fst hEq₁
      have hy₁ : y₁ = g₁ * b₁ := congrArg Prod.fst hEq₂
      exact ⟨g₁, (a₁, b₁), ⟨((a₁, a₂), (b₁, b₂)), hab, rfl⟩, Prod.ext hx₁ hy₁⟩
    · rintro _ ⟨⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩, ⟨⟨g₁, g₂⟩, ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, hab, hEq⟩, rfl⟩
      obtain ⟨hEq₁, hEq₂⟩ := Prod.mk.inj hEq
      have hx₂ : x₂ = g₂ * a₂ := congrArg Prod.snd hEq₁
      have hy₂ : y₂ = g₂ * b₂ := congrArg Prod.snd hEq₂
      exact ⟨g₂, (a₂, b₂), ⟨((a₁, a₂), (b₁, b₂)), hab, rfl⟩, Prod.ext hx₂ hy₂⟩

/-- Every subgroup of a left coarse group is a left coarse group with the subspace coarse
structure. -/
@[to_additive /-- Every additive subgroup of a left additive
coarse group is a left additive coarse group with the subspace coarse structure. -/]
instance IsLeftGroupCoarse.subgroup {G : Type*} [Group G] [CoarseSpace G] [IsLeftGroupCoarse G]
    (H : Subgroup G) : IsLeftGroupCoarse H where
  left_mul_controlled := by
    intro E hE
    rw [isControlled_subtype_iff] at hE ⊢
    refine (IsLeftGroupCoarse.left_mul_controlled hE).mono ?_
    rintro _ ⟨⟨x, y⟩, ⟨g, ⟨a, b⟩, hab, hEq⟩, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨(g : G), ((a : G), (b : G)), ⟨(a, b), hab, rfl⟩, rfl⟩

/-- The discrete coarse structure `⊥` on any group `G` makes `G` a left coarse group. -/
@[to_additive /-- The discrete coarse structure `⊥` on any additive group
`G` makes `G` a left additive coarse group. -/]
theorem isLeftGroupCoarse_bot (G : Type*) [Group G] :
    @IsLeftGroupCoarse G _ ⊥ := by
  rw [← ofGroupIdealLeft_bot G]
  exact isLeftGroupCoarse_ofGroupIdealLeft (GroupIdeal.bot G)

/-- The indiscrete coarse structure `⊤` on any group `G` makes `G` a left coarse group. -/
@[to_additive /-- The indiscrete coarse structure `⊤` on any additive
group `G` makes `G` a left additive coarse group. -/]
theorem isLeftGroupCoarse_top (G : Type*) [Group G] :
    @IsLeftGroupCoarse G _ ⊤ := by
  rw [← ofGroupIdealLeft_top G]
  exact isLeftGroupCoarse_ofGroupIdealLeft (GroupIdeal.top G)

end Closure

end CoarseSpace
