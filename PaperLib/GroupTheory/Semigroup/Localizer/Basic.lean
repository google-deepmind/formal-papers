module

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Defs
public import PaperLib.GroupTheory.Semigroup.InversePremorphism

import Mathlib.Data.Finset.Powerset

/-!
# Power Semigroup Extensions and Semigroup Localizers

This module develops binary union, hereditary and union-closed families, subsemigroup embeddings,
and `MulOpposite` equivalences (`opMulEquiv`) on `PowerSemigroup` and `FinPowerSemigroup`, defines
left, right, and two-sided semigroup localizers (`Semigroup.lLoc`, `Semigroup.rLoc`,
`Semigroup.Loc`) and fixed-point sets (`Semigroup.lFix`, `Semigroup.rFix`, `Semigroup.Fix`), and
proves `MulOpposite` duality and `MulEquiv` transport invariance.

## Main declarations

- `PowerSemigroup.union`, `PowerSemigroup.IsHereditary`, `PowerSemigroup.IsUnionClosed`,
  `PowerSemigroup.opMulEquiv`.
- `FinPowerSemigroup.subsemigroup`, `FinPowerSemigroup.mulEquivSubsemigroup`,
  `FinPowerSemigroup.opMulEquiv`.
- `Semigroup.lLoc`, `Semigroup.rLoc`, `Semigroup.Loc`, `Semigroup.lFix`, `Semigroup.rFix`,
  `Semigroup.Fix`, `Semigroup.lLoc_singleton_eq_lFix`, `Semigroup.rLoc_singleton_eq_rFix`,
  `Semigroup.Loc_singleton_eq_Fix`, `Semigroup.op_mem_lLoc_iff_mem_rLoc`,
  `Semigroup.op_mem_rLoc_iff_mem_lLoc`.
- `MulEquiv.image_lLoc`, `MulEquiv.image_rLoc`, `MulEquiv.image_Loc`,
  `MulEquiv.image_lLoc_univ`, `MulEquiv.image_rLoc_univ`, `MulEquiv.image_Loc_univ`.

## References

* Shuolin Liu, Salvatore Tringali, *Kobayashi's problem for power semigroups of inverse
  semigroups*, arXiv:2610.29525 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace PowerSemigroup

section UnionAndFamilies

variable {S : Type*}

/-- Binary union $X \cup Y$ of two elements of `PowerSemigroup S`. -/
def union (X Y : PowerSemigroup S) : PowerSemigroup S :=
  ⟨(X : Set S) ∪ (Y : Set S), X.coe_nonempty.inl⟩

lemma union_def (X Y : PowerSemigroup S) :
    union X Y = ⟨(X : Set S) ∪ (Y : Set S), X.coe_nonempty.inl⟩ := rfl

@[simp, grind =] lemma coe_union (X Y : PowerSemigroup S) :
    ((union X Y : PowerSemigroup S) : Set S) = (X : Set S) ∪ (Y : Set S) := rfl

@[simp, grind =] lemma mem_union {X Y : PowerSemigroup S} {x : S} :
    x ∈ union X Y ↔ x ∈ X ∨ x ∈ Y := Iff.rfl

lemma union_comm (X Y : PowerSemigroup S) : union X Y = union Y X :=
  SetLike.coe_injective (Set.union_comm (X : Set S) Y)

lemma union_assoc (X Y Z : PowerSemigroup S) : union (union X Y) Z = union X (union Y Z) :=
  SetLike.coe_injective (Set.union_assoc (X : Set S) Y Z)

@[simp] lemma union_self (X : PowerSemigroup S) : union X X = X :=
  SetLike.coe_injective (Set.union_self (X : Set S))

lemma le_union_left (X Y : PowerSemigroup S) : X ≤ union X Y := Set.subset_union_left

lemma le_union_right (X Y : PowerSemigroup S) : Y ≤ union X Y := Set.subset_union_right

lemma union_le {X Y Z : PowerSemigroup S} (hXZ : X ≤ Z) (hYZ : Y ≤ Z) : union X Y ≤ Z :=
  Set.union_subset hXZ hYZ

lemma mul_union [Mul S] (X Y Z : PowerSemigroup S) :
    X * union Y Z = union (X * Y) (X * Z) := SetLike.coe_injective Set.mul_union

lemma union_mul [Mul S] (X Y Z : PowerSemigroup S) :
    union X Y * Z = union (X * Z) (Y * Z) := SetLike.coe_injective Set.union_mul

/-- A family `F : Set (PowerSemigroup S)` is *hereditary* if it is closed downward under `≤`. -/
def IsHereditary (F : Set (PowerSemigroup S)) : Prop :=
  ∀ ⦃X Y : PowerSemigroup S⦄, X ∈ F → Y ≤ X → Y ∈ F

lemma isHereditary_def (F : Set (PowerSemigroup S)) :
    IsHereditary F = (∀ ⦃X Y : PowerSemigroup S⦄, X ∈ F → Y ≤ X → Y ∈ F) := rfl

@[simp, grind =] theorem isHereditary_iff {F : Set (PowerSemigroup S)} :
    IsHereditary F ↔ ∀ ⦃X Y : PowerSemigroup S⦄, X ∈ F → Y ≤ X → Y ∈ F := Iff.rfl

/-- The intersection of two hereditary families in `PowerSemigroup S` is hereditary. -/
theorem IsHereditary.inter {F G : Set (PowerSemigroup S)}
    (hF : IsHereditary F) (hG : IsHereditary G) : IsHereditary (F ∩ G) :=
  fun _ _ hXY hle ↦ ⟨hF hXY.1 hle, hG hXY.2 hle⟩

/-- The universal family `Set.univ` in `PowerSemigroup S` is hereditary. -/
theorem isHereditary_univ : IsHereditary (Set.univ : Set (PowerSemigroup S)) :=
  fun _ _ _ _ ↦ trivial

/-- A family `F : Set (PowerSemigroup S)` is *union-closed* if it is closed under `union`. -/
def IsUnionClosed (F : Set (PowerSemigroup S)) : Prop :=
  ∀ ⦃X Y : PowerSemigroup S⦄, X ∈ F → Y ∈ F → union X Y ∈ F

lemma isUnionClosed_def (F : Set (PowerSemigroup S)) :
    IsUnionClosed F = (∀ ⦃X Y : PowerSemigroup S⦄, X ∈ F → Y ∈ F → union X Y ∈ F) := rfl

@[simp, grind =] theorem isUnionClosed_iff {F : Set (PowerSemigroup S)} :
    IsUnionClosed F ↔ ∀ ⦃X Y : PowerSemigroup S⦄, X ∈ F → Y ∈ F → union X Y ∈ F := Iff.rfl

/-- The universal family `Set.univ` in `PowerSemigroup S` is union-closed. -/
theorem isUnionClosed_univ : IsUnionClosed (Set.univ : Set (PowerSemigroup S)) :=
  fun _ _ _ _ ↦ trivial

end UnionAndFamilies

section OpMulEquiv

variable {S : Type*} [Mul S]

/-- Canonical multiplicative equivalence `PowerSemigroup Sᵐᵒᵖ ≃* (PowerSemigroup S)ᵐᵒᵖ`. -/
def opMulEquiv : PowerSemigroup Sᵐᵒᵖ ≃* (PowerSemigroup S)ᵐᵒᵖ where
  toFun X := MulOpposite.op (⟨MulOpposite.unop '' (X : Set Sᵐᵒᵖ),
    X.coe_nonempty.image MulOpposite.unop⟩ : PowerSemigroup S)
  invFun Y := (⟨MulOpposite.op '' (Y.unop : Set S),
    Y.unop.coe_nonempty.image MulOpposite.op⟩ : PowerSemigroup Sᵐᵒᵖ)
  left_inv X := SetLike.coe_injective
    ((Set.image_comp MulOpposite.op MulOpposite.unop (X : Set Sᵐᵒᵖ)).symm.trans (Set.image_id _))
  right_inv Y := MulOpposite.unop_injective (SetLike.coe_injective
    ((Set.image_comp MulOpposite.unop MulOpposite.op (Y.unop : Set S)).symm.trans (Set.image_id _)))
  map_mul' X Y := MulOpposite.unop_injective <| SetLike.coe_injective <| Set.ext fun z ↦ by
    simp only [MulOpposite.unop_mul, coe_mul, Set.mem_mul]; constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨y.unop, ⟨y, hy, rfl⟩, x.unop, ⟨x, hx, rfl⟩, (MulOpposite.unop_mul x y).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, MulOpposite.unop_mul x y⟩

lemma opMulEquiv_def (X : PowerSemigroup Sᵐᵒᵖ) :
    opMulEquiv X = MulOpposite.op
      ⟨MulOpposite.unop '' (X : Set Sᵐᵒᵖ), X.coe_nonempty.image MulOpposite.unop⟩ := rfl

@[simp, grind =] lemma mem_unop_opMulEquiv {X : PowerSemigroup Sᵐᵒᵖ} {x : S} :
    x ∈ (opMulEquiv X).unop ↔ MulOpposite.op x ∈ X :=
  ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (MulOpposite.op_unop y).symm ▸ hy,
    fun hx ↦ ⟨MulOpposite.op x, hx, MulOpposite.unop_op x⟩⟩

@[simp, grind =] lemma opMulEquiv_singleton (a : Sᵐᵒᵖ) :
    opMulEquiv (singleton a) = MulOpposite.op (singleton a.unop) :=
  congrArg MulOpposite.op (SetLike.coe_injective Set.image_singleton)

@[simp, grind =] lemma opMulEquiv_symm_singleton (a : S) :
    opMulEquiv.symm (MulOpposite.op (singleton a)) = singleton (MulOpposite.op a) :=
  SetLike.coe_injective Set.image_singleton

@[grind =] lemma unop_opMulEquiv_le_iff {X Y : PowerSemigroup Sᵐᵒᵖ} :
    (opMulEquiv X).unop ≤ (opMulEquiv Y).unop ↔ X ≤ Y :=
  ⟨fun h x hx ↦ mem_unop_opMulEquiv.mp (h (mem_unop_opMulEquiv.mpr (MulOpposite.op_unop x ▸ hx))),
    fun h _ hx ↦ mem_unop_opMulEquiv.mpr (h (mem_unop_opMulEquiv.mp hx))⟩

@[simp, grind =] lemma opMulEquiv_le_iff {X Y : PowerSemigroup Sᵐᵒᵖ} :
    opMulEquiv X ≤ opMulEquiv Y ↔ X ≤ Y :=
  MulOpposite.unop_le_unop.symm.trans unop_opMulEquiv_le_iff

lemma unop_opMulEquiv_union (X Y : PowerSemigroup Sᵐᵒᵖ) :
    (opMulEquiv (union X Y)).unop = union (opMulEquiv X).unop (opMulEquiv Y).unop :=
  SetLike.coe_injective (Set.image_union MulOpposite.unop (X : Set Sᵐᵒᵖ) Y)

end OpMulEquiv

end PowerSemigroup

namespace FinPowerSemigroup

section SubsemigroupAndOp

section Semi

variable (S : Type*) [Semigroup S]

/-- The subsemigroup of `PowerSemigroup S` consisting of finite non-empty subsets of `S`. -/
def subsemigroup : Subsemigroup (PowerSemigroup S) where
  carrier := {X : PowerSemigroup S | (X : Set S).Finite}
  mul_mem' hX hY := hX.mul hY

lemma subsemigroup_def :
    (subsemigroup S : Set (PowerSemigroup S)) = {X : PowerSemigroup S | (X : Set S).Finite} := rfl

/-- `FinPowerSemigroup.subsemigroup S` is a hereditary family in `PowerSemigroup S`. -/
theorem isHereditary_subsemigroup :
    PowerSemigroup.IsHereditary (subsemigroup S : Set (PowerSemigroup S)) :=
  fun _ _ hX hle ↦ hX.subset hle

/-- `FinPowerSemigroup.subsemigroup S` is a union-closed family in `PowerSemigroup S`. -/
theorem isUnionClosed_subsemigroup :
    PowerSemigroup.IsUnionClosed (subsemigroup S : Set (PowerSemigroup S)) :=
  fun _ _ hX hY ↦ hX.union hY

variable {S}

@[simp, grind =] lemma mem_subsemigroup_iff {X : PowerSemigroup S} :
    X ∈ subsemigroup S ↔ (X : Set S).Finite := Iff.rfl

/-- Canonical isomorphism `FinPowerSemigroup S ≃* FinPowerSemigroup.subsemigroup S`. -/
def mulEquivSubsemigroup : FinPowerSemigroup S ≃* subsemigroup S where
  toFun X := ⟨toPowerSemigroup X, X.coe_finite⟩
  invFun X := ⟨(X.val : Set S), X.property, X.val.coe_nonempty⟩
  left_inv _ := SetLike.coe_injective rfl
  right_inv _ := Subtype.ext (SetLike.coe_injective rfl)
  map_mul' _ _ := rfl

lemma mulEquivSubsemigroup_def (X : FinPowerSemigroup S) :
    mulEquivSubsemigroup X = ⟨toPowerSemigroup X, X.coe_finite⟩ := rfl

@[simp, grind =] lemma coe_mulEquivSubsemigroup (X : FinPowerSemigroup S) :
    ((mulEquivSubsemigroup X : subsemigroup S) : PowerSemigroup S) = toPowerSemigroup X := rfl

@[grind =] lemma mem_mulEquivSubsemigroup {X : FinPowerSemigroup S} {x : S} :
    x ∈ (mulEquivSubsemigroup X : PowerSemigroup S) ↔ x ∈ X := Iff.rfl

@[simp, grind =] lemma coe_mulEquivSubsemigroup_symm (X : subsemigroup S) :
    ((mulEquivSubsemigroup.symm X : FinPowerSemigroup S) : Set S) = (X : PowerSemigroup S) := rfl

@[simp, grind =] lemma mem_mulEquivSubsemigroup_symm {X : subsemigroup S} {x : S} :
    x ∈ mulEquivSubsemigroup.symm X ↔ x ∈ (X : PowerSemigroup S) := Iff.rfl

end Semi

variable {S : Type*} [Mul S]

/-- Canonical equivalence `FinPowerSemigroup Sᵐᵒᵖ ≃* (FinPowerSemigroup S)ᵐᵒᵖ`. -/
def opMulEquiv : FinPowerSemigroup Sᵐᵒᵖ ≃* (FinPowerSemigroup S)ᵐᵒᵖ where
  toFun X := MulOpposite.op (⟨MulOpposite.unop '' (X : Set Sᵐᵒᵖ),
    X.coe_finite.image MulOpposite.unop, X.coe_nonempty.image MulOpposite.unop⟩ :
      FinPowerSemigroup S)
  invFun Y := (⟨MulOpposite.op '' (Y.unop : Set S),
    Y.unop.coe_finite.image MulOpposite.op, Y.unop.coe_nonempty.image MulOpposite.op⟩ :
      FinPowerSemigroup Sᵐᵒᵖ)
  left_inv X := SetLike.coe_injective
    ((Set.image_comp MulOpposite.op MulOpposite.unop (X : Set Sᵐᵒᵖ)).symm.trans (Set.image_id _))
  right_inv Y := MulOpposite.unop_injective (SetLike.coe_injective
    ((Set.image_comp MulOpposite.unop MulOpposite.op (Y.unop : Set S)).symm.trans (Set.image_id _)))
  map_mul' X Y := MulOpposite.unop_injective <| SetLike.coe_injective <| Set.ext fun z ↦ by
    simp only [MulOpposite.unop_mul, coe_mul, Set.mem_mul]; constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨y.unop, ⟨y, hy, rfl⟩, x.unop, ⟨x, hx, rfl⟩, (MulOpposite.unop_mul x y).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, MulOpposite.unop_mul x y⟩

lemma opMulEquiv_def (X : FinPowerSemigroup Sᵐᵒᵖ) :
    opMulEquiv X = MulOpposite.op ⟨MulOpposite.unop '' (X : Set Sᵐᵒᵖ),
      X.coe_finite.image MulOpposite.unop, X.coe_nonempty.image MulOpposite.unop⟩ := rfl

@[simp, grind =] lemma mem_unop_opMulEquiv {X : FinPowerSemigroup Sᵐᵒᵖ} {x : S} :
    x ∈ (opMulEquiv X).unop ↔ MulOpposite.op x ∈ X :=
  ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (MulOpposite.op_unop y).symm ▸ hy,
    fun hx ↦ ⟨MulOpposite.op x, hx, MulOpposite.unop_op x⟩⟩

@[simp, grind =] lemma opMulEquiv_singleton (a : Sᵐᵒᵖ) :
    opMulEquiv (singleton a) = MulOpposite.op (singleton a.unop) :=
  congrArg MulOpposite.op (SetLike.coe_injective Set.image_singleton)

@[simp, grind =] lemma opMulEquiv_symm_singleton (a : S) :
    opMulEquiv.symm (MulOpposite.op (singleton a)) = singleton (MulOpposite.op a) :=
  SetLike.coe_injective Set.image_singleton

@[grind =] lemma unop_opMulEquiv_le_iff {X Y : FinPowerSemigroup Sᵐᵒᵖ} :
    (opMulEquiv X).unop ≤ (opMulEquiv Y).unop ↔ X ≤ Y :=
  ⟨fun h x hx ↦ mem_unop_opMulEquiv.mp (h (mem_unop_opMulEquiv.mpr (MulOpposite.op_unop x ▸ hx))),
    fun h _ hx ↦ mem_unop_opMulEquiv.mpr (h (mem_unop_opMulEquiv.mp hx))⟩

@[simp, grind =] lemma opMulEquiv_le_iff {X Y : FinPowerSemigroup Sᵐᵒᵖ} :
    opMulEquiv X ≤ opMulEquiv Y ↔ X ≤ Y :=
  MulOpposite.unop_le_unop.symm.trans unop_opMulEquiv_le_iff

end SubsemigroupAndOp

end FinPowerSemigroup

namespace Semigroup

section LocalizerDefinitions

variable {S : Type*} [Semigroup S]

/-- The left localizer of `a : S` relative to `θ : S → Set S`. -/
def lLoc (a : S) (θ : S → Set S) : Set S :=
  {b : S | b ∈ θ b ∧ a * b = b ∧ ∀ x ∈ θ b, a * x = b → x = b}

lemma lLoc_def (a : S) (θ : S → Set S) :
    lLoc a θ = {b : S | b ∈ θ b ∧ a * b = b ∧ ∀ x ∈ θ b, a * x = b → x = b} := rfl

@[simp, grind =] theorem mem_lLoc_iff {a b : S} {θ : S → Set S} :
    b ∈ lLoc a θ ↔ b ∈ θ b ∧ a * b = b ∧ ∀ x ∈ θ b, a * x = b → x = b := Iff.rfl

/-- The right localizer of `a : S` relative to `θ : S → Set S`. -/
def rLoc (a : S) (θ : S → Set S) : Set S :=
  {b : S | b ∈ θ b ∧ b * a = b ∧ ∀ x ∈ θ b, x * a = b → x = b}

lemma rLoc_def (a : S) (θ : S → Set S) :
    rLoc a θ = {b : S | b ∈ θ b ∧ b * a = b ∧ ∀ x ∈ θ b, x * a = b → x = b} := rfl

@[simp, grind =] theorem mem_rLoc_iff {a b : S} {θ : S → Set S} :
    b ∈ rLoc a θ ↔ b ∈ θ b ∧ b * a = b ∧ ∀ x ∈ θ b, x * a = b → x = b := Iff.rfl

/-- The two-sided localizer `lLoc a θ ∩ rLoc a θ` of `a : S` relative to `θ : S → Set S`. -/
def Loc (a : S) (θ : S → Set S) : Set S := lLoc a θ ∩ rLoc a θ

lemma Loc_def (a : S) (θ : S → Set S) : Loc a θ = lLoc a θ ∩ rLoc a θ := rfl

@[simp, grind =] theorem mem_Loc_iff {a b : S} {θ : S → Set S} :
    b ∈ Loc a θ ↔ b ∈ lLoc a θ ∧ b ∈ rLoc a θ := Iff.rfl

/-- The left fixed-point set `{b : S | a * b = b}` of `a : S`. -/
def lFix (a : S) : Set S := {b : S | a * b = b}

lemma lFix_def (a : S) : lFix a = {b : S | a * b = b} := rfl

@[simp, grind =] theorem mem_lFix_iff {a b : S} : b ∈ lFix a ↔ a * b = b := Iff.rfl

/-- The right fixed-point set `{b : S | b * a = b}` of `a : S`. -/
def rFix (a : S) : Set S := {b : S | b * a = b}

lemma rFix_def (a : S) : rFix a = {b : S | b * a = b} := rfl

@[simp, grind =] theorem mem_rFix_iff {a b : S} : b ∈ rFix a ↔ b * a = b := Iff.rfl

/-- The two-sided fixed-point set `lFix a ∩ rFix a` of `a : S`. -/
def Fix (a : S) : Set S := lFix a ∩ rFix a

lemma Fix_def (a : S) : Fix a = lFix a ∩ rFix a := rfl

@[simp, grind =] theorem mem_Fix_iff {a b : S} : b ∈ Fix a ↔ b ∈ lFix a ∧ b ∈ rFix a := Iff.rfl

/-- Relative to `b ↦ {b}`, `Semigroup.lLoc` reduces to `Semigroup.lFix`. -/
theorem lLoc_singleton_eq_lFix (a : S) : lLoc a (fun b ↦ ({b} : Set S)) = lFix a :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hab, _⟩ ↦ hab, fun hab ↦ ⟨rfl, hab, fun _ hx _ ↦ hx⟩⟩

/-- Relative to `b ↦ {b}`, `Semigroup.rLoc` reduces to `Semigroup.rFix`. -/
theorem rLoc_singleton_eq_rFix (a : S) : rLoc a (fun b ↦ ({b} : Set S)) = rFix a :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hba, _⟩ ↦ hba, fun hba ↦ ⟨rfl, hba, fun _ hx _ ↦ hx⟩⟩

/-- Relative to `b ↦ {b}`, `Semigroup.Loc` reduces to `Semigroup.Fix`. -/
theorem Loc_singleton_eq_Fix (a : S) : Loc a (fun b ↦ ({b} : Set S)) = Fix a := by
  rw [Loc_def, lLoc_singleton_eq_lFix, rLoc_singleton_eq_rFix, Fix_def]

theorem mem_lLoc_const_iff {a b : S} {U : Set S} :
    b ∈ lLoc a (fun _ ↦ U) ↔ b ∈ U ∧ a * b = b ∧ ∀ x ∈ U, a * x = b → x = b := Iff.rfl

theorem mem_rLoc_const_iff {a b : S} {U : Set S} :
    b ∈ rLoc a (fun _ ↦ U) ↔ b ∈ U ∧ b * a = b ∧ ∀ x ∈ U, x * a = b → x = b := Iff.rfl

theorem mem_Loc_const_iff {a b : S} {U : Set S} :
    b ∈ Loc a (fun _ ↦ U) ↔ b ∈ lLoc a (fun _ ↦ U) ∧ b ∈ rLoc a (fun _ ↦ U) := Iff.rfl

theorem mem_lLoc_univ_iff {a b : S} :
    b ∈ lLoc a (fun _ ↦ Set.univ) ↔ a * b = b ∧ ∀ x : S, a * x = b → x = b := by
  simp only [mem_lLoc_iff, Set.mem_univ, forall_true_left, true_and]

theorem mem_rLoc_univ_iff {a b : S} :
    b ∈ rLoc a (fun _ ↦ Set.univ) ↔ b * a = b ∧ ∀ x : S, x * a = b → x = b := by
  simp only [mem_rLoc_iff, Set.mem_univ, forall_true_left, true_and]

theorem mem_Loc_univ_iff {a b : S} :
    b ∈ Loc a (fun _ ↦ Set.univ) ↔
      b ∈ lLoc a (fun _ ↦ Set.univ) ∧ b ∈ rLoc a (fun _ ↦ Set.univ) := Iff.rfl

/-- Membership in `Semigroup.lLoc a θ` depends on `θ` only through `θ b`. -/
theorem mem_lLoc_iff_mem_lLoc_const {a b : S} {θ : S → Set S} :
    b ∈ lLoc a θ ↔ b ∈ lLoc a (fun _ ↦ θ b) := Iff.rfl

/-- Antitonicity of `Semigroup.lLoc` under pointwise gauge inclusion. -/
theorem mem_lLoc_of_subset {a b : S} {θ₁ θ₂ : S → Set S}
    (hsub : θ₁ b ⊆ θ₂ b) (hb₁ : b ∈ θ₁ b) (hb₂ : b ∈ lLoc a θ₂) : b ∈ lLoc a θ₁ :=
  ⟨hb₁, hb₂.2.1, fun x hx hax ↦ hb₂.2.2 x (hsub hx) hax⟩

/-- Membership in `Semigroup.rLoc a θ` depends on `θ` only through `θ b`. -/
theorem mem_rLoc_iff_mem_rLoc_const {a b : S} {θ : S → Set S} :
    b ∈ rLoc a θ ↔ b ∈ rLoc a (fun _ ↦ θ b) := Iff.rfl

/-- Antitonicity of `Semigroup.rLoc` under pointwise gauge inclusion. -/
theorem mem_rLoc_of_subset {a b : S} {θ₁ θ₂ : S → Set S}
    (hsub : θ₁ b ⊆ θ₂ b) (hb₁ : b ∈ θ₁ b) (hb₂ : b ∈ rLoc a θ₂) : b ∈ rLoc a θ₁ :=
  ⟨hb₁, hb₂.2.1, fun x hx hxa ↦ hb₂.2.2 x (hsub hx) hxa⟩

/-- Membership in `Semigroup.Loc a θ` depends on `θ` only through `θ b`. -/
theorem mem_Loc_iff_mem_Loc_const {a b : S} {θ : S → Set S} :
    b ∈ Loc a θ ↔ b ∈ Loc a (fun _ ↦ θ b) := Iff.rfl

/-- Antitonicity of `Semigroup.Loc` under pointwise gauge inclusion. -/
theorem mem_Loc_of_subset {a b : S} {θ₁ θ₂ : S → Set S}
    (hsub : θ₁ b ⊆ θ₂ b) (hb₁ : b ∈ θ₁ b) (hb₂ : b ∈ Loc a θ₂) : b ∈ Loc a θ₁ :=
  ⟨mem_lLoc_of_subset hsub hb₁ hb₂.1, mem_rLoc_of_subset hsub hb₁ hb₂.2⟩

/-- `MulOpposite` duality between `Semigroup.lLoc` in `Sᵐᵒᵖ` and `Semigroup.rLoc` in `S`. -/
theorem op_mem_lLoc_iff_mem_rLoc {a b : S} {θ : S → Set S} :
    MulOpposite.op b ∈ lLoc (MulOpposite.op a) (fun y : Sᵐᵒᵖ ↦ MulOpposite.op '' θ y.unop) ↔
      b ∈ rLoc a θ := by
  simp only [mem_lLoc_iff, mem_rLoc_iff, MulOpposite.unop_op,
    MulOpposite.op_injective.mem_set_image, ← MulOpposite.op_mul, MulOpposite.op_inj]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h x hx hxa ↦ MulOpposite.op_injective
      (h (MulOpposite.op x) ⟨x, hx, rfl⟩ (by rw [← MulOpposite.op_mul, hxa])),
    fun h z hz hza ↦ ?_⟩)
  obtain ⟨x, hx, rfl⟩ := hz
  exact congrArg MulOpposite.op
    (h x hx (MulOpposite.op_injective (by rw [MulOpposite.op_mul, hza])))

/-- `MulOpposite` duality between `Semigroup.rLoc` in `Sᵐᵒᵖ` and `Semigroup.lLoc` in `S`. -/
theorem op_mem_rLoc_iff_mem_lLoc {a b : S} {θ : S → Set S} :
    MulOpposite.op b ∈ rLoc (MulOpposite.op a) (fun y : Sᵐᵒᵖ ↦ MulOpposite.op '' θ y.unop) ↔
      b ∈ lLoc a θ := by
  simp only [mem_rLoc_iff, mem_lLoc_iff, MulOpposite.unop_op,
    MulOpposite.op_injective.mem_set_image, ← MulOpposite.op_mul, MulOpposite.op_inj]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h x hx hax ↦ MulOpposite.op_injective
      (h (MulOpposite.op x) ⟨x, hx, rfl⟩ (by rw [← MulOpposite.op_mul, hax])),
    fun h z hz haz ↦ ?_⟩)
  obtain ⟨x, hx, rfl⟩ := hz
  exact congrArg MulOpposite.op
    (h x hx (MulOpposite.op_injective (by rw [MulOpposite.op_mul, haz])))

end LocalizerDefinitions

end Semigroup

namespace MulEquiv

section LocalizerInvariance

variable {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T)

private lemma mem_image_iff_symm (U : Set S) (y : T) : y ∈ e '' U ↔ e.symm y ∈ U :=
  ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.symm_apply_apply x).symm ▸ hx,
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

/-- Transport of `Semigroup.lLoc` under a multiplicative isomorphism `e : S ≃* T`. -/
theorem image_lLoc (a : S) (θ : S → Set S) :
    e '' Semigroup.lLoc a θ = Semigroup.lLoc (e a) (fun y : T ↦ e '' θ (e.symm y)) := by
  ext y; rw [Semigroup.mem_lLoc_iff, mem_image_iff_symm, mem_image_iff_symm, Semigroup.mem_lLoc_iff]
  refine and_congr Iff.rfl (and_congr
    ⟨fun h ↦ by rw [← e.apply_symm_apply y, ← map_mul, h],
      fun h ↦ e.injective (by rw [map_mul, e.apply_symm_apply, h])⟩
    ⟨fun h z hz haz ↦ ?_, fun h x hx hax ↦ e.injective (by
      have h1 := h (e x) ⟨x, hx, rfl⟩ (by rw [← map_mul, hax, e.apply_symm_apply])
      rw [h1, e.apply_symm_apply])⟩)
  obtain ⟨x, hx, rfl⟩ := hz
  exact (congrArg e (h x hx (e.injective (by rw [map_mul, haz, e.apply_symm_apply])))).trans
    (e.apply_symm_apply y)

/-- Transport of `Semigroup.rLoc` under a multiplicative isomorphism `e : S ≃* T`. -/
theorem image_rLoc (a : S) (θ : S → Set S) :
    e '' Semigroup.rLoc a θ = Semigroup.rLoc (e a) (fun y : T ↦ e '' θ (e.symm y)) := by
  ext y; rw [Semigroup.mem_rLoc_iff, mem_image_iff_symm, mem_image_iff_symm, Semigroup.mem_rLoc_iff]
  refine and_congr Iff.rfl (and_congr
    ⟨fun h ↦ by rw [← e.apply_symm_apply y, ← map_mul, h],
      fun h ↦ e.injective (by rw [map_mul, e.apply_symm_apply, h])⟩
    ⟨fun h z hz hza ↦ ?_, fun h x hx hxa ↦ e.injective (by
      have h1 := h (e x) ⟨x, hx, rfl⟩ (by rw [← map_mul, hxa, e.apply_symm_apply])
      rw [h1, e.apply_symm_apply])⟩)
  obtain ⟨x, hx, rfl⟩ := hz
  exact (congrArg e (h x hx (e.injective (by rw [map_mul, hza, e.apply_symm_apply])))).trans
    (e.apply_symm_apply y)

/-- Transport of `Semigroup.Loc` under a multiplicative isomorphism `e : S ≃* T`. -/
theorem image_Loc (a : S) (θ : S → Set S) :
    e '' Semigroup.Loc a θ = Semigroup.Loc (e a) (fun y : T ↦ e '' θ (e.symm y)) := by
  rw [Semigroup.Loc_def, Set.image_inter e.injective, image_lLoc, image_rLoc, Semigroup.Loc_def]

theorem mem_lLoc_iff {a b : S} {θ : S → Set S} :
    e b ∈ Semigroup.lLoc (e a) (fun y : T ↦ e '' θ (e.symm y)) ↔ b ∈ Semigroup.lLoc a θ := by
  rw [← image_lLoc, e.injective.mem_set_image]

theorem mem_rLoc_iff {a b : S} {θ : S → Set S} :
    e b ∈ Semigroup.rLoc (e a) (fun y : T ↦ e '' θ (e.symm y)) ↔ b ∈ Semigroup.rLoc a θ := by
  rw [← image_rLoc, e.injective.mem_set_image]

theorem mem_Loc_iff {a b : S} {θ : S → Set S} :
    e b ∈ Semigroup.Loc (e a) (fun y : T ↦ e '' θ (e.symm y)) ↔ b ∈ Semigroup.Loc a θ := by
  rw [← image_Loc, e.injective.mem_set_image]

/-- Transport of the total left localizer under a multiplicative isomorphism `e : S ≃* T`. -/
theorem image_lLoc_univ (a : S) :
    e '' Semigroup.lLoc a (fun _ ↦ Set.univ) = Semigroup.lLoc (e a) (fun _ ↦ Set.univ) := by
  simpa only [Set.image_univ_of_surjective e.surjective] using image_lLoc e a (fun _ ↦ Set.univ)

/-- Transport of the total right localizer under a multiplicative isomorphism `e : S ≃* T`. -/
theorem image_rLoc_univ (a : S) :
    e '' Semigroup.rLoc a (fun _ ↦ Set.univ) = Semigroup.rLoc (e a) (fun _ ↦ Set.univ) := by
  simpa only [Set.image_univ_of_surjective e.surjective] using image_rLoc e a (fun _ ↦ Set.univ)

/-- Transport of the total two-sided localizer under a multiplicative isomorphism `e : S ≃* T`. -/
theorem image_Loc_univ (a : S) :
    e '' Semigroup.Loc a (fun _ ↦ Set.univ) = Semigroup.Loc (e a) (fun _ ↦ Set.univ) := by
  simpa only [Set.image_univ_of_surjective e.surjective] using image_Loc e a (fun _ ↦ Set.univ)

end LocalizerInvariance

end MulEquiv
