module

public import PaperLib.Order.Lattice.ResiduatedLattice
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Order.SetNotation

import Mathlib.Data.Set.Lattice.Order

/-!
# Subalgebras and Isomorphisms of Residuated Semigroups

This module develops subalgebras (`IsSubalgebra`, `Subalgebra`), generated subalgebra closures
(`Subalgebra.closure`, `Subalgebra.closure_induction`), order-preserving homomorphisms (`IsHom`),
bundled isomorphisms (`IsIso`, `Iso`, `Iso.mapSubalgebra`, `Iso.subalgebraMapIso`,
`Iso.isoTopSubalgebra`), a scoped universe-lifting instance (`ULift.instResiduatedSemigroup`),
and concrete `[Nontrivial]` witnesses on `ResiduatedLattice.IntRL`.

## Main declarations

- `ResiduatedSemigroup.IsSubalgebra`, `ResiduatedSemigroup.isSubalgebra_sInter`,
  `ResiduatedSemigroup.Subalgebra`, `ResiduatedSemigroup.Subalgebra.instResiduatedSemigroup`,
  `ResiduatedSemigroup.Subalgebra.closure`, `ResiduatedSemigroup.Subalgebra.closure_induction`.
- `ResiduatedSemigroup.IsHom`, `ResiduatedSemigroup.IsIso`, `ResiduatedSemigroup.Iso`,
  `ResiduatedSemigroup.Iso.mapSubalgebra`, `ResiduatedSemigroup.Iso.subalgebraMapIso`,
  `ResiduatedSemigroup.Iso.isoTopSubalgebra`.
- `ResiduatedSemigroup.ULift.instResiduatedSemigroup`,
  `ResiduatedSemigroup.exists_nontrivial_subalgebra_and_iso`.

## References

* Szabolcs Mikulás, *Finite Model Properties for Residuated Semigroups*, arXiv:2211.11685 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace ResiduatedSemigroup

section UnbundledSubalgebra

variable {A : Type*} [ResiduatedSemigroup A]

/-- A subset `S` of a residuated semigroup `A` is a subalgebra carrier if it is closed under
multiplication `*`, left division `ldiv`, and right division `rdiv`. -/
def IsSubalgebra (S : Set A) : Prop :=
  (∀ x y : A, x ∈ S → y ∈ S → x * y ∈ S) ∧
    (∀ x y : A, x ∈ S → y ∈ S → ldiv x y ∈ S) ∧
    (∀ x y : A, x ∈ S → y ∈ S → rdiv x y ∈ S)

/-- Characterization of `ResiduatedSemigroup.IsSubalgebra`. -/
@[simp]
theorem isSubalgebra_iff {S : Set A} :
    IsSubalgebra S ↔
      (∀ x y : A, x ∈ S → y ∈ S → x * y ∈ S) ∧
        (∀ x y : A, x ∈ S → y ∈ S → ldiv x y ∈ S) ∧
        (∀ x y : A, x ∈ S → y ∈ S → rdiv x y ∈ S) :=
  Iff.rfl

/-- The universal set `Set.univ` is a residuated semigroup subalgebra carrier. -/
theorem isSubalgebra_univ : IsSubalgebra (Set.univ : Set A) :=
  ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- Any intersection of residuated semigroup subalgebra carriers is a subalgebra carrier. -/
theorem isSubalgebra_sInter {C : Set (Set A)} (hC : ∀ S ∈ C, IsSubalgebra S) :
    IsSubalgebra (⋂₀ C) :=
  ⟨fun x y hx hy ↦ Set.mem_sInter.mpr fun S hS ↦
      (hC S hS).1 x y (Set.mem_sInter.mp hx S hS) (Set.mem_sInter.mp hy S hS),
   fun x y hx hy ↦ Set.mem_sInter.mpr fun S hS ↦
      (hC S hS).2.1 x y (Set.mem_sInter.mp hx S hS) (Set.mem_sInter.mp hy S hS),
   fun x y hx hy ↦ Set.mem_sInter.mpr fun S hS ↦
      (hC S hS).2.2 x y (Set.mem_sInter.mp hx S hS) (Set.mem_sInter.mp hy S hS)⟩

end UnbundledSubalgebra

/-- A bundled subalgebra of a partially ordered residuated semigroup `A`. -/
structure Subalgebra (A : Type*) [ResiduatedSemigroup A] where
  /-- The underlying carrier set of the subalgebra. -/
  carrier : Set A
  /-- Closure under multiplication `*`. -/
  mul_mem' : ∀ ⦃x y : A⦄, x ∈ carrier → y ∈ carrier → x * y ∈ carrier
  /-- Closure under left division `ldiv`. -/
  ldiv_mem' : ∀ ⦃x y : A⦄, x ∈ carrier → y ∈ carrier → ldiv x y ∈ carrier
  /-- Closure under right division `rdiv`. -/
  rdiv_mem' : ∀ ⦃x y : A⦄, x ∈ carrier → y ∈ carrier → rdiv x y ∈ carrier

namespace Subalgebra

section Basic

variable {A : Type*} [ResiduatedSemigroup A]

/-- `SetLike` instance viewing `Subalgebra A` as a subset of `A`. -/
instance instSetLike : SetLike (Subalgebra A) A where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr

/-- Partial order on `Subalgebra A` by subset inclusion. -/
instance instPartialOrder : PartialOrder (Subalgebra A) := .ofSetLike (Subalgebra A)

/-- Definitional unfolding of the carrier coercion of `Subalgebra`. -/
theorem subalgebra_def (S : Subalgebra A) : (S : Set A) = S.carrier := rfl

/-- Two residuated semigroup subalgebras are equal iff they have the same elements. -/
@[ext]
theorem ext {S T : Subalgebra A} (h : ∀ x : A, x ∈ S ↔ x ∈ T) : S = T := SetLike.ext h

/-- Membership in a subalgebra constructed by `Subalgebra.mk`. -/
@[simp]
theorem mem_mk {s : Set A} {hm hl hr} {x : A} : x ∈ mk s hm hl hr ↔ x ∈ s := Iff.rfl

/-- A subalgebra is closed under multiplication `*`. -/
theorem mul_mem {S : Subalgebra A} {x y : A} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S :=
  S.mul_mem' hx hy

/-- A subalgebra is closed under left division `ldiv`. -/
theorem ldiv_mem {S : Subalgebra A} {x y : A} (hx : x ∈ S) (hy : y ∈ S) : ldiv x y ∈ S :=
  S.ldiv_mem' hx hy

/-- A subalgebra is closed under right division `rdiv`. -/
theorem rdiv_mem {S : Subalgebra A} {x y : A} (hx : x ∈ S) (hy : y ∈ S) : rdiv x y ∈ S :=
  S.rdiv_mem' hx hy

variable (A) in
/-- The top subalgebra of `A`, with carrier `Set.univ`. -/
def topSubalgebra : Subalgebra A where
  carrier := Set.univ
  mul_mem' _ _ _ _ := trivial
  ldiv_mem' _ _ _ _ := trivial
  rdiv_mem' _ _ _ _ := trivial

/-- Every element of `A` belongs to `Subalgebra.topSubalgebra A`. -/
@[simp]
theorem mem_topSubalgebra (x : A) : x ∈ topSubalgebra A := trivial

/-- Induced `ResiduatedSemigroup` structure on a subalgebra `S : Subalgebra A`. -/
instance instResiduatedSemigroup (S : Subalgebra A) : ResiduatedSemigroup S where
  mul x y := ⟨(x : A) * y, S.mul_mem x.property y.property⟩
  mul_assoc x y z := Subtype.ext (mul_assoc (x : A) y z)
  ldiv x y := ⟨ldiv (x : A) y, S.ldiv_mem x.property y.property⟩
  rdiv x y := ⟨rdiv (x : A) y, S.rdiv_mem x.property y.property⟩
  mul_le_iff_le_rdiv x y z := mul_le_iff_le_rdiv (x : A) y z
  mul_le_iff_le_ldiv x y z := mul_le_iff_le_ldiv (x : A) y z

/-- Order `≤` on a subalgebra agrees with `≤` in the ambient residuated semigroup. -/
theorem coe_le_coe {S : Subalgebra A} {x y : S} : (x : A) ≤ y ↔ x ≤ y := Iff.rfl

/-- Strict order `<` on a subalgebra agrees with `<` in the ambient residuated semigroup. -/
theorem coe_lt_coe {S : Subalgebra A} {x y : S} : (x : A) < y ↔ x < y := Iff.rfl

/-- Coercion of multiplication from a subalgebra `S` to `A`. -/
@[simp]
theorem coe_mul {S : Subalgebra A} (x y : S) : ((x * y : S) : A) = (x : A) * y := rfl

/-- Coercion of left division from a subalgebra `S` to `A`. -/
@[simp]
theorem coe_ldiv {S : Subalgebra A} (x y : S) : ((ldiv x y : S) : A) = ldiv (x : A) y := rfl

/-- Coercion of right division from a subalgebra `S` to `A`. -/
@[simp]
theorem coe_rdiv {S : Subalgebra A} (x y : S) : ((rdiv x y : S) : A) = rdiv (x : A) y := rfl

end Basic

section Closure

variable {A : Type*} [ResiduatedSemigroup A]

/-- The smallest residuated semigroup subalgebra containing a subset `s : Set A`. -/
@[expose] def closure (s : Set A) : Subalgebra A where
  carrier := ⋂₀ {S : Set A | IsSubalgebra S ∧ s ⊆ S}
  mul_mem' :=
    (isSubalgebra_iff.mp
      (isSubalgebra_sInter (C := {S : Set A | IsSubalgebra S ∧ s ⊆ S}) fun _ hS ↦ hS.1)).1
  ldiv_mem' :=
    (isSubalgebra_iff.mp
      (isSubalgebra_sInter (C := {S : Set A | IsSubalgebra S ∧ s ⊆ S}) fun _ hS ↦ hS.1)).2.1
  rdiv_mem' :=
    (isSubalgebra_iff.mp
      (isSubalgebra_sInter (C := {S : Set A | IsSubalgebra S ∧ s ⊆ S}) fun _ hS ↦ hS.1)).2.2

/-- Definitional unfolding of the carrier of `Subalgebra.closure`. -/
theorem closure_def (s : Set A) :
    (closure s : Set A) = ⋂₀ {S : Set A | IsSubalgebra S ∧ s ⊆ S} :=
  rfl

/-- Every generating set is contained in its subalgebra closure. -/
theorem subset_closure {s : Set A} : s ⊆ closure s :=
  fun _ hx ↦ Set.mem_sInter.mpr fun _ hS ↦ hS.2 hx

/-- Galois insertion property: `closure s ≤ S ↔ s ⊆ S`. -/
theorem closure_le {s : Set A} {S : Subalgebra A} : closure s ≤ S ↔ s ⊆ S :=
  ⟨fun h ↦ Set.Subset.trans subset_closure h,
   fun h ↦ Set.sInter_subset_of_mem ⟨⟨fun _ _ ha hb ↦ S.mul_mem ha hb,
     fun _ _ ha hb ↦ S.ldiv_mem ha hb, fun _ _ ha hb ↦ S.rdiv_mem ha hb⟩, h⟩⟩

/-- Membership in `closure s` is equivalent to membership in every subalgebra containing `s`. -/
theorem mem_closure_iff {s : Set A} {x : A} :
    x ∈ closure s ↔ ∀ S : Subalgebra A, s ⊆ S → x ∈ S := by
  refine ⟨fun hx S hs ↦ closure_le.mpr hs hx, fun h ↦ Set.mem_sInter.mpr fun T hT ↦ ?_⟩
  let S : Subalgebra A :=
    { carrier := T
      mul_mem' := fun _ _ ha hb ↦ hT.1.1 _ _ ha hb
      ldiv_mem' := fun _ _ ha hb ↦ hT.1.2.1 _ _ ha hb
      rdiv_mem' := fun _ _ ha hb ↦ hT.1.2.2 _ _ ha hb }
  exact h S hT.2

/-- Induction principle for elements of the generated subalgebra `Subalgebra.closure s`. -/
theorem closure_induction {s : Set A} {p : (x : A) → x ∈ closure s → Prop}
    (mem : ∀ (x) (hx : x ∈ s), p x (subset_closure hx))
    (mul : ∀ x y hx hy, p x hx → p y hy → p (x * y) (mul_mem hx hy))
    (ldiv : ∀ x y hx hy, p x hx → p y hy →
      p (ResiduatedSemigroup.ldiv x y) (ldiv_mem hx hy))
    (rdiv : ∀ x y hx hy, p x hx → p y hy →
      p (ResiduatedSemigroup.rdiv x y) (rdiv_mem hx hy))
    {x : A} (hx : x ∈ closure s) : p x hx := by
  let S : Subalgebra A :=
    { carrier := {y | ∃ hy : y ∈ closure s, p y hy}
      mul_mem' := fun _ _ ⟨ha, hpa⟩ ⟨hb, hpb⟩ ↦ ⟨mul_mem ha hb, mul _ _ ha hb hpa hpb⟩
      ldiv_mem' := fun _ _ ⟨ha, hpa⟩ ⟨hb, hpb⟩ ↦ ⟨ldiv_mem ha hb, ldiv _ _ ha hb hpa hpb⟩
      rdiv_mem' := fun _ _ ⟨ha, hpa⟩ ⟨hb, hpb⟩ ↦ ⟨rdiv_mem ha hb, rdiv _ _ ha hb hpa hpb⟩ }
  exact (closure_le (S := S).mpr (fun y hy ↦ ⟨subset_closure hy, mem y hy⟩) hx).2

end Closure

end Subalgebra

section Morphisms

variable {A B C : Type*} [ResiduatedSemigroup A] [ResiduatedSemigroup B] [ResiduatedSemigroup C]

/-- A homomorphism of partially ordered residuated semigroups is a monotone map preserving
`*`, `ldiv`, and `rdiv`. -/
def IsHom (f : A → B) : Prop :=
  Monotone f ∧
    (∀ x y : A, f (x * y) = f x * f y) ∧
    (∀ x y : A, f (ldiv x y) = ldiv (f x) (f y)) ∧
    (∀ x y : A, f (rdiv x y) = rdiv (f x) (f y))

/-- Characterization of `ResiduatedSemigroup.IsHom`. -/
@[simp]
theorem isHom_iff {f : A → B} :
    IsHom f ↔
      Monotone f ∧
        (∀ x y : A, f (x * y) = f x * f y) ∧
        (∀ x y : A, f (ldiv x y) = ldiv (f x) (f y)) ∧
        (∀ x y : A, f (rdiv x y) = rdiv (f x) (f y)) :=
  Iff.rfl

/-- The composition of two residuated semigroup homomorphisms is a homomorphism. -/
theorem IsHom.comp {g : B → C} {f : A → B} (hg : IsHom g) (hf : IsHom f) : IsHom (g ∘ f) :=
  ⟨hg.1.comp hf.1,
   fun x y ↦ by simp [hf.2.1, hg.2.1],
   fun x y ↦ by simp [hf.2.2.1, hg.2.2.1],
   fun x y ↦ by simp [hf.2.2.2, hg.2.2.2]⟩

/-- A bijection `e : A ≃ B` is a residuated semigroup isomorphism iff it reflects and preserves
the partial order and preserves `*`, `ldiv`, and `rdiv`. -/
def IsIso (e : A ≃ B) : Prop :=
  (∀ x y : A, e x ≤ e y ↔ x ≤ y) ∧
    (∀ x y : A, e (x * y) = e x * e y) ∧
    (∀ x y : A, e (ldiv x y) = ldiv (e x) (e y)) ∧
    (∀ x y : A, e (rdiv x y) = rdiv (e x) (e y))

/-- Characterization of `ResiduatedSemigroup.IsIso`. -/
@[simp]
theorem isIso_iff {e : A ≃ B} :
    IsIso e ↔
      (∀ x y : A, e x ≤ e y ↔ x ≤ y) ∧
        (∀ x y : A, e (x * y) = e x * e y) ∧
        (∀ x y : A, e (ldiv x y) = ldiv (e x) (e y)) ∧
        (∀ x y : A, e (rdiv x y) = rdiv (e x) (e y)) :=
  Iff.rfl

/-- Every residuated semigroup isomorphism is a residuated semigroup homomorphism. -/
theorem IsIso.isHom {e : A ≃ B} (he : IsIso e) : IsHom e :=
  ⟨fun _ _ h ↦ (he.1 _ _).mpr h, he.2⟩

/-- The inverse of a residuated semigroup isomorphism is an isomorphism. -/
theorem IsIso.symm {e : A ≃ B} (he : IsIso e) : IsIso e.symm := by
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · rw [← he.1 (e.symm u) (e.symm v), e.apply_symm_apply, e.apply_symm_apply]
  · apply e.injective; simp [he.2.1]
  · apply e.injective; simp [he.2.2.1]
  · apply e.injective; simp [he.2.2.2]

/-- The composition of two residuated semigroup isomorphisms is an isomorphism. -/
theorem IsIso.trans {e₁ : A ≃ B} {e₂ : B ≃ C} (he₁ : IsIso e₁) (he₂ : IsIso e₂) :
    IsIso (e₁.trans e₂) :=
  ⟨fun x y ↦ (he₂.1 _ _).trans (he₁.1 x y),
   fun x y ↦ by simp [he₁.2.1, he₂.2.1],
   fun x y ↦ by simp [he₁.2.2.1, he₂.2.2.1],
   fun x y ↦ by simp [he₁.2.2.2, he₂.2.2.2]⟩

end Morphisms

/-- The identity map on a partially ordered residuated semigroup is a homomorphism. -/
theorem isHom_id (A : Type*) [ResiduatedSemigroup A] : IsHom (id : A → A) :=
  ⟨monotone_id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The identity bijection on `A` is a residuated semigroup isomorphism. -/
theorem isIso_refl (A : Type*) [ResiduatedSemigroup A] : IsIso (Equiv.refl A) :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- A bundled isomorphism between partially ordered residuated semigroups `A` and `B`. -/
@[expose] def Iso (A B : Type*) [ResiduatedSemigroup A] [ResiduatedSemigroup B] : Type _ :=
  {e : A ≃ B // IsIso e}

namespace Iso

/-- Definitional expansion of `ResiduatedSemigroup.Iso`. -/
theorem iso_def (A B : Type*) [ResiduatedSemigroup A] [ResiduatedSemigroup B] :
    Iso A B = {e : A ≃ B // IsIso e} :=
  rfl

section Basic

variable {A B C : Type*} [ResiduatedSemigroup A] [ResiduatedSemigroup B] [ResiduatedSemigroup C]

/-- `EquivLike` instance on `ResiduatedSemigroup.Iso A B`. -/
instance instEquivLike : EquivLike (Iso A B) A B where
  coe e := e.val
  inv e := e.val.symm
  left_inv e := e.val.left_inv
  right_inv e := e.val.right_inv
  coe_injective' _ _ h _ := Subtype.ext (DFunLike.coe_injective h)

/-- Construct a bundled isomorphism from an equivalence `e : A ≃ B` and `IsIso e`. -/
@[expose] def mk (e : A ≃ B) (he : IsIso e) : Iso A B := ⟨e, he⟩

/-- Pointwise evaluation of `Iso.mk`. -/
@[simp]
theorem mk_apply (e : A ≃ B) (he : IsIso e) (x : A) : mk e he x = e x := rfl

/-- Two bundled isomorphisms are equal iff they agree on all elements. -/
@[ext]
theorem ext {e₁ e₂ : Iso A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Underlying bijection `A ≃ B` of a bundled isomorphism. -/
@[expose] def toEquiv (e : Iso A B) : A ≃ B := e.val

/-- Pointwise evaluation of `Iso.toEquiv`. -/
@[simp]
theorem toEquiv_apply (e : Iso A B) (x : A) : e.toEquiv x = e x := rfl

/-- Inverse bundled isomorphism `Iso B A`. -/
@[expose] def symm (e : Iso A B) : Iso B A := ⟨e.val.symm, e.property.symm⟩

/-- Applying `e.symm` after `e` yields the original element. -/
@[simp]
theorem symm_apply_apply (e : Iso A B) (x : A) : e.symm (e x) = x := e.val.symm_apply_apply x

/-- Applying `e` after `e.symm` yields the original element. -/
@[simp]
theorem apply_symm_apply (e : Iso A B) (y : B) : e (e.symm y) = y := e.val.apply_symm_apply y

/-- Composition of bundled residuated semigroup isomorphisms. -/
@[expose] def trans (e₁ : Iso A B) (e₂ : Iso B C) : Iso A C :=
    ⟨e₁.val.trans e₂.val, e₁.property.trans e₂.property⟩

/-- Pointwise evaluation of `Iso.trans`. -/
@[simp]
theorem trans_apply (e₁ : Iso A B) (e₂ : Iso B C) (x : A) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- A bundled isomorphism preserves and reflects `≤`. -/
@[simp]
theorem map_le_iff (e : Iso A B) {x y : A} : e x ≤ e y ↔ x ≤ y := e.property.1 x y

/-- A bundled isomorphism preserves and reflects `<`. -/
@[simp]
theorem map_lt_iff (e : Iso A B) {x y : A} : e x < e y ↔ x < y :=
  lt_iff_lt_of_le_iff_le' e.map_le_iff e.map_le_iff

/-- A bundled isomorphism preserves multiplication `*`. -/
@[simp]
theorem map_mul (e : Iso A B) (x y : A) : e (x * y) = e x * e y := e.property.2.1 x y

/-- A bundled isomorphism preserves left division `ldiv`. -/
@[simp]
theorem map_ldiv (e : Iso A B) (x y : A) : e (ldiv x y) = ldiv (e x) (e y) := e.property.2.2.1 x y

/-- A bundled isomorphism preserves right division `rdiv`. -/
@[simp]
theorem map_rdiv (e : Iso A B) (x y : A) : e (rdiv x y) = rdiv (e x) (e y) := e.property.2.2.2 x y

/-- Isomorphic residuated semigroups have equivalent finiteness. -/
theorem finite_iff (e : Iso A B) : Finite A ↔ Finite B := Equiv.finite_iff e.toEquiv

/-- Image of a subalgebra under a residuated semigroup isomorphism. -/
def mapSubalgebra (e : Iso A B) (S : Subalgebra A) : Subalgebra B where
  carrier := e '' (S : Set A)
  mul_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x * y, S.mul_mem hx hy, e.map_mul x y⟩
  ldiv_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨ldiv x y, S.ldiv_mem hx hy, e.map_ldiv x y⟩
  rdiv_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨rdiv x y, S.rdiv_mem hx hy, e.map_rdiv x y⟩

/-- Membership characterization for `Iso.mapSubalgebra`. -/
@[simp]
theorem mem_mapSubalgebra_iff (e : Iso A B) (S : Subalgebra A) (y : B) :
    y ∈ e.mapSubalgebra S ↔ ∃ x ∈ S, e x = y :=
  Iff.rfl

/-- Restriction of `e : Iso A B` to an isomorphism between `S` and `e.mapSubalgebra S`. -/
def subalgebraMapIso (e : Iso A B) (S : Subalgebra A) : Iso S (e.mapSubalgebra S) :=
  mk
    { toFun := fun (x : S) ↦ ⟨e x, ⟨x, x.property, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y, by
        rcases y.property with ⟨x, hx, hxy⟩; rw [← hxy, e.symm_apply_apply]; exact hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y) }
    ⟨fun _ _ ↦ e.map_le_iff,
     fun x y ↦ Subtype.ext (e.map_mul x y),
     fun x y ↦ Subtype.ext (e.map_ldiv x y),
     fun x y ↦ Subtype.ext (e.map_rdiv x y)⟩

variable (A) in
/-- Identity bundled isomorphism on `A`. -/
@[expose] def refl : Iso A A := mk (Equiv.refl A) (isIso_refl A)

/-- Pointwise evaluation of `Iso.refl`. -/
@[simp]
theorem refl_apply (x : A) : refl A x = x := rfl

variable (A) in
/-- Canonical isomorphism between `A` and its top subalgebra `Subalgebra.topSubalgebra A`. -/
@[expose] def isoTopSubalgebra : Iso A (Subalgebra.topSubalgebra A) :=
  mk
    { toFun := fun x ↦ ⟨x, Subalgebra.mem_topSubalgebra x⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (isIso_iff.mpr ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩)

/-- Pointwise evaluation of `Iso.isoTopSubalgebra`. -/
@[simp]
theorem isoTopSubalgebra_apply (x : A) :
    isoTopSubalgebra A x = ⟨x, Subalgebra.mem_topSubalgebra x⟩ :=
  rfl

/-- Pointwise evaluation of `(Iso.isoTopSubalgebra A).symm`. -/
@[simp]
theorem isoTopSubalgebra_symm_apply (x : Subalgebra.topSubalgebra A) :
    (isoTopSubalgebra A).symm x = x.val :=
  rfl

end Basic

end Iso

section UniverseLift

universe u v

/-- Universe-lifted partially ordered residuated semigroup structure on `ULift.{v} A`,
scoped to `ResiduatedSemigroup.ULift`. -/
scoped instance ULift.instResiduatedSemigroup {A : Type u}
    [ResiduatedSemigroup A] : ResiduatedSemigroup (ULift.{v} A) where
  mul x y := ⟨x.down * y.down⟩
  mul_assoc x y z := congrArg ULift.up (mul_assoc x.down y.down z.down)
  ldiv x y := ⟨ldiv x.down y.down⟩
  rdiv x y := ⟨rdiv x.down y.down⟩
  mul_le_iff_le_rdiv x y z := mul_le_iff_le_rdiv x.down y.down z.down
  mul_le_iff_le_ldiv x y z := mul_le_iff_le_ldiv x.down y.down z.down

open scoped ResiduatedSemigroup.ULift

/-- Order `≤` on `ULift.{v} A` agrees with `≤` on `A`. -/
theorem ulift_le_iff {A : Type u} [ResiduatedSemigroup A] {x y : ULift.{v} A} :
    x ≤ y ↔ x.down ≤ y.down :=
  Iff.rfl

/-- Multiplication in `ULift.{v} A` projects via `ULift.down` to multiplication in `A`. -/
@[simp]
theorem ulift_mul_down {A : Type u} [ResiduatedSemigroup A] (x y : ULift.{v} A) :
    (x * y).down = x.down * y.down :=
  rfl

/-- Left division in `ULift.{v} A` projects via `ULift.down` to left division in `A`. -/
@[simp]
theorem ulift_ldiv_down {A : Type u} [ResiduatedSemigroup A] (x y : ULift.{v} A) :
    (ldiv x y).down = ldiv x.down y.down :=
  rfl

/-- Right division in `ULift.{v} A` projects via `ULift.down` to right division in `A`. -/
@[simp]
theorem ulift_rdiv_down {A : Type u} [ResiduatedSemigroup A] (x y : ULift.{v} A) :
    (rdiv x y).down = rdiv x.down y.down :=
  rfl

end UniverseLift

section ConcreteWitness

/-- Existence of a nontrivial proper subalgebra of `ResiduatedLattice.IntRL` (the even integers)
isomorphic to `ResiduatedLattice.IntRL` via doubling $x \mapsto 2x$. -/
theorem exists_nontrivial_subalgebra_and_iso :
    ∃ (S : Subalgebra ResiduatedLattice.IntRL),
      Nontrivial S ∧ (⟨1⟩ : ResiduatedLattice.IntRL) ∉ S ∧
        Nonempty (Iso ResiduatedLattice.IntRL S) := by
  let S : Subalgebra ResiduatedLattice.IntRL :=
    { carrier := {x | ∃ k : ℤ, x.val = 2 * k}
      mul_mem' := by rintro x y ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a + b, by simp; omega⟩
      ldiv_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨-a + b, ?_⟩
        rw [ldiv_of_residuatedLattice, ResiduatedLattice.IntRL.val_ldiv]; omega
      rdiv_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨a - b, ?_⟩
        rw [rdiv_of_residuatedLattice, ResiduatedLattice.IntRL.val_rdiv]; omega }
  have hNontriv : Nontrivial S :=
    ⟨⟨⟨0⟩, ⟨0, rfl⟩⟩, ⟨⟨2⟩, ⟨1, rfl⟩⟩, fun h ↦ by
      have hv := congrArg (fun z : S ↦ (z : ResiduatedLattice.IntRL).val) h
      simp at hv⟩
  have hNotMem : (⟨1⟩ : ResiduatedLattice.IntRL) ∉ S := by rintro ⟨k, hk⟩; dsimp at hk; omega
  let e : ResiduatedLattice.IntRL ≃ S :=
    { toFun := fun x ↦ ⟨⟨2 * x.val⟩, ⟨x.val, rfl⟩⟩
      invFun := fun y ↦ ⟨y.val.val / 2⟩
      left_inv := fun x ↦ ResiduatedLattice.IntRL.ext (by dsimp; omega)
      right_inv := fun y ↦ Subtype.ext (ResiduatedLattice.IntRL.ext (by
        rcases y.property with ⟨k, hk⟩; dsimp; omega)) }
  have he : IsIso e :=
    ⟨fun x y ↦ by change 2 * x.val ≤ 2 * y.val ↔ x.val ≤ y.val; omega,
     fun x y ↦ Subtype.ext (ResiduatedLattice.IntRL.ext (by
       change 2 * (x.val + y.val) = 2 * x.val + 2 * y.val; omega)),
     fun x y ↦ Subtype.ext (ResiduatedLattice.IntRL.ext (by
       rw [ldiv_of_residuatedLattice, Subalgebra.coe_ldiv, ldiv_of_residuatedLattice]
       change 2 * (-x.val + y.val) = -(2 * x.val) + 2 * y.val; omega)),
     fun x y ↦ Subtype.ext (ResiduatedLattice.IntRL.ext (by
       rw [rdiv_of_residuatedLattice, Subalgebra.coe_rdiv, rdiv_of_residuatedLattice]
       change 2 * (x.val - y.val) = 2 * x.val - 2 * y.val; omega))⟩
  exact ⟨S, hNontriv, hNotMem, ⟨Iso.mk e he⟩⟩

end ConcreteWitness

end ResiduatedSemigroup
