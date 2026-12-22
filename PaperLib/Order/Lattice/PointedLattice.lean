module

public import Mathlib.Algebra.Notation.Prod
public import Mathlib.Order.Hom.Basic

/-!
# Pointed Lattices, Morphisms, Cones, and Primeness at the Unit

This module develops the order-algebraic theory of pointed lattices $\langle L; \sqcap, \sqcup, 1
\rangle$, their structure-preserving homomorphisms, embeddings, and isomorphisms, pointed-lattice
classes relative to the unit constant $1$ (integral, dually integral, conic, prime-pointed, and
irreducible-pointed), and the positive and negative cones $L_+ = \{x \in L \mid 1 \le x\}$ and
$L_- = \{x \in L \mid x \le 1\}$.

## Main declarations

- `PointedLattice`: typeclass for a lattice equipped with a distinguished constant `1`.
- `PointedLattice.IsHom`, `PointedLatticeHom`, `PointedLattice.IsEmbedding`,
  `PointedLatticeEmbedding`, `PointedLattice.IsIso`, `PointedLatticeIso`: pointed lattice
  homomorphisms, embeddings, and isomorphisms.
- `PointedLattice.IsIntegral`, `PointedLattice.IsDuallyIntegral`, `PointedLattice.IsConic`,
  `PointedLattice.IsPrime`, `PointedLattice.IsIrreducible`: pointed lattice classes at the unit `1`.
- `PointedLattice.IsConic.one_inf_sup_distrib`, `PointedLattice.IsConic.one_sup_inf_distrib`,
  `PointedLattice.isPrime_iff_isIrreducible_of_one_inf_sup`: conic distributivity at `1` and
  equivalence of prime-pointedness and irreducible-pointedness.
- `PointedLattice.PositiveCone`, `PointedLattice.NegativeCone`: positive and negative cones of a
  pointed lattice, with pointed sublattice embeddings and cone primeness characterizations.
-/

@[expose] public section

section PointedLatticeClass

/-- A pointed lattice is a lattice $\langle L; \sqcap, \sqcup \rangle$ equipped with a
distinguished constant `1`. -/
class PointedLattice (L : Type*) extends Lattice L, One L

namespace PointedLattice

/-- Every type equipped with `Lattice` and `One` carries a canonical `PointedLattice` instance. -/
instance instPointedLatticeOfLatticeOfOne (L : Type*) [Lattice L] [One L] : PointedLattice L where

end PointedLattice

end PointedLatticeClass

section PointedLatticeMorphisms

variable {L M : Type*} [Lattice L] [One L] [Lattice M] [One M]

namespace PointedLattice

/-- Predicate asserting that a map `f : L → M` between pointed lattices is a pointed lattice
homomorphism, preserving binary joins `⊔`, binary meets `⊓`, and the unit constant `1`. -/
def IsHom (f : L → M) : Prop :=
  (∀ x y : L, f (x ⊔ y) = f x ⊔ f y) ∧ (∀ x y : L, f (x ⊓ y) = f x ⊓ f y) ∧ f 1 = 1

/-- Definitional unfolding of `PointedLattice.IsHom`. -/
@[simp, grind =]
lemma isHom_iff {f : L → M} :
    IsHom f ↔
      (∀ x y : L, f (x ⊔ y) = f x ⊔ f y) ∧ (∀ x y : L, f (x ⊓ y) = f x ⊓ f y) ∧ f 1 = 1 :=
  Iff.rfl

/-- A pointed lattice homomorphism preserves binary joins. -/
lemma IsHom.map_sup {f : L → M} (hf : IsHom f) (x y : L) : f (x ⊔ y) = f x ⊔ f y := hf.1 x y

/-- A pointed lattice homomorphism preserves binary meets. -/
lemma IsHom.map_inf {f : L → M} (hf : IsHom f) (x y : L) : f (x ⊓ y) = f x ⊓ f y := hf.2.1 x y

/-- A pointed lattice homomorphism preserves the unit constant `1`. -/
lemma IsHom.map_one {f : L → M} (hf : IsHom f) : f 1 = 1 := hf.2.2

/-- Every pointed lattice homomorphism is monotone. -/
lemma IsHom.monotone {f : L → M} (hf : IsHom f) : Monotone f :=
  fun _ _ hxy ↦ inf_eq_left.mp (by rw [← hf.map_inf, inf_eq_left.mpr hxy])

/-- Predicate asserting that a map `f : L → M` between pointed lattices is a pointed lattice
embedding, i.e., an injective pointed lattice homomorphism. -/
def IsEmbedding (f : L → M) : Prop := IsHom f ∧ Function.Injective f

/-- Definitional unfolding of `PointedLattice.IsEmbedding`. -/
@[simp, grind =]
lemma isEmbedding_iff {f : L → M} : IsEmbedding f ↔ IsHom f ∧ Function.Injective f := Iff.rfl

/-- A pointed lattice embedding preserves and reflects the lattice order. -/
lemma IsEmbedding.map_le_map_iff {f : L → M} (hf : IsEmbedding f) {x y : L} : f x ≤ f y ↔ x ≤ y :=
  ⟨fun h ↦ inf_eq_left.mp (hf.2 (by rw [hf.1.map_inf, inf_eq_left.mpr h])),
   fun h ↦ hf.1.monotone h⟩

/-- Predicate asserting that an equivalence `e : L ≃ M` between pointed lattices is a pointed
lattice isomorphism. -/
def IsIso (e : L ≃ M) : Prop := IsHom e

/-- Definitional unfolding of `PointedLattice.IsIso`. -/
@[simp, grind =]
lemma isIso_iff {e : L ≃ M} : IsIso e ↔ IsHom e := Iff.rfl

/-- Every pointed lattice isomorphism is a pointed lattice embedding. -/
lemma IsIso.isEmbedding {e : L ≃ M} (he : IsIso e) : IsEmbedding e := ⟨he, e.injective⟩

/-- The inverse equivalence of a pointed lattice isomorphism is a pointed lattice isomorphism. -/
lemma IsIso.symm {e : L ≃ M} (he : IsIso e) : IsIso e.symm :=
  ⟨fun x y ↦ e.injective (by simp only [Equiv.apply_symm_apply, he.map_sup]),
   fun x y ↦ e.injective (by simp only [Equiv.apply_symm_apply, he.map_inf]),
   e.injective (by simp only [Equiv.apply_symm_apply, he.map_one])⟩

end PointedLattice

variable (L M) in
/-- Bundled pointed lattice homomorphisms from `L` to `M`. -/
def PointedLatticeHom : Type _ := {f : L → M // PointedLattice.IsHom f}

namespace PointedLatticeHom

variable (L M) in
/-- Definitional expansion of `PointedLatticeHom`. -/
lemma pointedLatticeHom_def :
    PointedLatticeHom L M = {f : L → M // PointedLattice.IsHom f} := rfl

/-- `FunLike` instance on `PointedLatticeHom L M`. -/
instance instFunLike : FunLike (PointedLatticeHom L M) L M where
  coe := Subtype.val
  coe_injective := Subtype.val_injective

/-- Construct a `PointedLatticeHom` from a function and a `PointedLattice.IsHom` proof. -/
def mk (f : L → M) (hf : PointedLattice.IsHom f) : PointedLatticeHom L M := ⟨f, hf⟩

/-- Pointwise evaluation of `PointedLatticeHom.mk`. -/
@[simp, grind =]
lemma mk_apply (f : L → M) (hf : PointedLattice.IsHom f) (x : L) : mk f hf x = f x := rfl

/-- Two pointed lattice homomorphisms are equal iff they agree on all elements. -/
@[ext]
lemma ext {f g : PointedLatticeHom L M} (h : ∀ x : L, f x = g x) : f = g := DFunLike.ext f g h

/-- Every bundled `PointedLatticeHom` satisfies `PointedLattice.IsHom`. -/
lemma isHom (f : PointedLatticeHom L M) : PointedLattice.IsHom f := f.property

/-- A bundled pointed lattice homomorphism preserves binary joins. -/
@[simp, grind =]
lemma map_sup (f : PointedLatticeHom L M) (x y : L) : f (x ⊔ y) = f x ⊔ f y := f.property.1 x y

/-- A bundled pointed lattice homomorphism preserves binary meets. -/
@[simp, grind =]
lemma map_inf (f : PointedLatticeHom L M) (x y : L) : f (x ⊓ y) = f x ⊓ f y := f.property.2.1 x y

/-- A bundled pointed lattice homomorphism preserves the unit constant `1`. -/
@[simp, grind =]
lemma map_one (f : PointedLatticeHom L M) : f 1 = 1 := f.property.2.2

/-- Every bundled pointed lattice homomorphism is monotone. -/
lemma monotone (f : PointedLatticeHom L M) : Monotone f := f.isHom.monotone

end PointedLatticeHom

variable (L M) in
/-- Bundled pointed lattice embeddings from `L` to `M`. -/
def PointedLatticeEmbedding : Type _ := {f : L → M // PointedLattice.IsEmbedding f}

namespace PointedLatticeEmbedding

variable (L M) in
/-- Definitional expansion of `PointedLatticeEmbedding`. -/
lemma pointedLatticeEmbedding_def :
    PointedLatticeEmbedding L M = {f : L → M // PointedLattice.IsEmbedding f} := rfl

/-- `FunLike` instance on `PointedLatticeEmbedding L M`. -/
instance instFunLike : FunLike (PointedLatticeEmbedding L M) L M where
  coe := Subtype.val
  coe_injective := Subtype.val_injective

/-- Construct a `PointedLatticeEmbedding` from a map and a `PointedLattice.IsEmbedding` proof. -/
def mk (f : L → M) (hf : PointedLattice.IsEmbedding f) : PointedLatticeEmbedding L M := ⟨f, hf⟩

/-- Pointwise evaluation of `PointedLatticeEmbedding.mk`. -/
@[simp, grind =]
lemma mk_apply (f : L → M) (hf : PointedLattice.IsEmbedding f) (x : L) :
    mk f hf x = f x := rfl

/-- Two pointed lattice embeddings are equal iff they agree on all elements. -/
@[ext]
lemma ext {f g : PointedLatticeEmbedding L M} (h : ∀ x : L, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every bundled `PointedLatticeEmbedding` satisfies `PointedLattice.IsEmbedding`. -/
lemma isEmbedding (f : PointedLatticeEmbedding L M) : PointedLattice.IsEmbedding f := f.property

/-- Every bundled pointed lattice embedding is injective. -/
lemma injective (f : PointedLatticeEmbedding L M) : Function.Injective f := f.property.2

/-- Underlying `PointedLatticeHom` of a `PointedLatticeEmbedding`. -/
def toHom (f : PointedLatticeEmbedding L M) : PointedLatticeHom L M := ⟨f.val, f.property.1⟩

/-- Pointwise evaluation of `PointedLatticeEmbedding.toHom`. -/
@[simp, grind =]
lemma toHom_apply (f : PointedLatticeEmbedding L M) (x : L) : f.toHom x = f x := rfl

/-- A bundled pointed lattice embedding preserves binary joins. -/
@[simp, grind =]
lemma map_sup (f : PointedLatticeEmbedding L M) (x y : L) : f (x ⊔ y) = f x ⊔ f y :=
    f.property.1.1 x y

/-- A bundled pointed lattice embedding preserves binary meets. -/
@[simp, grind =]
lemma map_inf (f : PointedLatticeEmbedding L M) (x y : L) : f (x ⊓ y) = f x ⊓ f y :=
    f.property.1.2.1 x y

/-- A bundled pointed lattice embedding preserves the unit constant `1`. -/
@[simp, grind =]
lemma map_one (f : PointedLatticeEmbedding L M) : f 1 = 1 := f.property.1.2.2

/-- A bundled pointed lattice embedding preserves and reflects the lattice order. -/
@[simp, grind =]
lemma map_le_map_iff (f : PointedLatticeEmbedding L M) {x y : L} : f x ≤ f y ↔ x ≤ y :=
  f.isEmbedding.map_le_map_iff

end PointedLatticeEmbedding

variable (L M) in
/-- Bundled pointed lattice isomorphisms between `L` and `M`. -/
def PointedLatticeIso : Type _ := {e : L ≃ M // PointedLattice.IsIso e}

namespace PointedLatticeIso

variable (L M) in
/-- Definitional expansion of `PointedLatticeIso`. -/
lemma pointedLatticeIso_def :
    PointedLatticeIso L M = {e : L ≃ M // PointedLattice.IsIso e} := rfl

/-- `FunLike` instance on `PointedLatticeIso L M`. -/
instance instFunLike : FunLike (PointedLatticeIso L M) L M where
  coe e := e.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- Construct a `PointedLatticeIso` from an `Equiv` and a `PointedLattice.IsIso` proof. -/
def mk (e : L ≃ M) (he : PointedLattice.IsIso e) : PointedLatticeIso L M := ⟨e, he⟩

/-- Pointwise evaluation of `PointedLatticeIso.mk`. -/
@[simp, grind =]
lemma mk_apply (e : L ≃ M) (he : PointedLattice.IsIso e) (x : L) : mk e he x = e x := rfl

/-- Two pointed lattice isomorphisms are equal iff they agree on all elements. -/
@[ext]
lemma ext {e₁ e₂ : PointedLatticeIso L M} (h : ∀ x : L, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying bijection `L ≃ M` of a `PointedLatticeIso`. -/
def toEquiv (e : PointedLatticeIso L M) : L ≃ M := e.val

/-- Pointwise evaluation of `PointedLatticeIso.toEquiv`. -/
@[simp, grind =]
lemma toEquiv_apply (e : PointedLatticeIso L M) (x : L) : e.toEquiv x = e x := rfl

/-- Every bundled pointed lattice isomorphism is bijective. -/
lemma bijective (e : PointedLatticeIso L M) : Function.Bijective e := e.val.bijective

/-- Every bundled pointed lattice isomorphism is injective. -/
lemma injective (e : PointedLatticeIso L M) : Function.Injective e := e.val.injective

/-- Every bundled pointed lattice isomorphism is surjective. -/
lemma surjective (e : PointedLatticeIso L M) : Function.Surjective e := e.val.surjective

/-- Inverse pointed lattice isomorphism `M → L`. -/
def symm (e : PointedLatticeIso L M) : PointedLatticeIso M L := ⟨e.val.symm, e.property.symm⟩

/-- Taking the inverse of a pointed lattice isomorphism twice yields the original isomorphism. -/
@[simp, grind =]
lemma symm_symm (e : PointedLatticeIso L M) : e.symm.symm = e := rfl

/-- Applying a pointed lattice isomorphism after its inverse is the identity. -/
@[simp, grind =]
lemma apply_symm_apply (e : PointedLatticeIso L M) (y : M) : e (e.symm y) = y :=
  e.val.apply_symm_apply y

/-- Applying the inverse of a pointed lattice isomorphism after it is the identity. -/
@[simp, grind =]
lemma symm_apply_apply (e : PointedLatticeIso L M) (x : L) : e.symm (e x) = x :=
  e.val.symm_apply_apply x

/-- Underlying `PointedLatticeEmbedding` of a `PointedLatticeIso`. -/
def toEmbedding (e : PointedLatticeIso L M) : PointedLatticeEmbedding L M :=
  ⟨e.val, e.property.isEmbedding⟩

/-- Pointwise evaluation of `PointedLatticeIso.toEmbedding`. -/
@[simp, grind =]
lemma toEmbedding_apply (e : PointedLatticeIso L M) (x : L) : e.toEmbedding x = e x := rfl

/-- A bundled pointed lattice isomorphism preserves binary joins. -/
@[simp, grind =]
lemma map_sup (e : PointedLatticeIso L M) (x y : L) : e (x ⊔ y) = e x ⊔ e y := e.property.1 x y

/-- A bundled pointed lattice isomorphism preserves binary meets. -/
@[simp, grind =]
lemma map_inf (e : PointedLatticeIso L M) (x y : L) : e (x ⊓ y) = e x ⊓ e y := e.property.2.1 x y

/-- A bundled pointed lattice isomorphism preserves the unit constant `1`. -/
@[simp, grind =]
lemma map_one (e : PointedLatticeIso L M) : e 1 = 1 := e.property.2.2

/-- A bundled pointed lattice isomorphism preserves and reflects the lattice order. -/
@[simp, grind =]
lemma map_le_map_iff (e : PointedLatticeIso L M) {x y : L} : e x ≤ e y ↔ x ≤ y :=
  e.toEmbedding.map_le_map_iff

/-- Underlying `OrderIso` `L ≃o M` of a `PointedLatticeIso`. -/
def toOrderIso (e : PointedLatticeIso L M) : L ≃o M where
  toEquiv := e.val
  map_rel_iff' := e.map_le_map_iff

/-- Pointwise evaluation of `PointedLatticeIso.toOrderIso`. -/
@[simp, grind =]
lemma toOrderIso_apply (e : PointedLatticeIso L M) (x : L) : e.toOrderIso x = e x := rfl

/-- Pointwise evaluation of the inverse of `PointedLatticeIso.toOrderIso`. -/
@[simp, grind =]
lemma toOrderIso_symm_apply (e : PointedLatticeIso L M) (y : M) :
    e.toOrderIso.symm y = e.symm y := rfl

end PointedLatticeIso

end PointedLatticeMorphisms

section PointedLatticeIdentity

variable (L : Type*) [Lattice L] [One L]

namespace PointedLattice

/-- The identity map on a pointed lattice is a pointed lattice homomorphism. -/
lemma isHom_id : IsHom (id : L → L) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

/-- The identity map on a pointed lattice is a pointed lattice embedding. -/
lemma isEmbedding_id : IsEmbedding (id : L → L) := ⟨isHom_id L, Function.injective_id⟩

/-- The identity equivalence on a pointed lattice is a pointed lattice isomorphism. -/
lemma isIso_refl : IsIso (Equiv.refl L) := isHom_id L

end PointedLattice

/-- Identity pointed lattice homomorphism on `L`. -/
def PointedLatticeHom.id : PointedLatticeHom L L := ⟨_root_.id, PointedLattice.isHom_id L⟩

/-- Pointwise evaluation of `PointedLatticeHom.id`. -/
@[simp, grind =]
lemma PointedLatticeHom.id_apply (x : L) : PointedLatticeHom.id L x = x := rfl

/-- Identity pointed lattice embedding on `L`. -/
def PointedLatticeEmbedding.refl : PointedLatticeEmbedding L L :=
  ⟨_root_.id, PointedLattice.isEmbedding_id L⟩

/-- Pointwise evaluation of `PointedLatticeEmbedding.refl`. -/
@[simp, grind =]
lemma PointedLatticeEmbedding.refl_apply (x : L) : PointedLatticeEmbedding.refl L x = x := rfl

/-- Identity pointed lattice isomorphism on `L`. -/
def PointedLatticeIso.refl : PointedLatticeIso L L :=
  ⟨Equiv.refl L, PointedLattice.isIso_refl L⟩

/-- Pointwise evaluation of `PointedLatticeIso.refl`. -/
@[simp, grind =]
lemma PointedLatticeIso.refl_apply (x : L) : PointedLatticeIso.refl L x = x := rfl

end PointedLatticeIdentity

section PointedLatticeComposition

variable {L M N : Type*} [Lattice L] [One L] [Lattice M] [One M] [Lattice N] [One N]

/-- The composition of two pointed lattice homomorphisms is a pointed lattice homomorphism. -/
lemma PointedLattice.IsHom.comp {g : M → N} {f : L → M}
    (hg : PointedLattice.IsHom g) (hf : PointedLattice.IsHom f) :
    PointedLattice.IsHom (g ∘ f) :=
  ⟨fun x y ↦ by simp only [Function.comp_apply, hf.map_sup, hg.map_sup],
   fun x y ↦ by simp only [Function.comp_apply, hf.map_inf, hg.map_inf],
   by simp only [Function.comp_apply, hf.map_one, hg.map_one]⟩

/-- Composition of pointed lattice homomorphisms. -/
def PointedLatticeHom.comp (g : PointedLatticeHom M N) (f : PointedLatticeHom L M) :
    PointedLatticeHom L N :=
  ⟨g ∘ f, g.isHom.comp f.isHom⟩

/-- Pointwise evaluation of `PointedLatticeHom.comp`. -/
@[simp, grind =]
lemma PointedLatticeHom.comp_apply (g : PointedLatticeHom M N) (f : PointedLatticeHom L M)
    (x : L) : g.comp f x = g (f x) := rfl

/-- Composition of pointed lattice embeddings. -/
def PointedLatticeEmbedding.trans (f : PointedLatticeEmbedding L M)
    (g : PointedLatticeEmbedding M N) : PointedLatticeEmbedding L N :=
  ⟨g ∘ f, g.isEmbedding.1.comp f.isEmbedding.1, g.injective.comp f.injective⟩

/-- Pointwise evaluation of `PointedLatticeEmbedding.trans`. -/
@[simp, grind =]
lemma PointedLatticeEmbedding.trans_apply (f : PointedLatticeEmbedding L M)
    (g : PointedLatticeEmbedding M N) (x : L) : f.trans g x = g (f x) := rfl

/-- Composition of pointed lattice isomorphisms. -/
def PointedLatticeIso.trans (e₁ : PointedLatticeIso L M) (e₂ : PointedLatticeIso M N) :
    PointedLatticeIso L N :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, e₂.property.comp e₁.property⟩

/-- Pointwise evaluation of `PointedLatticeIso.trans`. -/
@[simp, grind =]
lemma PointedLatticeIso.trans_apply (e₁ : PointedLatticeIso L M) (e₂ : PointedLatticeIso M N)
    (x : L) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

end PointedLatticeComposition

section PointedClassesAndCones

namespace PointedLattice

variable (L : Type*) [Lattice L] [One L]

/-- A pointed lattice `L` is integral (unital) if `1` is its greatest element (`∀ x, x ≤ 1`). -/
def IsIntegral : Prop := ∀ x : L, x ≤ 1

/-- A pointed lattice `L` is dually integral if `1` is its least element (`∀ x, 1 ≤ x`). -/
def IsDuallyIntegral : Prop := ∀ x : L, 1 ≤ x

/-- A pointed lattice `L` is conic if every element is comparable with `1` (`x ≤ 1 ∨ 1 ≤ x`). -/
def IsConic : Prop := ∀ x : L, x ≤ 1 ∨ 1 ≤ x

/-- A pointed lattice `L` is prime-pointed if its unit `1` is join-prime
(`∀ x y, 1 ≤ x ⊔ y → 1 ≤ x ∨ 1 ≤ y`). -/
def IsPrime : Prop := ∀ x y : L, 1 ≤ x ⊔ y → 1 ≤ x ∨ 1 ≤ y

/-- A pointed lattice `L` is irreducible-pointed if its unit `1` is join-irreducible
(`∀ x y, x ⊔ y = 1 → x = 1 ∨ y = 1`). -/
def IsIrreducible : Prop := ∀ x y : L, x ⊔ y = 1 → x = 1 ∨ y = 1

variable {L}

/-- Definitional unfolding of `PointedLattice.IsIntegral`. -/
@[simp, grind =]
lemma isIntegral_iff : IsIntegral L ↔ ∀ x : L, x ≤ 1 := Iff.rfl

/-- Definitional unfolding of `PointedLattice.IsDuallyIntegral`. -/
@[simp, grind =]
lemma isDuallyIntegral_iff : IsDuallyIntegral L ↔ ∀ x : L, 1 ≤ x := Iff.rfl

/-- Definitional unfolding of `PointedLattice.IsConic`. -/
@[simp, grind =]
lemma isConic_iff : IsConic L ↔ ∀ x : L, x ≤ 1 ∨ 1 ≤ x := Iff.rfl

/-- Definitional unfolding of `PointedLattice.IsPrime`. -/
@[simp, grind =]
lemma isPrime_iff : IsPrime L ↔ ∀ x y : L, 1 ≤ x ⊔ y → 1 ≤ x ∨ 1 ≤ y := Iff.rfl

/-- Definitional unfolding of `PointedLattice.IsIrreducible`. -/
@[simp, grind =]
lemma isIrreducible_iff : IsIrreducible L ↔ ∀ x y : L, x ⊔ y = 1 → x = 1 ∨ y = 1 := Iff.rfl

/-- Every integral pointed lattice is conic. -/
lemma IsIntegral.isConic (h : IsIntegral L) : IsConic L := fun x ↦ Or.inl (h x)

/-- Every dually integral pointed lattice is conic. -/
lemma IsDuallyIntegral.isConic (h : IsDuallyIntegral L) : IsConic L := fun x ↦ Or.inr (h x)

/-- Every prime-pointed lattice is irreducible-pointed. -/
lemma IsPrime.isIrreducible (h : IsPrime L) : IsIrreducible L :=
  fun x y hxy ↦ (h x y hxy.symm.le).imp (le_antisymm (hxy ▸ le_sup_left))
    (le_antisymm (hxy ▸ le_sup_right))

/-- In a conic pointed lattice, `1` distributes over binary joins:
`1 ⊓ (x ⊔ y) = (1 ⊓ x) ⊔ (1 ⊓ y)`. -/
theorem IsConic.one_inf_sup_distrib (h : IsConic L) (x y : L) :
    (1 : L) ⊓ (x ⊔ y) = (1 ⊓ x) ⊔ (1 ⊓ y) := by
  rcases h x with hx | hx <;> rcases h y with hy | hy
  · rw [inf_of_le_right (sup_le hx hy), inf_of_le_right hx, inf_of_le_right hy]
  · rw [inf_of_le_left (le_trans hy le_sup_right), inf_of_le_right hx, inf_of_le_left hy,
      sup_eq_right.mpr hx]
  · rw [inf_of_le_left (le_trans hx le_sup_left), inf_of_le_left hx, inf_of_le_right hy,
      sup_eq_left.mpr hy]
  · rw [inf_of_le_left (le_trans hx le_sup_left), inf_of_le_left hx, inf_of_le_left hy, sup_idem]

/-- In a conic pointed lattice, `1` distributes over binary meets:
`1 ⊔ (x ⊓ y) = (1 ⊔ x) ⊓ (1 ⊔ y)`. -/
theorem IsConic.one_sup_inf_distrib (h : IsConic L) (x y : L) :
    (1 : L) ⊔ (x ⊓ y) = (1 ⊔ x) ⊓ (1 ⊔ y) := by
  rcases h x with hx | hx <;> rcases h y with hy | hy
  · rw [sup_of_le_left (le_trans inf_le_left hx), sup_of_le_left hx, sup_of_le_left hy, inf_idem]
  · rw [sup_of_le_left (le_trans inf_le_left hx), sup_of_le_left hx, sup_of_le_right hy,
      inf_eq_left.mpr hy]
  · rw [sup_of_le_left (le_trans inf_le_right hy), sup_of_le_right hx, sup_of_le_left hy,
      inf_eq_right.mpr hx]
  · rw [sup_of_le_right (le_inf hx hy), sup_of_le_right hx, sup_of_le_right hy]

/-- If `1 ⊓ (x ⊔ y) = (1 ⊓ x) ⊔ (1 ⊓ y)` holds in `L`, then `L` is prime-pointed if and only if
`L` is irreducible-pointed. -/
theorem isPrime_iff_isIrreducible_of_one_inf_sup
    (hdist : ∀ x y : L, (1 : L) ⊓ (x ⊔ y) = (1 ⊓ x) ⊔ (1 ⊓ y)) :
    IsPrime L ↔ IsIrreducible L := by
  refine ⟨IsPrime.isIrreducible, fun hirr x y hle ↦ ?_⟩
  have h1 : (1 ⊓ x) ⊔ (1 ⊓ y) = 1 := by rw [← hdist, inf_eq_left.mpr hle]
  exact (hirr (1 ⊓ x) (1 ⊓ y) h1).imp inf_eq_left.mp inf_eq_left.mp

/-- In a conic pointed lattice, `1` is join-prime if and only if `1` is join-irreducible. -/
theorem IsConic.isPrime_iff_isIrreducible (h : IsConic L) : IsPrime L ↔ IsIrreducible L :=
  isPrime_iff_isIrreducible_of_one_inf_sup h.one_inf_sup_distrib

/-- In an integral pointed lattice, `1` is join-prime if and only if `1` is join-irreducible. -/
theorem IsIntegral.isPrime_iff_isIrreducible (h : IsIntegral L) : IsPrime L ↔ IsIrreducible L :=
  h.isConic.isPrime_iff_isIrreducible

variable (L) in
/-- The positive cone $L_+ = \{x \in L \mid 1 \le x\}$ of a pointed lattice `L`. -/
def PositiveCone : Type _ := {x : L // (1 : L) ≤ x}

namespace PositiveCone

variable (L) in
/-- Definitional expansion of `PointedLattice.PositiveCone`. -/
lemma positiveCone_def : PositiveCone L = {x : L // (1 : L) ≤ x} := rfl

/-- Lattice structure on `PositiveCone L` inherited from `L`. -/
instance instLattice : Lattice (PositiveCone L) where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl a := le_refl a.val
  le_trans a b c := le_trans (a := a.val) (b := b.val) (c := c.val)
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := a.val) (b := b.val)
  le_antisymm _ _ hab hba := Subtype.ext (le_antisymm hab hba)
  sup a b := ⟨a.val ⊔ b.val, le_trans a.property le_sup_left⟩
  inf a b := ⟨a.val ⊓ b.val, le_inf a.property b.property⟩
  le_sup_left a b := @le_sup_left L _ a.val b.val
  le_sup_right a b := @le_sup_right L _ a.val b.val
  sup_le a b c := @sup_le L _ a.val b.val c.val
  inf_le_left a b := @inf_le_left L _ a.val b.val
  inf_le_right a b := @inf_le_right L _ a.val b.val
  le_inf a b c := @le_inf L _ a.val b.val c.val

/-- Distinguished unit constant `1` on `PositiveCone L`. -/
instance instOne : One (PositiveCone L) := ⟨⟨1, le_rfl⟩⟩

/-- Two elements of `PositiveCone L` are equal iff their underlying elements in `L` coincide. -/
@[ext]
lemma ext {a b : PositiveCone L} (h : a.val = b.val) : a = b := Subtype.ext h

/-- The underlying value of `1 : PositiveCone L` is `1 : L`. -/
@[simp, grind =]
lemma val_one : (1 : PositiveCone L).val = 1 := rfl

/-- The underlying value of a join in `PositiveCone L` is the join in `L`. -/
@[simp, grind =]
lemma val_sup (a b : PositiveCone L) : (a ⊔ b).val = a.val ⊔ b.val := rfl

/-- The underlying value of a meet in `PositiveCone L` is the meet in `L`. -/
@[simp, grind =]
lemma val_inf (a b : PositiveCone L) : (a ⊓ b).val = a.val ⊓ b.val := rfl

/-- Order comparison on `PositiveCone L` agrees with the order on `L`. -/
@[grind =]
lemma mk_le_mk {x y : L} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (⟨x, hx⟩ : PositiveCone L) ≤ ⟨y, hy⟩ ↔ x ≤ y := Iff.rfl

variable (L) in
/-- Canonical pointed lattice embedding of `PositiveCone L` into `L`. -/
def subtypeEmbedding : PointedLatticeEmbedding (PositiveCone L) L :=
  ⟨Subtype.val, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩, Subtype.val_injective⟩

/-- Pointwise evaluation of `PositiveCone.subtypeEmbedding`. -/
@[simp, grind =]
lemma subtypeEmbedding_apply (a : PositiveCone L) : subtypeEmbedding L a = a.val := rfl

/-- The positive cone of any pointed lattice is dually integral. -/
theorem isDuallyIntegral : IsDuallyIntegral (PositiveCone L) := fun x ↦ x.property

/-- The positive cone of any pointed lattice is prime-pointed. -/
theorem isPrime : IsPrime (PositiveCone L) := fun x _ _ ↦ Or.inl (isDuallyIntegral x)

end PositiveCone

variable (L) in
/-- The negative cone $L_- = \{x \in L \mid x \le 1\}$ of a pointed lattice `L`. -/
def NegativeCone : Type _ := {x : L // x ≤ (1 : L)}

namespace NegativeCone

variable (L) in
/-- Definitional expansion of `PointedLattice.NegativeCone`. -/
lemma negativeCone_def : NegativeCone L = {x : L // x ≤ (1 : L)} := rfl

/-- Lattice structure on `NegativeCone L` inherited from `L`. -/
instance instLattice : Lattice (NegativeCone L) where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl a := le_refl a.val
  le_trans a b c := le_trans (a := a.val) (b := b.val) (c := c.val)
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := a.val) (b := b.val)
  le_antisymm _ _ hab hba := Subtype.ext (le_antisymm hab hba)
  sup a b := ⟨a.val ⊔ b.val, sup_le a.property b.property⟩
  inf a b := ⟨a.val ⊓ b.val, le_trans inf_le_left a.property⟩
  le_sup_left a b := @le_sup_left L _ a.val b.val
  le_sup_right a b := @le_sup_right L _ a.val b.val
  sup_le a b c := @sup_le L _ a.val b.val c.val
  inf_le_left a b := @inf_le_left L _ a.val b.val
  inf_le_right a b := @inf_le_right L _ a.val b.val
  le_inf a b c := @le_inf L _ a.val b.val c.val

/-- Distinguished unit constant `1` on `NegativeCone L`. -/
instance instOne : One (NegativeCone L) := ⟨⟨1, le_rfl⟩⟩

/-- Two elements of `NegativeCone L` are equal iff their underlying elements in `L` coincide. -/
@[ext]
lemma ext {a b : NegativeCone L} (h : a.val = b.val) : a = b := Subtype.ext h

/-- The underlying value of `1 : NegativeCone L` is `1 : L`. -/
@[simp, grind =]
lemma val_one : (1 : NegativeCone L).val = 1 := rfl

/-- The underlying value of a join in `NegativeCone L` is the join in `L`. -/
@[simp, grind =]
lemma val_sup (a b : NegativeCone L) : (a ⊔ b).val = a.val ⊔ b.val := rfl

/-- The underlying value of a meet in `NegativeCone L` is the meet in `L`. -/
@[simp, grind =]
lemma val_inf (a b : NegativeCone L) : (a ⊓ b).val = a.val ⊓ b.val := rfl

/-- Order comparison on `NegativeCone L` agrees with the order on `L`. -/
@[grind =]
lemma mk_le_mk {x y : L} (hx : x ≤ 1) (hy : y ≤ 1) :
    (⟨x, hx⟩ : NegativeCone L) ≤ ⟨y, hy⟩ ↔ x ≤ y := Iff.rfl

variable (L) in
/-- Canonical pointed lattice embedding of `NegativeCone L` into `L`. -/
def subtypeEmbedding : PointedLatticeEmbedding (NegativeCone L) L :=
  ⟨Subtype.val, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩, Subtype.val_injective⟩

/-- Pointwise evaluation of `NegativeCone.subtypeEmbedding`. -/
@[simp, grind =]
lemma subtypeEmbedding_apply (a : NegativeCone L) : subtypeEmbedding L a = a.val := rfl

/-- The negative cone of any pointed lattice is integral. -/
theorem isIntegral : IsIntegral (NegativeCone L) := fun x ↦ x.property

/-- A pointed lattice `L` is irreducible-pointed if and only if its negative cone `NegativeCone L`
is irreducible-pointed. -/
theorem isIrreducible_iff : IsIrreducible (NegativeCone L) ↔ IsIrreducible L :=
  ⟨fun h x y hxy ↦ (h ⟨x, hxy ▸ le_sup_left⟩ ⟨y, hxy ▸ le_sup_right⟩ (Subtype.ext hxy)).imp
     (congrArg Subtype.val) (congrArg Subtype.val),
   fun h x y hxy ↦ (h x.val y.val (congrArg Subtype.val hxy)).imp Subtype.ext Subtype.ext⟩

/-- The negative cone `NegativeCone L` is prime-pointed if and only if `L` is
irreducible-pointed. -/
theorem isPrime_iff_isIrreducible_base : IsPrime (NegativeCone L) ↔ IsIrreducible L :=
  isIntegral.isPrime_iff_isIrreducible.trans isIrreducible_iff

end NegativeCone

end PointedLattice

end PointedClassesAndCones

section PointedLatticeIsoTransfer

variable {L M : Type*} [Lattice L] [One L] [Lattice M] [One M]

/-- Integrality is preserved and reflected by pointed lattice isomorphisms. -/
lemma PointedLatticeIso.isIntegral_iff (e : PointedLatticeIso L M) :
    PointedLattice.IsIntegral L ↔ PointedLattice.IsIntegral M :=
  ⟨fun h y ↦ by rw [← e.apply_symm_apply y, ← e.map_one, e.map_le_map_iff]; exact h (e.symm y),
   fun h x ↦ by rw [← e.map_le_map_iff, e.map_one]; exact h (e x)⟩

/-- Dual integrality is preserved and reflected by pointed lattice isomorphisms. -/
lemma PointedLatticeIso.isDuallyIntegral_iff (e : PointedLatticeIso L M) :
    PointedLattice.IsDuallyIntegral L ↔ PointedLattice.IsDuallyIntegral M :=
  ⟨fun h y ↦ by rw [← e.apply_symm_apply y, ← e.map_one, e.map_le_map_iff]; exact h (e.symm y),
   fun h x ↦ by rw [← e.map_le_map_iff, e.map_one]; exact h (e x)⟩

/-- Conicity is preserved and reflected by pointed lattice isomorphisms. -/
lemma PointedLatticeIso.isConic_iff (e : PointedLatticeIso L M) :
    PointedLattice.IsConic L ↔ PointedLattice.IsConic M :=
  ⟨fun h y ↦ (h (e.symm y)).imp
     (fun hy ↦ by rw [← e.apply_symm_apply y, ← e.map_one, e.map_le_map_iff]; exact hy)
     (fun hy ↦ by rw [← e.apply_symm_apply y, ← e.map_one, e.map_le_map_iff]; exact hy),
   fun h x ↦ (h (e x)).imp
     (fun hx ↦ by rw [← e.map_le_map_iff, e.map_one]; exact hx)
     (fun hx ↦ by rw [← e.map_le_map_iff, e.map_one]; exact hx)⟩

/-- Prime-pointedness is preserved and reflected by pointed lattice isomorphisms. -/
lemma PointedLatticeIso.isPrime_iff (e : PointedLatticeIso L M) :
    PointedLattice.IsPrime L ↔ PointedLattice.IsPrime M :=
  ⟨fun h x y hxy ↦ (h (e.symm x) (e.symm y) (by
       rw [← e.map_le_map_iff, e.map_one, e.map_sup, e.apply_symm_apply, e.apply_symm_apply]
       exact hxy)).imp
     (fun hx ↦ by rw [← e.apply_symm_apply x, ← e.map_one, e.map_le_map_iff]; exact hx)
     (fun hy ↦ by rw [← e.apply_symm_apply y, ← e.map_one, e.map_le_map_iff]; exact hy),
   fun h x y hxy ↦ (h (e x) (e y) (by
       rw [← e.map_sup, ← e.map_one, e.map_le_map_iff]; exact hxy)).imp
     (fun hx ↦ by rw [← e.map_le_map_iff, e.map_one]; exact hx)
     (fun hy ↦ by rw [← e.map_le_map_iff, e.map_one]; exact hy)⟩

/-- Irreducible-pointedness is preserved and reflected by pointed lattice isomorphisms. -/
lemma PointedLatticeIso.isIrreducible_iff (e : PointedLatticeIso L M) :
    PointedLattice.IsIrreducible L ↔ PointedLattice.IsIrreducible M :=
  ⟨fun h x y hxy ↦ (h (e.symm x) (e.symm y) (e.injective (by
       rw [e.map_sup, e.apply_symm_apply, e.apply_symm_apply, e.map_one, hxy]))).imp
     (fun hx ↦ by rw [← e.apply_symm_apply x, hx, e.map_one])
     (fun hy ↦ by rw [← e.apply_symm_apply y, hy, e.map_one]),
   fun h x y hxy ↦ (h (e x) (e y) (by rw [← e.map_sup, hxy, e.map_one])).imp
     (fun hx ↦ e.injective (hx.trans e.map_one.symm))
     (fun hy ↦ e.injective (hy.trans e.map_one.symm))⟩

end PointedLatticeIsoTransfer

section PointedLatticeWitnesses

namespace PointedLattice

namespace PositiveCone

/-- `PositiveCone ℤ` is nontrivial, witnessed by $1 \ne 2$. -/
scoped instance instNontrivialInt : Nontrivial (PositiveCone ℤ) :=
  ⟨⟨1, le_rfl⟩, ⟨2, by decide⟩, fun h ↦ absurd (congrArg Subtype.val h) (by decide)⟩

end PositiveCone

namespace NegativeCone

/-- `NegativeCone ℤ` is nontrivial, witnessed by $0 \ne 1$. -/
scoped instance instNontrivialInt : Nontrivial (NegativeCone ℤ) :=
  ⟨⟨0, by decide⟩, ⟨1, le_rfl⟩, fun h ↦ absurd (congrArg Subtype.val h) (by decide)⟩

end NegativeCone

/-- Non-tautology witness: the constant-$0$ map on $\mathbb{Z}$ fails `PointedLattice.IsHom`. -/
lemma not_isHom_const_zero_int : ¬ IsHom (fun _ : ℤ ↦ (0 : ℤ)) :=
  fun h ↦ absurd h.map_one (by decide)

/-- Non-tautology witness: the constant-$1$ map on $\mathbb{Z}$ fails
`PointedLattice.IsEmbedding`. -/
lemma not_isEmbedding_const_one_int : ¬ IsEmbedding (fun _ : ℤ ↦ (1 : ℤ)) :=
  fun h ↦ absurd (@h.2 0 1 rfl) (by decide)

/-- Unit-shift equivalence $x \mapsto x + 1$ on $\mathbb{Z}$. -/
def addOneEquivInt : ℤ ≃ ℤ where
  toFun x := x + 1
  invFun x := x - 1
  left_inv x := Int.add_sub_cancel x 1
  right_inv x := Int.sub_add_cancel x 1

/-- Pointwise evaluation of `addOneEquivInt`. -/
@[simp, grind =]
lemma addOneEquivInt_apply (x : ℤ) : addOneEquivInt x = x + 1 := rfl

/-- Pointwise evaluation of the inverse of `addOneEquivInt`. -/
@[simp, grind =]
lemma addOneEquivInt_symm_apply (x : ℤ) : addOneEquivInt.symm x = x - 1 := rfl

/-- Non-tautology witness: the unit shift $x \mapsto x + 1$ on $\mathbb{Z}$ fails
`PointedLattice.IsIso`. -/
lemma not_isIso_addOneEquivInt : ¬ IsIso addOneEquivInt :=
  fun h ↦ absurd (h.map_one.symm.trans (addOneEquivInt_apply 1)) (by decide)

/-- The linearly ordered pointed lattice $\mathbb{Z}$ is conic. -/
lemma isConic_int : IsConic ℤ := fun x ↦ le_total x 1

/-- The linearly ordered pointed lattice $\mathbb{Z}$ is prime-pointed. -/
lemma isPrime_int : IsPrime ℤ := fun x y h ↦ by
  rcases le_total x y with hxy | hyx
  · exact Or.inr ((sup_of_le_right hxy) ▸ h)
  · exact Or.inl ((sup_of_le_left hyx) ▸ h)

/-- The linearly ordered pointed lattice $\mathbb{Z}$ is irreducible-pointed. -/
lemma isIrreducible_int : IsIrreducible ℤ := isPrime_int.isIrreducible

/-- Non-tautology witness: $\mathbb{Z}$ is not integral, since $2 \not\le 1$. -/
lemma not_isIntegral_int : ¬ IsIntegral ℤ := fun h ↦ absurd (h 2) (by decide)

/-- Non-tautology witness: $\mathbb{Z}$ is not dually integral, since $1 \not\le 0$. -/
lemma not_isDuallyIntegral_int : ¬ IsDuallyIntegral ℤ := fun h ↦ absurd (h 0) (by decide)

/-- Non-tautology witness: $\mathbb{Z} \times \mathbb{Z}$ is not conic, witnessed by $(2, 0)$. -/
lemma not_isConic_int_prod : ¬ IsConic (ℤ × ℤ) := fun h ↦ by
  rcases h (2, 0) with hle | hge
  · exact absurd hle.1 (by decide)
  · exact absurd hge.2 (by decide)

/-- Non-tautology witness: $\mathbb{Z} \times \mathbb{Z}$ is not irreducible-pointed, witnessed by
$(1, 0) \sqcup (0, 1) = (1, 1)$. -/
lemma not_isIrreducible_int_prod : ¬ IsIrreducible (ℤ × ℤ) := fun h ↦ by
  rcases h (1, 0) (0, 1) (Prod.ext (by decide) (by decide)) with h1 | h2
  · exact absurd (congrArg Prod.snd h1) (by decide)
  · exact absurd (congrArg Prod.fst h2) (by decide)

/-- Non-tautology witness: $\mathbb{Z} \times \mathbb{Z}$ is not prime-pointed. -/
lemma not_isPrime_int_prod : ¬ IsPrime (ℤ × ℤ) :=
  fun h ↦ not_isIrreducible_int_prod h.isIrreducible

end PointedLattice

end PointedLatticeWitnesses
