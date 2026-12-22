module

public import PaperLib.Logic.NonClassical.OrthomodularLattice

/-!
# Ortholattice Morphisms, Sasaki Word Orbits, and Hilbert Subspace Projections

Morphisms of ortholattices preserve the bounded lattice operations together with
orthocomplementation, and consequently preserve all derived quantum-logical operations including
compatibility (`Ortholattice.Commutes`), the Sasaki projection (`Ortholattice.sasakiProj`), the
Sasaki hook (`Ortholattice.sasakiHook`), iterated right-to-left Sasaki words
(`Ortholattice.sasakiWord`), and Sasaki word orbits (`Ortholattice.sasakiOrbit`).

In any complementation-based orthomodular lattice (`ComplOrthomodularLattice`), the Sasaki
projection `Ortholattice.sasakiProj b` is left adjoint to `Ortholattice.sasakiHook b`, hence
preserves all existing suprema (`IsLUB`), fixes elements below `b`, satisfies the complement-join
law `bᶜ ⊔ sasakiProj b x = bᶜ ⊔ x`, and detects compatibility `Commutes c s ↔ sasakiProj s c ≤ c`.
On the closed subspace lattice `ClosedSubmodule 𝕜 E` of a finite-dimensional inner product space,
every submodule is closed (`ClosedSubmodule.equivSubmodule`), and the abstract lattice-theoretic
Sasaki projection `Ortholattice.sasakiProj S V` coincides with the image of `V` under the orthogonal
projection `S.toSubmodule.starProjection`.

## Main declarations

- `Ortholattice.Hom`, `Ortholattice.HomClass`, `Ortholattice.Hom.id`, `Ortholattice.Hom.comp`,
  `Ortholattice.Hom.copy`, `BooleanAlgebra.toOrtholatticeHom`: bundled ortholattice homomorphisms,
  their morphism typeclass, identity/composition API, and embedding of Boolean algebra
  bounded-lattice homomorphisms.
- `Ortholattice.Iso`, `Ortholattice.IsoClass`, `Ortholattice.IsoClass.toHomClass`,
  `Ortholattice.Iso.refl`, `Ortholattice.Iso.symm`, `Ortholattice.Iso.trans`,
  `Ortholattice.Iso.toHom`, `Ortholattice.Iso.ofBijective`: bundled ortholattice
  isomorphisms and their bijection characterization.
- `Ortholattice.map_sasakiProj`, `Ortholattice.map_sasakiHook`, `Ortholattice.Commutes.map`,
  `Ortholattice.map_le_compl`, `Ortholattice.sasakiWord`, `Ortholattice.map_sasakiWord`,
  `Ortholattice.sasakiOrbit`, `Ortholattice.countable_sasakiOrbit`,
  `Ortholattice.image_sasakiOrbit`: preservation of Sasaki operations, iterated Sasaki words, and
  word orbits (including countability from countable generator sets).
- `Ortholattice.sasakiProj_eq_self_of_le`, `Ortholattice.compl_sup_sasakiProj`,
  `Ortholattice.isLUB_sasakiProj_image`, `Ortholattice.commutes_of_sasakiProj_le`,
  `Ortholattice.commutes_iff_sasakiProj_le`: Sasaki projection and existing-supremum compatibility
  calculus in orthomodular lattices.
- `ClosedSubmodule.ofSubmodule`, `ClosedSubmodule.equivSubmodule`,
  `ClosedSubmodule.toSubmodule_sup_of_finiteDimensional`,
  `ClosedSubmodule.toSubmodule_sasakiProj_of_finiteDimensional`,
  `ClosedSubmodule.mem_sasakiProj_iff_of_finiteDimensional`,
  `ClosedSubmodule.sasakiProj_ofSubmodule_span_singleton`: finite-dimensional Hilbert subspace
  bridge identifying lattice-theoretic Sasaki projections with orthogonal projections onto closed
  subspaces.

## References

* Joaquim Reizi Higuchi, *A Countable Three-Generated Orthomodular Lattice with No $σ$-Complete
  Embedding*, arXiv:2610.14859 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Bundled ortholattice morphisms and isomorphisms -/

namespace Ortholattice

section MorphismsAndIsos

/-- A bundled ortholattice homomorphism from `L` to `M`: a bounded lattice homomorphism preserving
orthocomplementation `ᶜ`. -/
structure Hom (L M : Type*) [Ortholattice L] [Ortholattice M]
    extends BoundedLatticeHom L M where
  /-- An ortholattice homomorphism commutes with orthocomplementation `ᶜ`. -/
  map_compl' : ∀ x : L, toFun xᶜ = (toFun x)ᶜ

/-- Forget orthocomplementation preservation, retaining the underlying `BoundedLatticeHom`. -/
add_decl_doc Ortholattice.Hom.toBoundedLatticeHom

/-- `Ortholattice.HomClass F L M` asserts that `F` is a type of ortholattice homomorphisms from
`L` to `M` preserving `⊔`, `⊓`, `⊤`, `⊥`, and `ᶜ`. -/
class HomClass (F : Type*) (L M : outParam Type*) [Ortholattice L] [Ortholattice M]
    [FunLike F L M] : Prop extends BoundedLatticeHomClass F L M where
  /-- An ortholattice homomorphism commutes with orthocomplementation `ᶜ`. -/
  map_compl (f : F) (x : L) : f xᶜ = (f x)ᶜ

attribute [simp, grind =] HomClass.map_compl

/-- Turn an element of a type `F` satisfying `Ortholattice.HomClass F L M` into an
`Ortholattice.Hom L M`. -/
@[coe]
def HomClass.toHom {F L M : Type*} [Ortholattice L] [Ortholattice M]
    [FunLike F L M] [HomClass F L M] (f : F) : Hom L M where
  toBoundedLatticeHom := BoundedLatticeHom.ofClass f
  map_compl' := HomClass.map_compl f

/-- Coercion from any `Ortholattice.HomClass F L M` to `Ortholattice.Hom L M`. -/
instance HomClass.instCoeOut {F L M : Type*} [Ortholattice L] [Ortholattice M] [FunLike F L M]
    [HomClass F L M] : CoeOut F (Hom L M) :=
  ⟨HomClass.toHom⟩

namespace Hom

section Basic

variable {L M N K : Type*} [Ortholattice L] [Ortholattice M] [Ortholattice N] [Ortholattice K]

/-- `FunLike` coercion from bundled ortholattice homomorphisms to functions. -/
instance instFunLike : FunLike (Hom L M) L M where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk fb fc =>
    cases g with | mk gb gc =>
    have hfb : fb = gb := DFunLike.coe_injective h
    subst hfb
    rfl

/-- `Ortholattice.HomClass` instance for bundled ortholattice homomorphisms. -/
instance instHomClass : HomClass (Hom L M) L M where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'
  map_compl f := f.map_compl'

/-- Rewriting the raw `toFun` field of an `Ortholattice.Hom` to function coercion. -/
@[simp] theorem toFun_eq_coe (f : Hom L M) : f.toFun = f := rfl

/-- Function coercion of `Ortholattice.Hom.mk` recovers the underlying `BoundedLatticeHom`. -/
@[simp] theorem coe_mk (f : BoundedLatticeHom L M) (hc : ∀ x : L, f xᶜ = (f x)ᶜ) :
    ⇑(mk f hc) = f := rfl

/-- Coercion of `f.toBoundedLatticeHom` agrees with coercion of `f`. -/
@[simp, grind =] theorem coe_toBoundedLatticeHom (f : Hom L M) :
    ⇑f.toBoundedLatticeHom = f := rfl

/-- Every `Ortholattice.Hom` commutes with orthocomplementation `ᶜ`. -/
protected theorem map_compl (f : Hom L M) (x : L) : f xᶜ = (f x)ᶜ :=
  HomClass.map_compl f x

/-- Extensionality for ortholattice homomorphisms: two morphisms are equal if they agree
pointwise. -/
@[ext] theorem ext {f g : Hom L M} (h : ∀ x : L, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Injectivity of forgetting orthocomplementation preservation (`toBoundedLatticeHom`). -/
theorem toBoundedLatticeHom_injective :
    Function.Injective (toBoundedLatticeHom : Hom L M → BoundedLatticeHom L M) := by
  intro f g h
  ext x
  exact DFunLike.congr_fun h x

/-- Copy of an `Ortholattice.Hom` with a new `toFun` equal to the old one. -/
protected def copy (f : Hom L M) (f' : L → M) (h : f' = f) : Hom L M where
  toBoundedLatticeHom := f.toBoundedLatticeHom.copy f' h
  map_compl' x := by simp [h]

/-- Coercion of `Ortholattice.Hom.copy` equals the replacement function `f'`. -/
@[simp, grind =] theorem coe_copy (f : Hom L M) (f' : L → M) (h : f' = f) :
    ⇑(f.copy f' h) = f' := rfl

/-- Copying an `Ortholattice.Hom` along a provably equal function recovers the original
morphism. -/
theorem copy_eq (f : Hom L M) (f' : L → M) (h : f' = f) : f.copy f' h = f :=
  DFunLike.ext' h

variable (L) in
/-- Identity morphism on an ortholattice `L`. -/
protected def id : Hom L L where
  toBoundedLatticeHom := BoundedLatticeHom.id L
  map_compl' _ := rfl

/-- `Ortholattice.Hom L L` is inhabited by the identity morphism. -/
instance instInhabited : Inhabited (Hom L L) := ⟨Hom.id L⟩

/-- Coercion of `Ortholattice.Hom.id L` equals `id`. -/
@[simp, norm_cast] theorem coe_id : ⇑(Hom.id L) = id := rfl

/-- Pointwise evaluation of the identity ortholattice morphism. -/
@[simp, grind =] theorem id_apply (x : L) : Hom.id L x = x := rfl

/-- Composition of ortholattice homomorphisms `f : Ortholattice.Hom M N` and
`g : Ortholattice.Hom L M`. -/
def comp (f : Hom M N) (g : Hom L M) : Hom L N where
  toBoundedLatticeHom := f.toBoundedLatticeHom.comp g.toBoundedLatticeHom
  map_compl' x := by
    change f (g xᶜ) = (f (g x))ᶜ
    rw [HomClass.map_compl, HomClass.map_compl]

/-- Coercion of composed ortholattice homomorphisms equals function composition. -/
@[simp] theorem coe_comp (f : Hom M N) (g : Hom L M) :
    ⇑(f.comp g) = f ∘ g := rfl

/-- Pointwise evaluation of composed ortholattice homomorphisms. -/
@[simp, grind =] theorem comp_apply (f : Hom M N) (g : Hom L M) (x : L) :
    (f.comp g) x = f (g x) := rfl

/-- Right-identity law for composition of ortholattice homomorphisms. -/
@[simp, grind =] theorem comp_id (f : Hom L M) :
    f.comp (Hom.id L) = f := by
  ext x; rfl

/-- Left-identity law for composition of ortholattice homomorphisms. -/
@[simp, grind =] theorem id_comp (f : Hom L M) :
    (Hom.id M).comp f = f := by
  ext x; rfl

/-- Associativity of composition of ortholattice homomorphisms. -/
@[simp, grind =] theorem comp_assoc (f : Hom N K) (g : Hom M N)
    (h : Hom L M) : (f.comp g).comp h = f.comp (g.comp h) := rfl

/-- Right-cancellation for composition with a surjective ortholattice homomorphism. -/
@[simp] theorem cancel_right {g₁ g₂ : Hom M N} {f : Hom L M}
    (hf : Function.Surjective f) : g₁.comp f = g₂.comp f ↔ g₁ = g₂ :=
  ⟨fun h ↦ ext <| hf.forall.2 <| DFunLike.ext_iff.1 h, fun h ↦ congr_arg₂ _ h rfl⟩

/-- Left-cancellation for composition with an injective ortholattice homomorphism. -/
@[simp] theorem cancel_left {g : Hom M N} {f₁ f₂ : Hom L M}
    (hg : Function.Injective g) : g.comp f₁ = g.comp f₂ ↔ f₁ = f₂ :=
  ⟨fun h ↦ ext fun a ↦ hg <| by rw [← comp_apply, h, comp_apply], congr_arg _⟩

end Basic

end Hom

/-- A bundled isomorphism of ortholattices: an order isomorphism `L ≃o M` that commutes with
orthocomplementation `ᶜ`. -/
structure Iso (L M : Type*) [Ortholattice L] [Ortholattice M] extends L ≃o M where
  /-- An ortholattice isomorphism commutes with orthocomplementation `ᶜ`. -/
  map_compl' : ∀ x : L, toFun xᶜ = (toFun x)ᶜ

/-- Forget orthocomplementation preservation, retaining the underlying `OrderIso`. -/
add_decl_doc Ortholattice.Iso.toRelIso

/-- `Ortholattice.IsoClass F L M` asserts that `F` is a type of ortholattice isomorphisms from
`L` to `M`. -/
class IsoClass (F : Type*) (L M : outParam Type*) [Ortholattice L] [Ortholattice M]
    [EquivLike F L M] : Prop extends OrderIsoClass F L M where
  /-- An ortholattice isomorphism commutes with orthocomplementation `ᶜ`. -/
  map_compl_iso (f : F) (x : L) : f xᶜ = (f x)ᶜ

/-- Every `Ortholattice.IsoClass F L M` is an `Ortholattice.HomClass F L M`, so `map_compl`,
`map_top`, `map_bot`, `map_sup`, and `map_inf` apply automatically. -/
instance (priority := 100) IsoClass.toHomClass {F L M : Type*}
    [Ortholattice L] [Ortholattice M] [EquivLike F L M] [IsoClass F L M] :
    HomClass F L M where
  __ := OrderIsoClass.toBoundedLatticeHomClass
  map_compl := IsoClass.map_compl_iso

/-- Turn an element of a type `F` satisfying `Ortholattice.IsoClass F L M` into an
`Ortholattice.Iso L M`. -/
@[coe]
def Iso.ofClass {F L M : Type*} [Ortholattice L] [Ortholattice M] [EquivLike F L M]
    [IsoClass F L M] (f : F) : Iso L M where
  toRelIso := OrderIso.ofClass f
  map_compl' := IsoClass.map_compl_iso f

/-- Coercion from any `Ortholattice.IsoClass F L M` to `Ortholattice.Iso L M`. -/
instance IsoClass.instCoeOut {F L M : Type*} [Ortholattice L] [Ortholattice M] [EquivLike F L M]
    [IsoClass F L M] : CoeOut F (Iso L M) :=
  ⟨Iso.ofClass⟩

namespace Iso

section Basic

variable {L M N K : Type*} [Ortholattice L] [Ortholattice M] [Ortholattice N] [Ortholattice K]

/-- `EquivLike` instance equipping `Ortholattice.Iso L M` with coercion to bijections. -/
instance instEquivLike : EquivLike (Iso L M) L M where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk eo₁ ec₁ =>
    cases e₂ with | mk eo₂ ec₂ =>
    have h : eo₁ = eo₂ := DFunLike.coe_injective h₁
    subst h
    rfl

/-- `Ortholattice.IsoClass` instance for bundled ortholattice isomorphisms. -/
instance instIsoClass : IsoClass (Iso L M) L M where
  map_le_map_iff e := e.map_rel_iff'
  map_compl_iso e := e.map_compl'

/-- Rewriting the raw `toFun` field of an `Ortholattice.Iso` to function coercion. -/
@[simp] theorem toFun_eq_coe (e : Iso L M) : e.toFun = e := rfl

/-- Underlying order isomorphism `L ≃o M` of an `Ortholattice.Iso L M`. -/
def toOrderIso (e : Iso L M) : L ≃o M := e.toRelIso

/-- Coercion of `e.toRelIso` agrees with coercion of `e`. -/
@[simp, grind =] theorem coe_toRelIso (e : Iso L M) : ⇑e.toRelIso = e := rfl

/-- Coercion of `e.toOrderIso` agrees with coercion of `e`. -/
@[simp, grind =] theorem coe_toOrderIso (e : Iso L M) : ⇑e.toOrderIso = e := rfl

/-- Every `Ortholattice.Iso` commutes with orthocomplementation `ᶜ`. -/
protected theorem map_compl (e : Iso L M) (x : L) : e xᶜ = (e x)ᶜ :=
  HomClass.map_compl e x

/-- Extensionality for ortholattice isomorphisms: two isomorphisms are equal if they agree
pointwise. -/
@[ext] theorem ext {e₁ e₂ : Iso L M} (h : ∀ x : L, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying bijection of an ortholattice isomorphism is bijective. -/
protected theorem bijective (e : Iso L M) : Function.Bijective e :=
  EquivLike.bijective e

/-- Underlying bijection of an ortholattice isomorphism is injective. -/
protected theorem injective (e : Iso L M) : Function.Injective e :=
  EquivLike.injective e

/-- Underlying bijection of an ortholattice isomorphism is surjective. -/
protected theorem surjective (e : Iso L M) : Function.Surjective e :=
  EquivLike.surjective e

variable (L) in
/-- Identity isomorphism on an ortholattice `L`. -/
def refl : Iso L L where
  toRelIso := OrderIso.refl L
  map_compl' _ := rfl

/-- `Ortholattice.Iso L L` is inhabited by the identity isomorphism. -/
instance instInhabited : Inhabited (Iso L L) := ⟨Iso.refl L⟩

/-- Coercion of `Ortholattice.Iso.refl L` equals `id`. -/
@[simp] theorem coe_refl : ⇑(refl L) = id := rfl

/-- Pointwise evaluation of `Ortholattice.Iso.refl`. -/
@[simp, grind =] theorem refl_apply (x : L) : refl L x = x := rfl

/-- Inverse of an ortholattice isomorphism, preserving `ᶜ` via bijectivity. -/
def symm (e : Iso L M) : Iso M L where
  toRelIso := e.toOrderIso.symm
  map_compl' x := by
    apply e.injective
    have hx : e (e.toOrderIso.symm x) = x := e.toOrderIso.apply_symm_apply x
    have hxc : e (e.toOrderIso.symm xᶜ) = xᶜ := e.toOrderIso.apply_symm_apply xᶜ
    change e (e.toOrderIso.symm xᶜ) = e (e.toOrderIso.symm x)ᶜ
    rw [HomClass.map_compl e (e.toOrderIso.symm x), hx, hxc]

/-- Right-inverse cancellation `e (e.symm y) = y` for an ortholattice isomorphism. -/
@[simp, grind =] theorem apply_symm_apply (e : Iso L M) (y : M) :
    e (e.symm y) = y := e.right_inv y

/-- Left-inverse cancellation `e.symm (e x) = x` for an ortholattice isomorphism. -/
@[simp, grind =] theorem symm_apply_apply (e : Iso L M) (x : L) :
    e.symm (e x) = x := e.left_inv x

/-- Double inversion `e.symm.symm = e` for ortholattice isomorphisms. -/
@[simp, grind =] theorem symm_symm (e : Iso L M) : e.symm.symm = e := by
  ext x; rfl

/-- Inverse of the identity ortholattice isomorphism is itself. -/
@[simp] theorem symm_refl : (refl L).symm = refl L := by ext x; rfl

/-- Equivalence `e.symm y = x ↔ y = e x` for ortholattice isomorphisms. -/
theorem symm_apply_eq (e : Iso L M) {x : L} {y : M} : e.symm y = x ↔ y = e x :=
  e.toOrderIso.symm_apply_eq

/-- Equivalence `x = e.symm y ↔ e x = y` for ortholattice isomorphisms. -/
theorem eq_symm_apply (e : Iso L M) {x : L} {y : M} : x = e.symm y ↔ e x = y :=
  e.toOrderIso.eq_symm_apply

/-- Composition of two ortholattice isomorphisms `e₁ : L ≃o M` and `e₂ : M ≃o N`. -/
def trans (e₁ : Iso L M) (e₂ : Iso M N) : Iso L N where
  toRelIso := e₁.toOrderIso.trans e₂.toOrderIso
  map_compl' x := by
    change e₂ (e₁ xᶜ) = (e₂ (e₁ x))ᶜ
    rw [HomClass.map_compl, HomClass.map_compl]

/-- Coercion of `e₁.trans e₂` equals function composition `e₂ ∘ e₁`. -/
@[simp] theorem coe_trans (e₁ : Iso L M) (e₂ : Iso M N) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- Pointwise evaluation of `Ortholattice.Iso.trans`. -/
@[simp, grind =] theorem trans_apply (e₁ : Iso L M) (e₂ : Iso M N)
    (x : L) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Left-identity law for composition of ortholattice isomorphisms. -/
@[simp] theorem refl_trans (e : Iso L M) : (refl L).trans e = e := by ext x; rfl

/-- Right-identity law for composition of ortholattice isomorphisms. -/
@[simp] theorem trans_refl (e : Iso L M) : e.trans (refl M) = e := by ext x; rfl

/-- Pointwise evaluation of the inverse of a composed ortholattice isomorphism. -/
@[simp] theorem symm_trans_apply (e₁ : Iso L M) (e₂ : Iso M N)
    (z : N) : (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-- Inversion reverses composition of ortholattice isomorphisms. -/
theorem symm_trans (e₁ : Iso L M) (e₂ : Iso M N) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := rfl

/-- Composing an ortholattice isomorphism with its inverse yields `refl L`. -/
@[simp] theorem self_trans_symm (e : Iso L M) :
    e.trans (Iso.symm e) = refl L := by
  ext x; simp

/-- Composing the inverse of an ortholattice isomorphism with itself yields `refl M`. -/
@[simp] theorem symm_trans_self (e : Iso L M) :
    (Iso.symm e).trans e = refl M := by
  ext y; simp

/-- Associativity of composition of ortholattice isomorphisms. -/
theorem trans_assoc (e₁ : Iso L M) (e₂ : Iso M N)
    (e₃ : Iso N K) : (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := rfl

/-- Forget invertibility, viewing an `Ortholattice.Iso L M` as an `Ortholattice.Hom L M`. -/
def toHom (e : Iso L M) : Hom L M where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  map_compl' := HomClass.map_compl e

/-- Coercion of `e.toHom` agrees with coercion of `e`. -/
@[simp] theorem coe_toHom (e : Iso L M) : ⇑e.toHom = e := rfl

/-- Pointwise evaluation of `Ortholattice.Iso.toHom`. -/
@[simp, grind =] theorem toHom_apply (e : Iso L M) (x : L) :
    e.toHom x = e x := rfl

/-- Converting `refl L` to an `Ortholattice.Hom` yields `Ortholattice.Hom.id L`. -/
@[simp] theorem toHom_refl : (refl L).toHom = Hom.id L := by
  ext x; rfl

/-- Converting a composite isomorphism to an `Ortholattice.Hom` yields the composite
homomorphism. -/
theorem toHom_trans (e₁ : Iso L M) (e₂ : Iso M N) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := by
  ext x; rfl

/-- Any bijective ortholattice homomorphism `f : Ortholattice.Hom L M` promotes to an
`Ortholattice.Iso L M`. -/
noncomputable def ofBijective {f : Hom L M} (hf : Function.Bijective f) :
    Iso L M where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {a b} := by
    refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.mono f h⟩
    change f a ≤ f b at h
    rw [← inf_eq_left, ← hf.injective.eq_iff, map_inf, inf_eq_left.mpr h]
  map_compl' := HomClass.map_compl f

/-- Coercion of `Ortholattice.Iso.ofBijective hf` agrees with `f`. -/
@[simp] theorem coe_ofBijective {f : Hom L M} (hf : Function.Bijective f) :
    ⇑(ofBijective hf) = f := rfl

/-- Pointwise evaluation of `Ortholattice.Iso.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply {f : Hom L M} (hf : Function.Bijective f)
    (x : L) : ofBijective hf x = f x := rfl

/-- Right-inverse cancellation for `Ortholattice.Iso.ofBijective`. -/
@[simp, grind =] theorem apply_ofBijective_symm {f : Hom L M}
    (hf : Function.Bijective f) (y : M) : f ((ofBijective hf).symm y) = y :=
  (ofBijective hf).apply_symm_apply y

/-- Left-inverse cancellation for `Ortholattice.Iso.ofBijective`. -/
@[simp, grind =] theorem ofBijective_symm_apply {f : Hom L M}
    (hf : Function.Bijective f) (x : L) : (ofBijective hf).symm (f x) = x :=
  (ofBijective hf).symm_apply_apply x

/-- Underlying homomorphism of `Ortholattice.Iso.ofBijective hf` equals `f`. -/
@[simp] theorem toHom_ofBijective {f : Hom L M}
    (hf : Function.Bijective f) : (ofBijective hf).toHom = f := by
  ext x; rfl

end Basic

end Iso

end MorphismsAndIsos

end Ortholattice

namespace BooleanAlgebra

/-- Promote any `BoundedLatticeHom A B` between Boolean algebras to an `Ortholattice.Hom A B`. -/
def toOrtholatticeHom {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (f : BoundedLatticeHom A B) : Ortholattice.Hom A B where
  toBoundedLatticeHom := f
  map_compl' := map_compl' f

/-- Definitional equality unfolding `BooleanAlgebra.toOrtholatticeHom`. -/
theorem toOrtholatticeHom_def {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (f : BoundedLatticeHom A B) : (toOrtholatticeHom f : A → B) = f := rfl

/-- Pointwise evaluation of `BooleanAlgebra.toOrtholatticeHom`. -/
@[simp, grind =] theorem toOrtholatticeHom_apply {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (f : BoundedLatticeHom A B) (x : A) : toOrtholatticeHom f x = f x := rfl

/-- Underlying `BoundedLatticeHom` of `BooleanAlgebra.toOrtholatticeHom f`. -/
@[simp] theorem toBoundedLatticeHom_toOrtholatticeHom {A B : Type*} [BooleanAlgebra A]
    [BooleanAlgebra B] (f : BoundedLatticeHom A B) :
    (toOrtholatticeHom f).toBoundedLatticeHom = f := rfl

end BooleanAlgebra

/-! ### Preservation of Sasaki operations, words, and orbits -/

namespace Ortholattice

section HomSasaki

variable {F L M : Type*} [Ortholattice L] [Ortholattice M] [FunLike F L M]
  [HomClass F L M]

/-- Every ortholattice homomorphism preserves the Sasaki projection `sasakiProj`. -/
@[simp, grind =] theorem map_sasakiProj (f : F) (a x : L) :
    f (sasakiProj a x) = sasakiProj (f a) (f x) := by
  rw [sasakiProj_def, sasakiProj_def, map_inf, map_sup, HomClass.map_compl]

/-- Every ortholattice homomorphism preserves the Sasaki hook `sasakiHook`. -/
@[simp, grind =] theorem map_sasakiHook (f : F) (a b : L) :
    f (sasakiHook a b) = sasakiHook (f a) (f b) := by
  rw [sasakiHook_def, sasakiHook_def, map_sup, map_inf, HomClass.map_compl]

/-- Every ortholattice homomorphism preserves compatibility `Commutes`. -/
theorem Commutes.map {x y : L} (h : Commutes x y) (f : F) : Commutes (f x) (f y) := by
  rw [commutes_iff] at h ⊢
  calc f x = f ((x ⊓ y) ⊔ (x ⊓ yᶜ)) := congrArg f h
    _ = (f x ⊓ f y) ⊔ (f x ⊓ (f y)ᶜ) := by
      rw [map_sup, map_inf, map_inf, HomClass.map_compl]

/-- Every ortholattice homomorphism preserves orthogonality `x ≤ yᶜ`. -/
theorem map_le_compl {x y : L} (h : x ≤ yᶜ) (f : F) : f x ≤ (f y)ᶜ := by
  rw [← HomClass.map_compl]
  exact OrderHomClass.mono f h

end HomSasaki

section IsoSasaki

variable {F L M : Type*} [Ortholattice L] [Ortholattice M] [EquivLike F L M]
  [IsoClass F L M]

/-- An ortholattice isomorphism preserves and reflects compatibility `Commutes`. -/
theorem commutes_map_iff (f : F) {x y : L} : Commutes (f x) (f y) ↔ Commutes x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩
  rw [commutes_iff] at h ⊢
  apply EquivLike.injective f
  exact (by simpa only [map_sup, map_inf, HomClass.map_compl] using h :
    f x = f ((x ⊓ y) ⊔ (x ⊓ yᶜ)))

/-- An ortholattice isomorphism preserves and reflects orthogonality `x ≤ yᶜ`. -/
theorem map_le_compl_iff (f : F) {x y : L} : f x ≤ (f y)ᶜ ↔ x ≤ yᶜ := by
  rw [← HomClass.map_compl, map_le_map_iff]

end IsoSasaki

section SasakiWordAndOrbit

variable {L : Type*} [Ortholattice L]

/-- Right-to-left iterated Sasaki projection word action `w = [s₁, ..., sₙ]`, mapping
`x ↦ sasakiProj s₁ (... (sasakiProj sₙ x)...)`. -/
def sasakiWord (w : List L) (x : L) : L :=
  w.foldr sasakiProj x

/-- Definitional equality unfolding `Ortholattice.sasakiWord`. -/
lemma sasakiWord_def (w : List L) (x : L) : sasakiWord w x = w.foldr sasakiProj x := rfl

/-- The empty Sasaki word acts as the identity. -/
@[simp, grind =] theorem sasakiWord_nil (x : L) : sasakiWord ([] : List L) x = x := rfl

/-- Consing `s` onto a Sasaki word `w` composes `sasakiProj s` on the left. -/
@[simp, grind =] theorem sasakiWord_cons (s : L) (w : List L) (x : L) :
    sasakiWord (s :: w) x = sasakiProj s (sasakiWord w x) := rfl

/-- Concatenating Sasaki words corresponds to composition in right-to-left order. -/
theorem sasakiWord_append (u v : List L) (x : L) :
    sasakiWord (u ++ v) x = sasakiWord u (sasakiWord v x) := by
  induction u with
  | nil => rfl
  | cons s u ih => simp [ih]

/-- Every Sasaki word fixes `⊥`. -/
@[simp, grind =] theorem sasakiWord_bot (w : List L) : sasakiWord w (⊥ : L) = ⊥ := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [ih]

/-- For every word `w : List L`, the iterated Sasaki word map `sasakiWord w` is monotone. -/
theorem sasakiWord_mono (w : List L) : Monotone (sasakiWord w) := by
  induction w with
  | nil => exact monotone_id
  | cons s w ih => exact (sasakiProj_mono s).comp ih

/-- The orbit of `x : L` under finite right-to-left Sasaki words drawn from `S : Set L`. -/
def sasakiOrbit (S : Set L) (x : L) : Set L :=
  {y : L | ∃ w : List L, (∀ s ∈ w, s ∈ S) ∧ sasakiWord w x = y}

/-- Definitional equality unfolding `Ortholattice.sasakiOrbit`. -/
lemma sasakiOrbit_def (S : Set L) (x : L) :
    sasakiOrbit S x = {y : L | ∃ w : List L, (∀ s ∈ w, s ∈ S) ∧ sasakiWord w x = y} := rfl

/-- Membership characterization for `Ortholattice.sasakiOrbit`. -/
@[simp, grind =] lemma mem_sasakiOrbit_iff {S : Set L} {x y : L} :
    y ∈ sasakiOrbit S x ↔ ∃ w : List L, (∀ s ∈ w, s ∈ S) ∧ sasakiWord w x = y := Iff.rfl

/-- Every element `x` lies in its own `sasakiOrbit S x` (via the empty word). -/
theorem self_mem_sasakiOrbit (S : Set L) (x : L) : x ∈ sasakiOrbit S x :=
  ⟨[], by simp, rfl⟩

/-- The `sasakiOrbit S x` is closed under applying `sasakiProj s` for `s ∈ S`. -/
theorem sasakiProj_mem_sasakiOrbit {S : Set L} {s x y : L} (hs : s ∈ S)
    (hy : y ∈ sasakiOrbit S x) : sasakiProj s y ∈ sasakiOrbit S x := by
  obtain ⟨w, hw, rfl⟩ := mem_sasakiOrbit_iff.mp hy
  exact ⟨s :: w, by simpa [hs] using hw, rfl⟩

/-- Any Sasaki word with letters in `S` maps `x` into `sasakiOrbit S x`. -/
theorem sasakiWord_mem_sasakiOrbit {S : Set L} {w : List L} (hw : ∀ s ∈ w, s ∈ S) (x : L) :
    sasakiWord w x ∈ sasakiOrbit S x :=
  ⟨w, hw, rfl⟩

/-- `sasakiOrbit S x` is closed under applying any Sasaki word with letters in `S`. -/
theorem sasakiWord_mem_sasakiOrbit_of_mem {S : Set L} {w : List L} {x y : L}
    (hw : ∀ s ∈ w, s ∈ S) (hy : y ∈ sasakiOrbit S x) : sasakiWord w y ∈ sasakiOrbit S x := by
  obtain ⟨v, hv, rfl⟩ := mem_sasakiOrbit_iff.mp hy
  refine ⟨w ++ v, ?_, sasakiWord_append w v x⟩
  intro s hs
  rcases List.mem_append.mp hs with hsw | hsv
  · exact hw s hsw
  · exact hv s hsv

/-- Monotonicity of `sasakiOrbit S x` with respect to set inclusion `S ⊆ T`. -/
theorem sasakiOrbit_mono_set {S T : Set L} (hST : S ⊆ T) (x : L) :
    sasakiOrbit S x ⊆ sasakiOrbit T x := by
  rintro y ⟨w, hw, rfl⟩
  exact ⟨w, fun s hs ↦ hST (hw s hs), rfl⟩

/-- If `S : Set L` is countable, then `sasakiOrbit S x` is countable for every `x : L`. -/
theorem countable_sasakiOrbit {S : Set L} (hS : S.Countable) (x : L) :
    (sasakiOrbit S x).Countable := by
  have : Countable S := hS.to_subtype
  refine (Set.countable_range fun w : List S ↦ sasakiWord (w.map Subtype.val) x).mono ?_
  rintro y ⟨w, hw, rfl⟩
  have hlist : ∀ v : List L, (∀ s ∈ v, s ∈ S) → ∃ u : List S, u.map Subtype.val = v := by
    intro v
    induction v with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons s v ih =>
      intro hv
      obtain ⟨u, hu⟩ := ih fun t ht ↦ hv t (List.mem_cons_of_mem s ht)
      exact ⟨⟨s, hv s List.mem_cons_self⟩ :: u, by simp [hu]⟩
  obtain ⟨u, hu⟩ := hlist w hw
  exact ⟨u, by dsimp only; rw [hu]⟩

end SasakiWordAndOrbit

section HomSasakiWord

variable {F L M : Type*} [Ortholattice L] [Ortholattice M] [FunLike F L M]
  [HomClass F L M]

/-- Every ortholattice homomorphism intertwines iterated Sasaki words with list mapping. -/
@[simp, grind =] theorem map_sasakiWord (f : F) (w : List L) (x : L) :
    f (sasakiWord w x) = sasakiWord (w.map f) (f x) := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [ih]

/-- The image of a Sasaki word orbit under an ortholattice homomorphism equals the Sasaki word
orbit of the image set and image basepoint. -/
theorem image_sasakiOrbit (f : F) (S : Set L) (x : L) :
    f '' sasakiOrbit S x = sasakiOrbit (f '' S) (f x) := by
  ext z
  constructor
  · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨w.map f, ?_, (map_sasakiWord f w x).symm⟩
    intro t ht
    rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    exact ⟨s, hw s hs, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have hpull : ∀ v : List M, (∀ t ∈ v, t ∈ f '' S) →
        ∃ w : List L, (∀ s ∈ w, s ∈ S) ∧ w.map f = v := by
      intro v
      induction v with
      | nil => intro _; exact ⟨[], by simp, rfl⟩
      | cons t v ih =>
        intro hv
        obtain ⟨s, hs, rfl⟩ := hv t List.mem_cons_self
        obtain ⟨w, hw, hwu⟩ := ih fun r hr ↦ hv r (List.mem_cons_of_mem (f s) hr)
        refine ⟨s :: w, ?_, by simp [hwu]⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | haw
        · exact hs
        · exact hw a haw
    obtain ⟨w, hw, hwu⟩ := hpull u hu
    exact ⟨sasakiWord w x, ⟨w, hw, rfl⟩, by rw [map_sasakiWord, hwu]⟩

end HomSasakiWord

/-! ### Sasaki projection and existing-supremum calculus in orthomodular lattices -/

section OMLSasaki

variable {L : Type*} [ComplOrthomodularLattice L]

/-- In an orthomodular lattice, `sasakiProj b` acts as the identity below `b`. -/
theorem sasakiProj_eq_self_of_le {z b : L} (h : z ≤ b) : sasakiProj b z = z := by
  rw [sasakiProj_def, sup_comm]
  exact (ComplOrthomodularLattice.orthomodular_dual h).symm

/-- Complement-join identity in an orthomodular lattice: `bᶜ ⊔ sasakiProj b x = bᶜ ⊔ x`. -/
theorem compl_sup_sasakiProj (b x : L) : bᶜ ⊔ sasakiProj b x = bᶜ ⊔ x := by
  have h := ComplOrthomodularLattice.orthomodular (le_sup_left : bᶜ ≤ bᶜ ⊔ x)
  rw [compl_compl, inf_comm, ← sasakiProj_def] at h
  exact h.symm

/-- In an orthomodular lattice, `sasakiProj b` preserves arbitrary existing least upper bounds. -/
theorem isLUB_sasakiProj_image {b : L} {Y : Set L} {j : L} (hj : IsLUB Y j) :
    IsLUB (sasakiProj b '' Y) (sasakiProj b j) :=
  (gc_sasakiProj_sasakiHook b).isLUB_l_image hj

/-- In an orthomodular lattice, every iterated Sasaki word preserves arbitrary existing least upper
bounds. -/
theorem isLUB_sasakiWord_image {w : List L} {Y : Set L} {j : L} (hj : IsLUB Y j) :
    IsLUB (sasakiWord w '' Y) (sasakiWord w j) := by
  induction w with
  | nil =>
    have himg : sasakiWord ([] : List L) '' Y = Y := by
      ext y
      simp [sasakiWord_nil]
    rw [himg, sasakiWord_nil]
    exact hj
  | cons s w ih =>
    have himg : sasakiWord (s :: w) '' Y = sasakiProj s '' (sasakiWord w '' Y) := by
      ext y
      simp [Set.mem_image, sasakiWord_cons]
    rw [himg, sasakiWord_cons]
    exact isLUB_sasakiProj_image ih

/-- In an orthomodular lattice, `sasakiProj s c ≤ c` implies that `c` and `s` commute in both
orders. -/
theorem commutes_of_sasakiProj_le {s c : L} (h : sasakiProj s c ≤ c) :
    Commutes c s ∧ Commutes s c := by
  have hsc : Commutes s c := by
    rw [commutes_iff_sasakiProj_eq_inf]
    exact le_antisymm (le_inf (sasakiProj_le s c) h) (inf_le_sasakiProj s c)
  exact ⟨hsc.symm, hsc⟩

/-- In an orthomodular lattice, `c` commutes with `s` if and only if `sasakiProj s c ≤ c`. -/
theorem commutes_iff_sasakiProj_le {s c : L} : Commutes c s ↔ sasakiProj s c ≤ c := by
  refine ⟨fun h ↦ ?_, fun h ↦ (commutes_of_sasakiProj_le h).1⟩
  rw [commutes_comm, commutes_iff_sasakiProj_eq_inf] at h
  rw [h]
  exact inf_le_right

end OMLSasaki

end Ortholattice

/-! ### Finite-dimensional Hilbert subspace bridge -/

namespace ClosedSubmodule

section FiniteDimensional

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- View any submodule `W : Submodule 𝕜 E` of a finite-dimensional inner product space as a
`ClosedSubmodule 𝕜 E`. -/
def ofSubmodule (W : Submodule 𝕜 E) : ClosedSubmodule 𝕜 E :=
  ⟨W, W.isClosed_of_finiteDimensional⟩

/-- Definitional equality unfolding `ClosedSubmodule.ofSubmodule`. -/
theorem ofSubmodule_def (W : Submodule 𝕜 E) :
    ofSubmodule W = ⟨W, W.isClosed_of_finiteDimensional⟩ := rfl

/-- Taking the underlying submodule of `ClosedSubmodule.ofSubmodule W` recovers `W`. -/
@[simp, grind =] theorem toSubmodule_ofSubmodule (W : Submodule 𝕜 E) :
    (ofSubmodule W).toSubmodule = W := rfl

/-- Applying `ClosedSubmodule.ofSubmodule` to `S.toSubmodule` recovers `S`. -/
@[simp, grind =] theorem ofSubmodule_toSubmodule (S : ClosedSubmodule 𝕜 E) :
    ofSubmodule S.toSubmodule = S := toSubmodule_injective rfl

/-- Membership in `ClosedSubmodule.ofSubmodule W` agrees with membership in `W`. -/
@[simp, grind =] theorem mem_ofSubmodule {W : Submodule 𝕜 E} {x : E} :
    x ∈ ofSubmodule W ↔ x ∈ W := Iff.rfl

/-- Canonical order isomorphism between `ClosedSubmodule 𝕜 E` and `Submodule 𝕜 E` in a
finite-dimensional inner product space. -/
def equivSubmodule : ClosedSubmodule 𝕜 E ≃o Submodule 𝕜 E where
  toFun := toSubmodule
  invFun := ofSubmodule
  left_inv := ofSubmodule_toSubmodule
  right_inv := toSubmodule_ofSubmodule
  map_rel_iff' := toSubmodule_le_toSubmodule

/-- Definitional equality unfolding `ClosedSubmodule.equivSubmodule`. -/
theorem equivSubmodule_def :
    (equivSubmodule : ClosedSubmodule 𝕜 E → Submodule 𝕜 E) = toSubmodule := rfl

/-- Pointwise evaluation of `ClosedSubmodule.equivSubmodule`. -/
@[simp, grind =] theorem equivSubmodule_apply (S : ClosedSubmodule 𝕜 E) :
    equivSubmodule S = S.toSubmodule := rfl

/-- Pointwise evaluation of `(ClosedSubmodule.equivSubmodule).symm`. -/
@[simp, grind =] theorem equivSubmodule_symm_apply (W : Submodule 𝕜 E) :
    equivSubmodule.symm W = ofSubmodule W := rfl

/-- In a finite-dimensional inner product space, the join `S ⊔ T` in `ClosedSubmodule 𝕜 E` has
underlying submodule equal to `S.toSubmodule ⊔ T.toSubmodule` (no topological closure needed). -/
theorem toSubmodule_sup_of_finiteDimensional (S T : ClosedSubmodule 𝕜 E) :
    (S ⊔ T).toSubmodule = S.toSubmodule ⊔ T.toSubmodule :=
  map_sup equivSubmodule S T

private lemma toSubmodule_sasakiProj_of_complete [CompleteSpace E]
    (S V : ClosedSubmodule 𝕜 E) :
    (Ortholattice.sasakiProj S V).toSubmodule =
      V.toSubmodule.map S.toSubmodule.starProjection.toLinearMap := by
  have hsup : (Sᶜ ⊔ V).toSubmodule = S.toSubmoduleᗮ ⊔ V.toSubmodule := by
    rw [toSubmodule_sup_of_finiteDimensional, ClosedSubmodule.toSubmodule_compl]
  rw [Ortholattice.sasakiProj_def, ClosedSubmodule.toSubmodule_inf, hsup]
  ext z
  constructor
  · rintro ⟨hzS, hzSV⟩
    have hzS' : z ∈ S.toSubmodule := hzS
    have hzSV' : z ∈ S.toSubmoduleᗮ ⊔ V.toSubmodule := hzSV
    rw [Submodule.mem_sup] at hzSV'
    rcases hzSV' with ⟨u, hu, v, hv, huv⟩
    have hpu : S.toSubmodule.starProjection u = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal (zero_mem _) (by simpa using hu)
    have hpz : S.toSubmodule.starProjection z = z :=
      S.toSubmodule.starProjection_eq_self_iff.mpr hzS'
    refine ⟨v, hv, ?_⟩
    change S.toSubmodule.starProjection v = z
    calc S.toSubmodule.starProjection v
      _ = S.toSubmodule.starProjection u + S.toSubmodule.starProjection v := by
        rw [hpu, zero_add]
      _ = S.toSubmodule.starProjection (u + v) := (map_add _ u v).symm
      _ = z := by rw [huv, hpz]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨S.toSubmodule.starProjection_apply_mem v, ?_⟩
    change S.toSubmodule.starProjection v ∈ S.toSubmoduleᗮ ⊔ V.toSubmodule
    have horth : S.toSubmodule.starProjection v - v ∈ S.toSubmoduleᗮ := by
      simpa using S.toSubmoduleᗮ.neg_mem (S.toSubmodule.sub_starProjection_mem_orthogonal v)
    simpa only [sub_add_cancel] using Submodule.add_mem_sup horth hv

/-- In a finite-dimensional inner product space, the underlying submodule of the lattice-theoretic
Sasaki projection `Ortholattice.sasakiProj S V` is the image of `V.toSubmodule` under the
orthogonal projection `S.toSubmodule.starProjection`. -/
theorem toSubmodule_sasakiProj_of_finiteDimensional (S V : ClosedSubmodule 𝕜 E) :
    (@Ortholattice.sasakiProj (ClosedSubmodule 𝕜 E)
      (@ComplOrthomodularLattice.toOrtholattice _
        (@ClosedSubmodule.instOrthomodularLattice 𝕜 E _ _ _
          (FiniteDimensional.completeSpace 𝕜 E))) S V).toSubmodule =
      V.toSubmodule.map S.toSubmodule.starProjection.toLinearMap :=
  @toSubmodule_sasakiProj_of_complete 𝕜 E _ _ _ _ (FiniteDimensional.completeSpace 𝕜 E) S V

/-- Membership characterization of the Sasaki projection `Ortholattice.sasakiProj S V` in a
finite-dimensional inner product space. -/
theorem mem_sasakiProj_iff_of_finiteDimensional {S V : ClosedSubmodule 𝕜 E} {z : E} :
    z ∈ (@Ortholattice.sasakiProj (ClosedSubmodule 𝕜 E)
      (@ComplOrthomodularLattice.toOrtholattice _
        (@ClosedSubmodule.instOrthomodularLattice 𝕜 E _ _ _
          (FiniteDimensional.completeSpace 𝕜 E))) S V) ↔
      ∃ v ∈ V, S.toSubmodule.starProjection v = z := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  rw [← ClosedSubmodule.mem_toSubmodule_iff, toSubmodule_sasakiProj_of_finiteDimensional,
    Submodule.mem_map]
  rfl

/-- Applying the lattice-theoretic Sasaki projection `Ortholattice.sasakiProj S` to a line
`ofSubmodule (𝕜 ∙ v)` yields the line `ofSubmodule (𝕜 ∙ S.toSubmodule.starProjection v)`. -/
theorem sasakiProj_ofSubmodule_span_singleton (S : ClosedSubmodule 𝕜 E) (v : E) :
    (@Ortholattice.sasakiProj (ClosedSubmodule 𝕜 E)
      (@ComplOrthomodularLattice.toOrtholattice _
        (@ClosedSubmodule.instOrthomodularLattice 𝕜 E _ _ _
          (FiniteDimensional.completeSpace 𝕜 E))) S (ofSubmodule (𝕜 ∙ v))) =
      ofSubmodule (𝕜 ∙ S.toSubmodule.starProjection v) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  apply ClosedSubmodule.toSubmodule_injective
  rw [toSubmodule_sasakiProj_of_finiteDimensional, toSubmodule_ofSubmodule,
    toSubmodule_ofSubmodule, Submodule.map_span, Set.image_singleton]
  rfl

end FiniteDimensional

end ClosedSubmodule
