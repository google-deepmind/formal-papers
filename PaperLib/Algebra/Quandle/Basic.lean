module

public import Mathlib.Algebra.Quandle
public import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.Perm.Fin

/-!
# Morphisms, Automorphisms, and Special Classes of Shelves, Racks, and Quandles

Building on `Mathlib.Algebra.Quandle`, this module develops shelf and rack equivalences, automatic
preservation of inverse rack actions, trivial quandles and direct products, special classes of
shelves and racks (trivial, involutory, medial/abelian, faithful, connected, and homogeneous),
and inner automorphism groups.

## Main declarations
- `ShelfHom.map_invAct`, `ShelfHom.map_selfApplyEquiv`, `ShelfEquiv` (`S₁ ≃◃ S₂`),
  `ShelfEquiv.ofBijective`, `ShelfEquiv.instGroup`, `ShelfEquiv.toPermHom`,
  `ShelfEquiv.instMulAction`: automatic inverse preservation, shelf/rack/quandle equivalences,
  automorphism groups, and evaluation actions.
- `Shelf.Trivial`, `Shelf.Trivial.instQuandle`, `Shelf.Trivial.map`, `Shelf.Trivial.mapEquiv`,
  `Shelf.instProd`, `Rack.instProd`, `Quandle.instProd`, `Shelf.instPi`, `Rack.instPi`,
  `Quandle.instPi`, `ShelfHom.fst`, `ShelfHom.snd`, `ShelfHom.prod`, `ShelfHom.piEval`,
  `ShelfHom.pi`, `Quandle.conj_invAct_eq`, `Quandle.Dihedral.equivZMod`: trivial quandles, binary
  and indexed direct products, and conjugation/dihedral helpers.
- `Shelf.IsTrivial`, `Rack.IsFaithful`, `Rack.innerAut`, `Rack.innerAutHom`,
  `Rack.innerAutSubgroup`, `Rack.innerAutSubgroup_normal`, `Rack.IsConnected`,
  `Rack.IsHomogeneous`: special classes, inner automorphisms, normality of `Inn(R)`, APIs for
  `Rack.IsInvolutory` and `Rack.IsAbelian`, and dihedral/`S₃`/`[Nontrivial]` witnesses.
-/

@[expose] public section

open scoped Quandles

/-! ### Shelf Homomorphisms and Equivalences -/

namespace ShelfHom
section Shelf
variable {S₁ S₂ S₃ S₄ : Type*} [Shelf S₁] [Shelf S₂] [Shelf S₃] [Shelf S₄]

/-- Evaluation of the identity shelf homomorphism `ShelfHom.id S₁`. -/
@[simp, grind =] theorem id_apply (x : S₁) : ShelfHom.id S₁ x = x := rfl

/-- Coercion of `ShelfHom.id S₁` to a function is `id`. -/
@[simp] theorem coe_id : ⇑(ShelfHom.id S₁) = _root_.id := rfl

/-- Right identity law for shelf homomorphism composition. -/
@[simp] theorem comp_id (f : S₁ →◃ S₂) : f.comp (ShelfHom.id S₁) = f := by ext x; rfl

/-- Left identity law for shelf homomorphism composition. -/
@[simp] theorem id_comp (f : S₁ →◃ S₂) : (ShelfHom.id S₂).comp f = f := by ext x; rfl

/-- Associativity of shelf homomorphism composition. -/
theorem comp_assoc (h : S₃ →◃ S₄) (g : S₂ →◃ S₃) (f : S₁ →◃ S₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext x; rfl
end Shelf

section Rack
variable {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]

/-- Every shelf homomorphism between racks automatically preserves the inverse left action `◃⁻¹`. -/
@[simp, grind =] theorem map_invAct (f : R₁ →◃ R₂) (x y : R₁) : f (x ◃⁻¹ y) = f x ◃⁻¹ f y := by
  rw [← Rack.left_cancel (f x), ← f.map_act, Rack.act_invAct_eq, Rack.act_invAct_eq]

/-- Every shelf homomorphism between racks intertwines `Rack.selfApplyEquiv`. -/
theorem map_selfApplyEquiv (f : R₁ →◃ R₂) (x : R₁) :
    f (Rack.selfApplyEquiv R₁ x) = Rack.selfApplyEquiv R₂ (f x) := f.map_act

/-- Every shelf homomorphism between racks intertwines `(Rack.selfApplyEquiv _)⁻¹`. -/
theorem map_selfApplyEquiv_symm (f : R₁ →◃ R₂) (x : R₁) :
    f ((Rack.selfApplyEquiv R₁).symm x) = (Rack.selfApplyEquiv R₂).symm (f x) := f.map_invAct x x
end Rack
end ShelfHom

/-- Bundled isomorphism between shelves (and hence between racks or quandles): a bijection `S₁ ≃ S₂`
preserving the shelf operation `◃`. -/
structure ShelfEquiv (S₁ S₂ : Type*) [Shelf S₁] [Shelf S₂] extends S₁ ≃ S₂, S₁ →◃ S₂

/-- Underlying bijection of a `ShelfEquiv`. -/
add_decl_doc ShelfEquiv.toEquiv
/-- Underlying `ShelfHom` of a `ShelfEquiv`. -/
add_decl_doc ShelfEquiv.toShelfHom
/-- Scoped notation `S₁ ≃◃ S₂` for shelf, rack, and quandle isomorphisms. -/
scoped[Quandles] infixl:25 " ≃◃ " => ShelfEquiv

namespace ShelfEquiv
section Shelf
variable {S₁ S₂ S₃ S₄ : Type*} [Shelf S₁] [Shelf S₂] [Shelf S₃] [Shelf S₄]

/-- `EquivLike` instance for `ShelfEquiv`. -/
instance instEquivLike : EquivLike (S₁ ≃◃ S₂) S₁ S₂ where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

/-- `e.toEquiv` coincides with coercing `e : S₁ ≃◃ S₂` to `S₁ ≃ S₂`. -/
@[simp] theorem toEquiv_eq_coe (e : S₁ ≃◃ S₂) : e.toEquiv = e := rfl

/-- Coercion of `(e : S₁ ≃ S₂)` to a function agrees with `e`. -/
@[simp] theorem coe_toEquiv (e : S₁ ≃◃ S₂) : ⇑(e : S₁ ≃ S₂) = e := rfl

/-- Coercion of `e.toShelfHom` to a function agrees with `e`. -/
@[simp] theorem coe_toShelfHom (e : S₁ ≃◃ S₂) : ⇑e.toShelfHom = e := rfl

/-- The `toFun` field of `e : S₁ ≃◃ S₂` agrees with its function coercion. -/
@[simp] theorem toFun_eq_coe (e : S₁ ≃◃ S₂) : e.toFun = e := rfl

/-- Two shelf equivalences are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : S₁ ≃◃ S₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Every shelf equivalence preserves the shelf operation `◃`. -/
@[simp, grind =] theorem map_act (e : S₁ ≃◃ S₂) (x y : S₁) : e (x ◃ y) = e x ◃ e y := e.map_act'

/-- Bijectivity of a shelf equivalence. -/
protected theorem bijective (e : ShelfEquiv S₁ S₂) : Function.Bijective e := EquivLike.bijective e

/-- Injectivity of a shelf equivalence. -/
protected theorem injective (e : ShelfEquiv S₁ S₂) : Function.Injective e := EquivLike.injective e

/-- Surjectivity of a shelf equivalence. -/
protected theorem surjective (e : ShelfEquiv S₁ S₂) : Function.Surjective e :=
  EquivLike.surjective e

/-- Identity shelf equivalence on `S`. -/
@[refl] def refl (S : Type*) [Shelf S] : S ≃◃ S := { Equiv.refl S with map_act' := rfl }

/-- `S ≃◃ S` is inhabited by `ShelfEquiv.refl S`. -/
instance instInhabited (S : Type*) [Shelf S] : Inhabited (S ≃◃ S) := ⟨refl S⟩

/-- Evaluation of the identity shelf equivalence `ShelfEquiv.refl S₁`. -/
@[simp, grind =] theorem refl_apply (x : S₁) : refl S₁ x = x := rfl

/-- Coercion of `ShelfEquiv.refl S₁` to a function is `id`. -/
@[simp] theorem coe_refl : ⇑(refl S₁) = _root_.id := rfl

/-- Underlying shelf homomorphism of `ShelfEquiv.refl S₁` is `ShelfHom.id S₁`. -/
@[simp] theorem toShelfHom_refl : (refl S₁).toShelfHom = ShelfHom.id S₁ := rfl

/-- Inverse shelf equivalence: the set-theoretic inverse of a shelf equivalence preserves `◃`. -/
@[symm] def symm (e : S₁ ≃◃ S₂) : S₂ ≃◃ S₁ :=
  { e.toEquiv.symm with
    map_act' := fun {u v} ↦ e.injective <| by
      change e (e.invFun (u ◃ v)) = e (e.invFun u ◃ e.invFun v); rw [e.map_act]
      exact (e.right_inv (u ◃ v)).trans
        (congrArg₂ Shelf.act (e.right_inv u).symm (e.right_inv v).symm) }

/-- Coercion of `(e : S₁ ≃ S₂).symm` to a function agrees with `e.symm`. -/
@[simp] theorem coe_toEquiv_symm (e : S₁ ≃◃ S₂) : ⇑(e : S₁ ≃ S₂).symm = e.symm := rfl

/-- The `invFun` field of `e : S₁ ≃◃ S₂` agrees with `e.symm`. -/
@[simp] theorem invFun_eq_symm (e : S₁ ≃◃ S₂) : e.invFun = e.symm := rfl

/-- Taking `ShelfEquiv.symm` twice recovers `e`. -/
@[simp, grind =] theorem symm_symm (e : S₁ ≃◃ S₂) : e.symm.symm = e := rfl

/-- Left inverse cancellation `e.symm (e x) = x` for a shelf equivalence. -/
@[simp, grind =] theorem symm_apply_apply (e : S₁ ≃◃ S₂) (x : S₁) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

/-- Right inverse cancellation `e (e.symm y) = y` for a shelf equivalence. -/
@[simp, grind =] theorem apply_symm_apply (e : S₁ ≃◃ S₂) (y : S₂) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

/-- Inverse of the identity shelf equivalence is itself. -/
@[simp] theorem refl_symm : (refl S₁).symm = refl S₁ := rfl

/-- Characterization of `e.symm x = y` as `x = e y`. -/
theorem symm_apply_eq (e : S₁ ≃◃ S₂) {x : S₂} {y : S₁} : e.symm x = y ↔ x = e y :=
  e.toEquiv.symm_apply_eq

/-- Characterization of `y = e.symm x` as `e y = x`. -/
theorem eq_symm_apply (e : S₁ ≃◃ S₂) {x : S₂} {y : S₁} : y = e.symm x ↔ e y = x :=
  e.toEquiv.eq_symm_apply

/-- Composition of shelf equivalences in diagram order (`(e₁.trans e₂) x = e₂ (e₁ x)`). -/
@[trans] def trans (e₁ : S₁ ≃◃ S₂) (e₂ : S₂ ≃◃ S₃) : S₁ ≃◃ S₃ :=
  { e₁.toEquiv.trans e₂.toEquiv with map_act' := by simp }

/-- Evaluation of the composite shelf equivalence `e₁.trans e₂`. -/
@[simp, grind =] theorem trans_apply (e₁ : S₁ ≃◃ S₂) (e₂ : S₂ ≃◃ S₃) (x : S₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Function coercion of `e₁.trans e₂` is `e₂ ∘ e₁`. -/
@[simp] theorem coe_trans (e₁ : S₁ ≃◃ S₂) (e₂ : S₂ ≃◃ S₃) : ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- Underlying shelf homomorphism of `e₁.trans e₂` is `e₂.toShelfHom.comp e₁.toShelfHom`. -/
@[simp] theorem toShelfHom_trans (e₁ : S₁ ≃◃ S₂) (e₂ : S₂ ≃◃ S₃) :
    (e₁.trans e₂).toShelfHom = e₂.toShelfHom.comp e₁.toShelfHom := rfl

/-- Evaluation of `(e₁.trans e₂).symm` on `z : S₃`. -/
@[simp] theorem symm_trans_apply (e₁ : S₁ ≃◃ S₂) (e₂ : S₂ ≃◃ S₃) (z : S₃) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-- Right identity law for `ShelfEquiv.trans`. -/
@[simp, grind =] theorem trans_refl (e : S₁ ≃◃ S₂) : e.trans (refl S₂) = e := by ext x; rfl

/-- Left identity law for `ShelfEquiv.trans`. -/
@[simp, grind =] theorem refl_trans (e : S₁ ≃◃ S₂) : (refl S₁).trans e = e := by ext x; rfl

/-- Associativity of `ShelfEquiv.trans`. -/
theorem trans_assoc (e₁ : S₁ ≃◃ S₂) (e₂ : S₂ ≃◃ S₃) (e₃ : S₃ ≃◃ S₄) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext x; rfl

/-- Composing `e.symm` followed by `e` yields `ShelfEquiv.refl S₂`. -/
@[simp, grind =] theorem symm_trans_self (e : S₁ ≃◃ S₂) : e.symm.trans e = refl S₂ := by
  ext x; simp

/-- Composing `e` followed by `e.symm` yields `ShelfEquiv.refl S₁`. -/
@[simp, grind =] theorem self_trans_symm (e : S₁ ≃◃ S₂) : e.trans e.symm = refl S₁ := by
  ext x; simp

/-- Every bijective shelf homomorphism upgrades to a `ShelfEquiv`. -/
noncomputable def ofBijective (f : S₁ →◃ S₂) (hf : Function.Bijective f) : S₁ ≃◃ S₂ :=
  { Equiv.ofBijective f hf with map_act' := f.map_act }

/-- Evaluation of `ShelfEquiv.ofBijective f hf`. -/
@[simp, grind =] theorem ofBijective_apply (f : S₁ →◃ S₂) (hf : Function.Bijective f) (x : S₁) :
    ofBijective f hf x = f x := rfl

/-- Function coercion of `ShelfEquiv.ofBijective f hf` agrees with `f`. -/
@[simp] theorem coe_ofBijective (f : S₁ →◃ S₂) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl

/-- Underlying shelf homomorphism of `ShelfEquiv.ofBijective f hf` is `f`. -/
@[simp] theorem toShelfHom_ofBijective (f : S₁ →◃ S₂) (hf : Function.Bijective f) :
    (ofBijective f hf).toShelfHom = f := by ext x; rfl
end Shelf

section Rack
variable {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
/-- Every shelf equivalence between racks preserves the inverse left action `◃⁻¹`. -/
@[simp, grind =] theorem map_invAct (e : R₁ ≃◃ R₂) (x y : R₁) : e (x ◃⁻¹ y) = e x ◃⁻¹ e y :=
  e.toShelfHom.map_invAct x y
end Rack

section AutGroup
variable {S : Type*} [Shelf S]

/-- Automorphism group structure on `S ≃◃ S` under composition (`(e₁ * e₂) x = e₁ (e₂ x)`). -/
instance instGroup : Group (S ≃◃ S) where
  mul e₁ e₂ := e₂.trans e₁; one := refl S; inv := symm
  mul_assoc _ _ _ := rfl; one_mul _ := rfl; mul_one _ := rfl; inv_mul_cancel := self_trans_symm

/-- Evaluation of the identity automorphism `1 : S ≃◃ S`. -/
@[simp, grind =] theorem one_apply (x : S) : (1 : S ≃◃ S) x = x := rfl

/-- Evaluation of a product `e₁ * e₂` in the automorphism group `S ≃◃ S`. -/
@[simp, grind =] theorem mul_apply (e₁ e₂ : S ≃◃ S) (x : S) : (e₁ * e₂) x = e₁ (e₂ x) := rfl

/-- Definitional identity `1 = ShelfEquiv.refl S` in `S ≃◃ S`. -/
theorem one_def : (1 : S ≃◃ S) = refl S := rfl

/-- Definitional multiplication formula `e₁ * e₂ = e₂.trans e₁` in `S ≃◃ S`. -/
theorem mul_def (e₁ e₂ : S ≃◃ S) : e₁ * e₂ = e₂.trans e₁ := rfl

/-- Group inversion in `S ≃◃ S` coincides with `ShelfEquiv.symm`. -/
theorem inv_eq_symm (e : S ≃◃ S) : e⁻¹ = e.symm := rfl

/-- Evaluation of the group inverse `e⁻¹` in `S ≃◃ S`. -/
@[simp] theorem inv_apply (e : S ≃◃ S) (x : S) : e⁻¹ x = e.symm x := rfl

/-- Evaluation `e⁻¹ (e x) = x` for a shelf automorphism `e`. -/
@[grind =] theorem inv_apply_self (e : S ≃◃ S) (x : S) : e⁻¹ (e x) = x :=
  e.symm_apply_apply x

/-- Evaluation `e (e⁻¹ x) = x` for a shelf automorphism `e`. -/
@[grind =] theorem apply_inv_self (e : S ≃◃ S) (x : S) : e (e⁻¹ x) = x :=
  e.apply_symm_apply x

variable (S) in
/-- Faithful group homomorphism embedding shelf automorphisms `S ≃◃ S` into `Equiv.Perm S`. -/
def toPermHom : (S ≃◃ S) →* Equiv.Perm S where
  toFun e := e.toEquiv; map_one' := rfl; map_mul' _ _ := rfl

/-- Evaluation of `ShelfEquiv.toPermHom S e` on `x : S`. -/
@[simp, grind =] theorem toPermHom_apply (e : S ≃◃ S) (x : S) : toPermHom S e x = e x := rfl

variable (S) in
/-- `ShelfEquiv.toPermHom` is injective. -/
theorem toPermHom_injective : Function.Injective (toPermHom S) :=
  fun _ _ h ↦ ext fun x ↦ Equiv.congr_fun h x

/-- Canonical action of the shelf automorphism group `S ≃◃ S` on `S` by evaluation. -/
instance instMulAction : MulAction (S ≃◃ S) S where
  smul e x := e x; one_smul _ := rfl; mul_smul _ _ _ := rfl

/-- Action of `e : S ≃◃ S` on `x : S` is evaluation `e x`. -/
@[simp, grind =] theorem smul_def (e : S ≃◃ S) (x : S) : e • x = e x := rfl

/-- The action of `S ≃◃ S` on `S` is faithful. -/
instance instFaithfulSMul : FaithfulSMul (S ≃◃ S) S := ⟨fun h ↦ ext h⟩
end AutGroup
end ShelfEquiv

/-! ### Trivial Quandle, Direct Products, and Dihedral/Conjugation Helpers -/

namespace Shelf

/-- Type wrapper equipping any type `X` with the trivial quandle structure `x ◃ y = y`. -/
@[ext] structure Trivial (X : Type*) where
  /-- Wraps an element of `X` into `Shelf.Trivial X`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace Trivial
variable {X Y Z : Type*}

/-- Canonical bijection between `Shelf.Trivial X` and `X`. -/
def equiv (X : Type*) : Trivial X ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Shelf.Trivial.equiv X`. -/
@[simp, grind =] theorem equiv_apply (x : Trivial X) : equiv X x = x.val := rfl

/-- Evaluation of `(Shelf.Trivial.equiv X).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv X).symm x = ofVal x := rfl

/-- Trivial quandle structure on `Shelf.Trivial X` with `x ◃ y = y` and `x ◃⁻¹ y = y`. -/
instance instQuandle : Quandle (Trivial X) where
  act _ y := y; self_distrib := rfl; invAct _ y := y
  left_inv _ _ := rfl; right_inv _ _ := rfl; fix := rfl

/-- Forward action on `Shelf.Trivial X` is projection `x ◃ y = y`. -/
@[simp, grind =] theorem act_eq (x y : Trivial X) : x ◃ y = y := rfl

/-- Inverse action on `Shelf.Trivial X` is projection `x ◃⁻¹ y = y`. -/
@[simp, grind =] theorem invAct_eq (x y : Trivial X) : x ◃⁻¹ y = y := rfl

/-- `Shelf.Trivial X` is nonempty whenever `X` is nonempty. -/
instance instNonempty [h : Nonempty X] : Nonempty (Trivial X) := h.map ofVal

/-- `Shelf.Trivial X` is inhabited whenever `X` is inhabited. -/
instance instInhabited [Inhabited X] : Inhabited (Trivial X) := ⟨ofVal default⟩

/-- `Shelf.Trivial X` is a subsingleton whenever `X` is a subsingleton. -/
instance instSubsingleton [Subsingleton X] : Subsingleton (Trivial X) :=
  (equiv X).injective.subsingleton

/-- `Shelf.Trivial X` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (Trivial X) :=
  (equiv X).symm.injective.nontrivial

/-- `Shelf.Trivial X` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (Trivial X) := Finite.of_equiv X (equiv X).symm

/-- `Shelf.Trivial X` carries a canonical `Fintype` structure whenever `X` does. -/
instance instFintype [Fintype X] : Fintype (Trivial X) := Fintype.ofEquiv X (equiv X).symm

/-- Every map of types `f : X → Y` is a shelf homomorphism `Shelf.Trivial X →◃ Shelf.Trivial Y`. -/
def map (f : X → Y) : Trivial X →◃ Trivial Y := ⟨fun x ↦ ofVal (f x.val), rfl⟩

/-- Evaluation of `Shelf.Trivial.map f`. -/
@[simp, grind =] theorem map_apply (f : X → Y) (x : Trivial X) : map f x = ofVal (f x.val) := rfl

/-- Underlying value of `Shelf.Trivial.map f x`. -/
@[simp] theorem val_map (f : X → Y) (x : Trivial X) : (map f x).val = f x.val := rfl

/-- `Shelf.Trivial.map` preserves the identity function. -/
@[simp] theorem map_id : map (_root_.id : X → X) = ShelfHom.id (Trivial X) := by ext x; rfl

/-- Functoriality of `Shelf.Trivial.map` under function composition. -/
theorem map_comp (g : Y → Z) (f : X → Y) : map (g ∘ f) = (map g).comp (map f) := by ext x; rfl

/-- Every equivalence `e : X ≃ Y` induces a shelf isomorphism `Trivial X ≃◃ Trivial Y`. -/
def mapEquiv (e : X ≃ Y) : Trivial X ≃◃ Trivial Y :=
  { (equiv X).trans (e.trans (equiv Y).symm) with map_act' := rfl }

/-- Evaluation of `Shelf.Trivial.mapEquiv e`. -/
@[simp, grind =] theorem mapEquiv_apply (e : X ≃ Y) (x : Trivial X) :
    mapEquiv e x = ofVal (e x.val) := rfl

/-- Evaluation of `(Shelf.Trivial.mapEquiv e).symm`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (e : X ≃ Y) (y : Trivial Y) :
    (mapEquiv e).symm y = ofVal (e.symm y.val) := rfl
end Trivial

/-- Coordinatewise shelf structure on a binary Cartesian product `S₁ × S₂`. -/
instance instProd {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] : Shelf (S₁ × S₂) where
  act p q := (p.1 ◃ q.1, p.2 ◃ q.2); self_distrib := Prod.ext self_distrib self_distrib

/-- First coordinate of the product shelf action `p ◃ q`. -/
@[simp, grind =] theorem fst_act {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] (p q : S₁ × S₂) :
    (p ◃ q).1 = p.1 ◃ q.1 := rfl

/-- Second coordinate of the product shelf action `p ◃ q`. -/
@[simp, grind =] theorem snd_act {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] (p q : S₁ × S₂) :
    (p ◃ q).2 = p.2 ◃ q.2 := rfl

/-- Coordinatewise formula for `(x₁, x₂) ◃ (y₁, y₂)` in a product shelf. -/
@[simp, grind =] theorem mk_act_mk {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂]
    (x₁ y₁ : S₁) (x₂ y₂ : S₂) : (x₁, x₂) ◃ (y₁, y₂) = (x₁ ◃ y₁, x₂ ◃ y₂) := rfl

/-- Coordinatewise shelf structure on an indexed direct product `∀ i, S i`. -/
instance instPi {ι : Type*} {S : ι → Type*} [∀ i, Shelf (S i)] : Shelf (∀ i, S i) where
  act f g i := f i ◃ g i; self_distrib := funext fun _ ↦ self_distrib

/-- Coordinate evaluation of the indexed product shelf action `f ◃ g`. -/
@[simp, grind =] theorem pi_act_apply {ι : Type*} {S : ι → Type*} [∀ i, Shelf (S i)]
    (f g : ∀ i, S i) (i : ι) : (f ◃ g) i = f i ◃ g i := rfl
end Shelf

namespace Rack
/-- Coordinatewise rack structure on a binary Cartesian product `R₁ × R₂`. -/
instance instProd {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] : Rack (R₁ × R₂) where
  invAct p q := (p.1 ◃⁻¹ q.1, p.2 ◃⁻¹ q.2)
  left_inv p q := Prod.ext (left_inv p.1 q.1) (left_inv p.2 q.2)
  right_inv p q := Prod.ext (right_inv p.1 q.1) (right_inv p.2 q.2)

/-- First coordinate of the product rack inverse action `p ◃⁻¹ q`. -/
@[simp, grind =] theorem fst_invAct {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (p q : R₁ × R₂) :
    (p ◃⁻¹ q).1 = p.1 ◃⁻¹ q.1 := rfl

/-- Second coordinate of the product rack inverse action `p ◃⁻¹ q`. -/
@[simp, grind =] theorem snd_invAct {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (p q : R₁ × R₂) :
    (p ◃⁻¹ q).2 = p.2 ◃⁻¹ q.2 := rfl

/-- Coordinatewise formula for `(x₁, x₂) ◃⁻¹ (y₁, y₂)` in a product rack. -/
@[simp, grind =] theorem mk_invAct_mk {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
    (x₁ y₁ : R₁) (x₂ y₂ : R₂) : (x₁, x₂) ◃⁻¹ (y₁, y₂) = (x₁ ◃⁻¹ y₁, x₂ ◃⁻¹ y₂) := rfl

/-- Coordinatewise rack structure on an indexed direct product `∀ i, R i`. -/
instance instPi {ι : Type*} {R : ι → Type*} [∀ i, Rack (R i)] : Rack (∀ i, R i) where
  invAct f g i := f i ◃⁻¹ g i
  left_inv f g := funext fun i ↦ left_inv (f i) (g i)
  right_inv f g := funext fun i ↦ right_inv (f i) (g i)

/-- Coordinate evaluation of the indexed product rack inverse action `f ◃⁻¹ g`. -/
@[simp, grind =] theorem pi_invAct_apply {ι : Type*} {R : ι → Type*} [∀ i, Rack (R i)]
    (f g : ∀ i, R i) (i : ι) : (f ◃⁻¹ g) i = f i ◃⁻¹ g i := rfl
end Rack

namespace Quandle
/-- Coordinatewise quandle structure on a binary Cartesian product `Q₁ × Q₂`. -/
instance instProd {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] : Quandle (Q₁ × Q₂) :=
  { fix := Prod.ext fix fix }

/-- Coordinatewise quandle structure on an indexed direct product `∀ i, Q i`. -/
instance instPi {ι : Type*} {Q : ι → Type*} [∀ i, Quandle (Q i)] : Quandle (∀ i, Q i) :=
  { fix := funext fun _ ↦ fix }

/-- Explicit inverse conjugation formula `x ◃⁻¹ y = x⁻¹ * y * x` on `Quandle.Conj G`. -/
@[simp, grind =] theorem conj_invAct_eq {G : Type*} [Group G] (x y : Conj G) :
    x ◃⁻¹ y = ((x : G)⁻¹ * (y : G) * (x : G) : G) := by
  apply (Rack.left_cancel x).mp; rw [Rack.act_invAct_eq, conj_act_eq_conj]; group

namespace Dihedral
/-- Views an element of `Quandle.Dihedral n` in the underlying residue ring `ZMod n`. -/
def toZMod {n : ℕ} (x : Dihedral n) : ZMod n := x

/-- Views a residue class in `ZMod n` as an element of `Quandle.Dihedral n`. -/
def ofZMod {n : ℕ} (x : ZMod n) : Dihedral n := x

/-- Canonical coordinate equivalence between `Quandle.Dihedral n` and `ZMod n`. -/
def equivZMod (n : ℕ) : Dihedral n ≃ ZMod n := ⟨toZMod, ofZMod, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Quandle.Dihedral.equivZMod n`. -/
@[simp, grind =] theorem equivZMod_apply {n : ℕ} (x : Dihedral n) : equivZMod n x = toZMod x := rfl

/-- Evaluation of `(Quandle.Dihedral.equivZMod n).symm`. -/
@[simp, grind =] theorem equivZMod_symm_apply {n : ℕ} (x : ZMod n) :
    (equivZMod n).symm x = ofZMod x := rfl

/-- Left inverse `toZMod (ofZMod x) = x` on `Quandle.Dihedral n`. -/
@[simp, grind =] theorem toZMod_ofZMod {n : ℕ} (x : ZMod n) : toZMod (ofZMod x) = x := rfl

/-- Right inverse `ofZMod (toZMod x) = x` on `Quandle.Dihedral n`. -/
@[simp, grind =] theorem ofZMod_toZMod {n : ℕ} (x : Dihedral n) : ofZMod (toZMod x) = x := rfl

/-- Two elements of `Quandle.Dihedral n` are equal iff their `ZMod n` coordinates agree. -/
@[ext] theorem ext {n : ℕ} {x y : Dihedral n} (h : toZMod x = toZMod y) : x = y := h

@[simp, grind =] theorem toZMod_act {n : ℕ} (x y : Dihedral n) :
    toZMod (x ◃ y) = 2 * toZMod x - toZMod y := rfl

/-- Inverse action on `Quandle.Dihedral n` in `ZMod n` coordinates: `2 * x - y`. -/
@[simp, grind =] theorem toZMod_invAct {n : ℕ} (x y : Dihedral n) :
    toZMod (x ◃⁻¹ y) = 2 * toZMod x - toZMod y := rfl

/-- Forward action on `Dihedral.ofZMod` elements. -/
@[simp, grind =] theorem ofZMod_act {n : ℕ} (x y : ZMod n) :
    ofZMod x ◃ ofZMod y = ofZMod (2 * x - y) := rfl

/-- Inverse action on `Dihedral.ofZMod` elements. -/
@[simp, grind =] theorem ofZMod_invAct {n : ℕ} (x y : ZMod n) :
    ofZMod x ◃⁻¹ ofZMod y = ofZMod (2 * x - y) := rfl

/-- `Quandle.Dihedral n` is always nonempty (`ofZMod 0`). -/
instance instNonempty (n : ℕ) : Nonempty (Dihedral n) := ⟨ofZMod 0⟩

/-- `Quandle.Dihedral n` is inhabited by `ofZMod 0`. -/
instance instInhabited (n : ℕ) : Inhabited (Dihedral n) := ⟨ofZMod 0⟩

/-- `Quandle.Dihedral n` is nontrivial whenever `1 < n` (`Fact (1 < n)`). -/
instance instNontrivial {n : ℕ} [Fact (1 < n)] : Nontrivial (Dihedral n) :=
  (equivZMod n).symm.injective.nontrivial

/-- `Quandle.Dihedral n` carries a canonical `Fintype` structure when `[NeZero n]`. -/
instance instFintype (n : ℕ) [NeZero n] : Fintype (Dihedral n) :=
  Fintype.ofEquiv (ZMod n) (equivZMod n).symm

/-- `Quandle.Dihedral n` carries decidable equality inherited from `ZMod n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (Dihedral n) := (equivZMod n).decidableEq
end Dihedral
end Quandle

namespace ShelfHom
/-- First projection `S₁ × S₂ →◃ S₁` from a product of shelves. -/
def fst (S₁ S₂ : Type*) [Shelf S₁] [Shelf S₂] : S₁ × S₂ →◃ S₁ := ⟨Prod.fst, rfl⟩

/-- Second projection `S₁ × S₂ →◃ S₂` from a product of shelves. -/
def snd (S₁ S₂ : Type*) [Shelf S₁] [Shelf S₂] : S₁ × S₂ →◃ S₂ := ⟨Prod.snd, rfl⟩

/-- Evaluation of the first projection `ShelfHom.fst S₁ S₂`. -/
@[simp, grind =] theorem fst_apply {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] (p : S₁ × S₂) :
    fst S₁ S₂ p = p.1 := rfl

/-- Evaluation of the second projection `ShelfHom.snd S₁ S₂`. -/
@[simp, grind =] theorem snd_apply {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] (p : S₁ × S₂) :
    snd S₁ S₂ p = p.2 := rfl

/-- Product of two shelf homomorphisms with common domain `T →◃ S₁ × S₂`. -/
def prod {T S₁ S₂ : Type*} [Shelf T] [Shelf S₁] [Shelf S₂]
    (f : T →◃ S₁) (g : T →◃ S₂) : T →◃ S₁ × S₂ := ⟨fun x ↦ (f x, g x), Prod.ext f.map_act g.map_act⟩

/-- Evaluation of the product shelf homomorphism `f.prod g`. -/
@[simp, grind =] theorem prod_apply {T S₁ S₂ : Type*} [Shelf T] [Shelf S₁] [Shelf S₂]
    (f : T →◃ S₁) (g : T →◃ S₂) (x : T) : f.prod g x = (f x, g x) := rfl

/-- First projection of `f.prod g` recovers `f`. -/
@[simp] theorem fst_comp_prod {T S₁ S₂ : Type*} [Shelf T] [Shelf S₁] [Shelf S₂]
    (f : T →◃ S₁) (g : T →◃ S₂) : (fst S₁ S₂).comp (f.prod g) = f := by ext x; rfl

/-- Second projection of `f.prod g` recovers `g`. -/
@[simp] theorem snd_comp_prod {T S₁ S₂ : Type*} [Shelf T] [Shelf S₁] [Shelf S₂]
    (f : T →◃ S₁) (g : T →◃ S₂) : (snd S₁ S₂).comp (f.prod g) = g := by ext x; rfl

/-- Evaluation at `i` as a shelf homomorphism `(∀ j, S j) →◃ S i`. -/
def piEval {ι : Type*} (S : ι → Type*) [∀ j, Shelf (S j)] (i : ι) : (∀ j, S j) →◃ S i :=
  ⟨fun f ↦ f i, rfl⟩

/-- Evaluation of the coordinate projection `ShelfHom.piEval S i`. -/
@[simp, grind =] theorem piEval_apply {ι : Type*} (S : ι → Type*) [∀ j, Shelf (S j)]
    (i : ι) (f : ∀ j, S j) : piEval S i f = f i := rfl

/-- Universal shelf homomorphism into an indexed direct product `T →◃ ∀ i, S i`. -/
def pi {ι T : Type*} {S : ι → Type*} [Shelf T] [∀ i, Shelf (S i)]
    (f : ∀ i, T →◃ S i) : T →◃ ∀ i, S i := ⟨fun x i ↦ f i x, funext fun i ↦ (f i).map_act⟩

/-- Coordinate evaluation of the universal product homomorphism `ShelfHom.pi f`. -/
@[simp, grind =] theorem pi_apply {ι T : Type*} {S : ι → Type*} [Shelf T] [∀ i, Shelf (S i)]
    (f : ∀ i, T →◃ S i) (x : T) (i : ι) : pi f x i = f i x := rfl

/-- Composing `ShelfHom.pi f` with `ShelfHom.piEval S i` recovers `f i`. -/
@[simp] theorem piEval_comp_pi {ι T : Type*} {S : ι → Type*} [Shelf T] [∀ i, Shelf (S i)]
    (f : ∀ i, T →◃ S i) (i : ι) : (piEval S i).comp (pi f) = f i := by ext x; rfl
end ShelfHom

/-! ### Special Classes of Shelves and Racks, and Inner Automorphisms -/

namespace Shelf
/-- A shelf `S` is trivial if left action by every element is the identity (`x ◃ y = y`). -/
def IsTrivial (S : Type*) [Shelf S] : Prop := ∀ x y : S, x ◃ y = y

/-- Characterization of `Shelf.IsTrivial S` as `∀ x y : S, x ◃ y = y`. -/
@[simp, grind =] theorem isTrivial_iff {S : Type*} [Shelf S] :
    IsTrivial S ↔ ∀ x y : S, x ◃ y = y := Iff.rfl

/-- Every `Shelf.Trivial X` is a trivial shelf. -/
theorem Trivial.isTrivial (X : Type*) : IsTrivial (Trivial X) := fun _ _ ↦ rfl

/-- Triviality descends along surjective shelf homomorphisms. -/
theorem IsTrivial.of_surjective {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂]
    (h : IsTrivial S₁) (f : S₁ →◃ S₂) (hf : Function.Surjective f) : IsTrivial S₂ := by
  intro u v; obtain ⟨x, rfl⟩ := hf u; obtain ⟨y, rfl⟩ := hf v; rw [← f.map_act, h x y]

/-- Triviality is invariant under shelf equivalence. -/
theorem isTrivial_congr {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] (e : S₁ ≃◃ S₂) :
    IsTrivial S₁ ↔ IsTrivial S₂ :=
  ⟨fun h ↦ h.of_surjective e.toShelfHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toShelfHom e.symm.surjective⟩

/-- Every trivial rack is involutory. -/
theorem IsTrivial.isInvolutory {R : Type*} [Rack R] (h : IsTrivial R) : Rack.IsInvolutory R :=
  fun x y ↦ by rw [h x y, h x y]

/-- Every trivial rack is medial (abelian). -/
theorem IsTrivial.isAbelian {R : Type*} [Rack R] (h : IsTrivial R) : Rack.IsAbelian R :=
  fun x y z w ↦ by simp only [h x y, h z w, h x z, h y w]
end Shelf

namespace Rack
/-- Characterization of trivial racks via the inverse left action `◃⁻¹`. -/
theorem isTrivial_iff_invAct {R : Type*} [Rack R] :
    Shelf.IsTrivial R ↔ ∀ x y : R, x ◃⁻¹ y = y :=
  ⟨fun h x y ↦ by rw [← left_cancel x, act_invAct_eq, h x y],
    fun h x y ↦ by rw [← left_cancel_inv x, invAct_act_eq, h x y]⟩

/-- Characterization of `Rack.IsInvolutory R` as `∀ x y : R, x ◃ (x ◃ y) = y`. -/
@[simp, grind =] theorem isInvolutory_iff {R : Type*} [Rack R] :
    IsInvolutory R ↔ ∀ x y : R, x ◃ (x ◃ y) = y := Iff.rfl

/-- A rack is involutory iff its forward and inverse actions coincide (`x ◃⁻¹ y = x ◃ y`). -/
theorem isInvolutory_iff_invAct_eq_act {R : Type*} [Rack R] :
    IsInvolutory R ↔ ∀ x y : R, x ◃⁻¹ y = x ◃ y :=
  ⟨involutory_invAct_eq_act, fun h x y ↦ by rw [← h x (x ◃ y), invAct_act_eq]⟩

/-- Involutivity descends along surjective shelf homomorphisms between racks. -/
theorem IsInvolutory.of_surjective {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
    (h : IsInvolutory R₁) (f : R₁ →◃ R₂) (hf : Function.Surjective f) : IsInvolutory R₂ := by
  intro u v; obtain ⟨x, rfl⟩ := hf u; obtain ⟨y, rfl⟩ := hf v; rw [← f.map_act, ← f.map_act, h x y]

/-- Involutivity is invariant under rack equivalence. -/
theorem isInvolutory_congr {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (e : R₁ ≃◃ R₂) :
    IsInvolutory R₁ ↔ IsInvolutory R₂ :=
  ⟨fun h ↦ h.of_surjective e.toShelfHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toShelfHom e.symm.surjective⟩

/-- Characterization of `Rack.IsAbelian R` via the medial identity. -/
@[simp, grind =] theorem isAbelian_iff {R : Type*} [Rack R] :
    IsAbelian R ↔ ∀ x y z w : R, (x ◃ y) ◃ z ◃ w = (x ◃ z) ◃ y ◃ w := Iff.rfl

/-- Mediality (`Rack.IsAbelian`) descends along surjective shelf homomorphisms between racks. -/
theorem IsAbelian.of_surjective {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
    (h : IsAbelian R₁) (f : R₁ →◃ R₂) (hf : Function.Surjective f) : IsAbelian R₂ := by
  intro a b c d
  obtain ⟨x, rfl⟩ := hf a; obtain ⟨y, rfl⟩ := hf b; obtain ⟨z, rfl⟩ := hf c; obtain ⟨w, rfl⟩ := hf d
  simp only [← f.map_act, h x y z w]

/-- Mediality (`Rack.IsAbelian`) is invariant under rack equivalence. -/
theorem isAbelian_congr {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (e : R₁ ≃◃ R₂) :
    IsAbelian R₁ ↔ IsAbelian R₂ :=
  ⟨fun h ↦ h.of_surjective e.toShelfHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toShelfHom e.symm.surjective⟩

/-- A rack `R` is faithful if the left-translation assignment `x ↦ (x ◃ ·)` is injective. -/
def IsFaithful (R : Type*) [Rack R] : Prop := Function.Injective (Shelf.act : R → R → R)

/-- Definitional unfolding of `Rack.IsFaithful`. -/
theorem isFaithful_def (R : Type*) [Rack R] :
    IsFaithful R = Function.Injective (Shelf.act : R → R → R) := rfl

/-- Characterization of `Rack.IsFaithful R` by injectivity of left translations. -/
@[simp, grind =] theorem isFaithful_iff {R : Type*} [Rack R] :
    IsFaithful R ↔ ∀ x y : R, (∀ z : R, x ◃ z = y ◃ z) → x = y := by
  simp only [IsFaithful, Function.Injective, funext_iff]

/-- Faithfulness is invariant under rack equivalence. -/
theorem isFaithful_congr {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (e : R₁ ≃◃ R₂) :
    IsFaithful R₁ ↔ IsFaithful R₂ := by
  rw [isFaithful_iff, isFaithful_iff]
  refine ⟨fun h u v huv ↦ e.symm.injective (h _ _ fun z ↦ e.injective ?_),
    fun h x y hxy ↦ e.injective (h _ _ fun w ↦ ?_)⟩
  · simpa only [e.map_act, e.apply_symm_apply] using huv (e z)
  · simpa only [e.map_act, e.apply_symm_apply] using congrArg e (hxy (e.symm w))

/-- Elementary inner automorphism `L_x : R ≃◃ R` sending `y ↦ x ◃ y`, with inverse `y ↦ x ◃⁻¹ y`. -/
def innerAut {R : Type*} [Rack R] (x : R) : R ≃◃ R := ⟨act' x, self_distrib⟩

/-- Definitional unfolding of `Rack.innerAut`. -/
theorem innerAut_def {R : Type*} [Rack R] (x : R) :
    innerAut x = { toEquiv := act' x, map_act' := self_distrib } := rfl

/-- Evaluation of the elementary inner automorphism `Rack.innerAut x`. -/
@[simp, grind =] theorem innerAut_apply {R : Type*} [Rack R] (x y : R) : innerAut x y = x ◃ y := rfl

/-- Evaluation of `(Rack.innerAut x).symm` as `x ◃⁻¹ y`. -/
@[simp, grind =] theorem innerAut_symm_apply {R : Type*} [Rack R] (x y : R) :
    (innerAut x).symm y = x ◃⁻¹ y := rfl

/-- Evaluation of `(Rack.innerAut x)⁻¹` as `x ◃⁻¹ y`. -/
@[simp] theorem innerAut_inv_apply {R : Type*} [Rack R] (x y : R) :
    (innerAut x)⁻¹ y = x ◃⁻¹ y := rfl

/-- Conjugating `innerAut x` by any rack automorphism `α : R ≃◃ R` yields `innerAut (α x)`. -/
theorem conj_innerAut {R : Type*} [Rack R] (α : R ≃◃ R) (x : R) :
    α * innerAut x * α⁻¹ = innerAut (α x) := by ext z; simp

/-- Self-distributivity in `R ≃◃ R` expressed via conjugation of `innerAut`. -/
theorem innerAut_act {R : Type*} [Rack R] (x y : R) :
    innerAut (x ◃ y) = innerAut x * innerAut y * (innerAut x)⁻¹ :=
  (conj_innerAut (innerAut x) y).symm

/-- Canonical rack homomorphism `R →◃ Quandle.Conj (R ≃◃ R)` sending `x` to `innerAut x`. -/
def innerAutHom (R : Type*) [Rack R] : R →◃ Quandle.Conj (R ≃◃ R) :=
  ⟨innerAut, fun {x y} ↦ innerAut_act x y⟩

/-- Evaluation of `Rack.innerAutHom R` at `x : R`. -/
@[simp, grind =] theorem innerAutHom_apply {R : Type*} [Rack R] (x : R) :
    innerAutHom R x = innerAut x := rfl

/-- A rack is involutory iff every elementary inner automorphism satisfies `innerAut x ^ 2 = 1`. -/
theorem isInvolutory_iff_innerAut_sq_eq_one {R : Type*} [Rack R] :
    IsInvolutory R ↔ ∀ x : R, innerAut x ^ 2 = 1 := by
  simp only [isInvolutory_iff, sq, ShelfEquiv.ext_iff, ShelfEquiv.mul_apply, innerAut_apply,
    ShelfEquiv.one_apply]

/-- A rack is faithful iff `Rack.innerAut : R → (R ≃◃ R)` is injective. -/
theorem isFaithful_iff_injective_innerAut {R : Type*} [Rack R] :
    IsFaithful R ↔ Function.Injective (innerAut : R → R ≃◃ R) := by
  simp only [isFaithful_iff, Function.Injective, ShelfEquiv.ext_iff, innerAut_apply]

/-- The inner automorphism subgroup `Inn(R) ≤ R ≃◃ R` generated by `{innerAut x | x : R}`. -/
def innerAutSubgroup (R : Type*) [Rack R] : Subgroup (R ≃◃ R) :=
  Subgroup.closure (Set.range innerAut)

/-- Definitional unfolding of `Rack.innerAutSubgroup`. -/
theorem innerAutSubgroup_def (R : Type*) [Rack R] :
    innerAutSubgroup R = Subgroup.closure (Set.range innerAut) := rfl

/-- Every elementary inner automorphism `innerAut x` belongs to `innerAutSubgroup R`. -/
theorem innerAut_mem_innerAutSubgroup {R : Type*} [Rack R] (x : R) :
    innerAut x ∈ innerAutSubgroup R := Subgroup.subset_closure ⟨x, rfl⟩

/-- The inner automorphism subgroup `innerAutSubgroup R` is normal in `R ≃◃ R`. -/
instance innerAutSubgroup_normal (R : Type*) [Rack R] : (innerAutSubgroup R).Normal where
  conj_mem g hg α := by
    induction hg using Subgroup.closure_induction with
    | mem u hu => obtain ⟨x, rfl⟩ := hu; rw [conj_innerAut]; exact innerAut_mem_innerAutSubgroup _
    | one => simp
    | mul u v _ _ ihu ihv =>
      exact (show α * (u * v) * α⁻¹ = (α * u * α⁻¹) * (α * v * α⁻¹) by group) ▸
        Subgroup.mul_mem _ ihu ihv
    | inv u _ ihu =>
      exact (show α * u⁻¹ * α⁻¹ = (α * u * α⁻¹)⁻¹ by group) ▸ Subgroup.inv_mem _ ihu

/-- Every shelf homomorphism `f : R₁ →◃ R₂` intertwines every element of `innerAutSubgroup R₁` with
some element of `innerAutSubgroup R₂`. -/
theorem exists_innerAutSubgroup_map {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
    (f : R₁ →◃ R₂) {g : R₁ ≃◃ R₁} (hg : g ∈ innerAutSubgroup R₁) :
    ∃ g' ∈ innerAutSubgroup R₂, ∀ z : R₁, f (g z) = g' (f z) := by
  induction hg using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨x, rfl⟩ := hu
    exact ⟨innerAut (f x), innerAut_mem_innerAutSubgroup (f x), fun _ ↦ f.map_act⟩
  | one => exact ⟨1, Subgroup.one_mem _, fun _ ↦ rfl⟩
  | mul _ _ _ _ ihu ihv =>
    obtain ⟨u', hu'm, hu'⟩ := ihu; obtain ⟨v', hv'm, hv'⟩ := ihv
    exact ⟨u' * v', Subgroup.mul_mem _ hu'm hv'm, fun z ↦ by simp [hu', hv']⟩
  | inv u _ ihu =>
    obtain ⟨u', hu'm, hu'⟩ := ihu
    refine ⟨u'⁻¹, Subgroup.inv_mem _ hu'm, fun z ↦ u'.injective ?_⟩
    rw [ShelfEquiv.apply_inv_self, ← hu' (u⁻¹ z), ShelfEquiv.apply_inv_self]

/-- A rack `R` is connected (indecomposable) if `R` is nonempty and `Rack.innerAutSubgroup R` acts
pretransitively on `R`. -/
def IsConnected (R : Type*) [Rack R] : Prop :=
  Nonempty R ∧ MulAction.IsPretransitive (innerAutSubgroup R) R

/-- Definitional unfolding of `Rack.IsConnected`. -/
theorem isConnected_def (R : Type*) [Rack R] :
    IsConnected R = (Nonempty R ∧ MulAction.IsPretransitive (innerAutSubgroup R) R) := rfl

/-- Characterization of `Rack.IsConnected R` by nonemptiness and `Inn(R)`-transitivity. -/
@[simp, grind =] theorem isConnected_iff {R : Type*} [Rack R] :
    IsConnected R ↔ Nonempty R ∧ ∀ x y : R, ∃ g : innerAutSubgroup R, g • x = y :=
  and_congr_right fun _ ↦ ⟨fun h ↦ h.exists_smul_eq, fun h ↦ ⟨h⟩⟩

/-- A rack `R` is homogeneous if `R` is nonempty and `R ≃◃ R` acts pretransitively on `R`. -/
def IsHomogeneous (R : Type*) [Rack R] : Prop :=
  Nonempty R ∧ MulAction.IsPretransitive (R ≃◃ R) R

/-- Definitional unfolding of `Rack.IsHomogeneous`. -/
theorem isHomogeneous_def (R : Type*) [Rack R] :
    IsHomogeneous R = (Nonempty R ∧ MulAction.IsPretransitive (R ≃◃ R) R) := rfl

/-- Characterization of `Rack.IsHomogeneous R` by nonemptiness and `Aut(R)`-transitivity. -/
@[simp, grind =] theorem isHomogeneous_iff {R : Type*} [Rack R] :
    IsHomogeneous R ↔ Nonempty R ∧ ∀ x y : R, ∃ α : R ≃◃ R, α x = y :=
  and_congr_right fun _ ↦ ⟨fun h x y ↦ h.exists_smul_eq x y, fun h ↦ ⟨h⟩⟩

/-- Every connected rack is homogeneous (`Inn(R) ≤ Aut(R)`). -/
theorem IsConnected.isHomogeneous {R : Type*} [Rack R] (h : IsConnected R) : IsHomogeneous R := by
  rw [isConnected_iff] at h
  exact isHomogeneous_iff.mpr ⟨h.1, fun x y ↦ let ⟨g, hg⟩ := h.2 x y; ⟨g.val, hg⟩⟩

/-- Connectedness descends along surjective shelf homomorphisms between racks. -/
theorem IsConnected.of_surjective {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
    (h : IsConnected R₁) (f : R₁ →◃ R₂) (hf : Function.Surjective f) : IsConnected R₂ := by
  rw [isConnected_iff] at h ⊢; refine ⟨h.1.map f, fun u v ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf u; obtain ⟨y, rfl⟩ := hf v
  obtain ⟨⟨g, hg⟩, hxy⟩ := h.2 x y; obtain ⟨g', hg'm, hg'⟩ := exists_innerAutSubgroup_map f hg
  exact ⟨⟨g', hg'm⟩, (hg' x).symm.trans (congrArg f hxy)⟩

/-- Connectedness is invariant under rack equivalence. -/
theorem isConnected_congr {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (e : R₁ ≃◃ R₂) :
    IsConnected R₁ ↔ IsConnected R₂ :=
  ⟨fun h ↦ h.of_surjective e.toShelfHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toShelfHom e.symm.surjective⟩

/-- Homogeneity is invariant under rack equivalence. -/
theorem isHomogeneous_congr {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (e : R₁ ≃◃ R₂) :
    IsHomogeneous R₁ ↔ IsHomogeneous R₂ := by
  simp only [isHomogeneous_iff]
  refine ⟨fun ⟨hne, htr⟩ ↦ ⟨hne.map e, fun u v ↦ ?_⟩,
    fun ⟨hne, htr⟩ ↦ ⟨hne.map e.symm, fun x y ↦ ?_⟩⟩
  · obtain ⟨α, hα⟩ := htr (e.symm u) (e.symm v); exact ⟨e.symm.trans (α.trans e), by simp [hα]⟩
  · obtain ⟨β, hβ⟩ := htr (e x) (e y); exact ⟨e.trans (β.trans e.symm), by simp [hβ]⟩

/-- Every element of `innerAutSubgroup (Shelf.Trivial X)` acts trivially on `Shelf.Trivial X`. -/
theorem innerAutSubgroup_trivial_smul {X : Type*}
    (g : innerAutSubgroup (Shelf.Trivial X)) (y : Shelf.Trivial X) : g • y = y := by
  obtain ⟨g, hg⟩ := g; suffices h : g = 1 by change g y = y; rw [h]; rfl
  induction hg using Subgroup.closure_induction with
  | mem u hu => obtain ⟨x, rfl⟩ := hu; ext z; rfl
  | one => rfl
  | mul _ _ _ _ ihu ihv => rw [ihu, ihv, mul_one]
  | inv _ _ ihu => rw [ihu, inv_one]

/-- A trivial quandle `Shelf.Trivial X` is faithful iff `X` has at most one element. -/
theorem isFaithful_trivial_iff_subsingleton {X : Type*} :
    IsFaithful (Shelf.Trivial X) ↔ Subsingleton X := by
  rw [isFaithful_iff]
  exact ⟨fun h ↦ ⟨fun x y ↦ congrArg Shelf.Trivial.val (h (.ofVal x) (.ofVal y) fun _ ↦ rfl)⟩,
    fun _ x y _ ↦ Subsingleton.elim x y⟩

/-- A trivial quandle `Shelf.Trivial X` is connected iff `Nonempty X ∧ Subsingleton X`. -/
theorem isConnected_trivial_iff {X : Type*} :
    IsConnected (Shelf.Trivial X) ↔ Nonempty X ∧ Subsingleton X := by
  rw [isConnected_iff]
  refine ⟨fun ⟨hne, htr⟩ ↦ ⟨hne.map Shelf.Trivial.val, ⟨fun x y ↦ ?_⟩⟩,
    fun ⟨hne, _⟩ ↦ ⟨hne.map Shelf.Trivial.ofVal, fun x y ↦ ⟨1, Subsingleton.elim x y⟩⟩⟩
  obtain ⟨g, hg⟩ := htr (.ofVal x) (.ofVal y)
  rw [innerAutSubgroup_trivial_smul] at hg; exact congrArg Shelf.Trivial.val hg
end Rack

namespace Quandle
/-- For every `n : ℕ`, the dihedral quandle `Quandle.Dihedral n` is involutory (a kei). -/
theorem isInvolutory_dihedral (n : ℕ) : Rack.IsInvolutory (Dihedral n) := by
  intro x y; ext; simp only [Dihedral.toZMod_act]; ring

/-- For every `n : ℕ`, the dihedral quandle `Quandle.Dihedral n` is medial (`Rack.IsAbelian`). -/
theorem isAbelian_dihedral (n : ℕ) : Rack.IsAbelian (Dihedral n) := by
  intro x y z w; ext; simp only [Dihedral.toZMod_act]; ring

/-- For every odd `n : ℕ`, the dihedral quandle `Quandle.Dihedral n` is faithful. -/
theorem isFaithful_dihedral_of_odd {n : ℕ} (hn : Odd n) : Rack.IsFaithful (Dihedral n) := by
  rw [Rack.isFaithful_iff]; intro x y hxy; ext
  have h0 : 2 * Dihedral.toZMod x = 2 * Dihedral.toZMod y := by
    simpa only [Dihedral.toZMod_act, Dihedral.toZMod_ofZMod, sub_zero] using
      congrArg Dihedral.toZMod (hxy (Dihedral.ofZMod 0))
  exact (by simpa using (ZMod.unitOfCoprime 2 hn.coprime_two_left).isUnit :
    IsUnit (2 : ZMod n)).mul_left_cancel h0

/-- For every odd `n : ℕ`, the dihedral quandle `Quandle.Dihedral n` is connected. -/
theorem isConnected_dihedral_of_odd {n : ℕ} (hn : Odd n) : Rack.IsConnected (Dihedral n) := by
  rw [Rack.isConnected_iff]; refine ⟨inferInstance, fun x y ↦ ?_⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime 2 hn.coprime_two_left
  let a : ZMod n := ↑u⁻¹ * (Dihedral.toZMod x + Dihedral.toZMod y)
  refine ⟨⟨Rack.innerAut (Dihedral.ofZMod a), Rack.innerAut_mem_innerAutSubgroup _⟩, ?_⟩
  ext; change 2 * a - Dihedral.toZMod x = Dihedral.toZMod y
  rw [show (2 : ZMod n) * a = Dihedral.toZMod x + Dihedral.toZMod y by
    rw [← Nat.cast_two, ← ZMod.coe_unitOfCoprime 2 hn.coprime_two_left, ← mul_assoc,
      Units.mul_inv, one_mul], add_sub_cancel_left]

/-- `Quandle.Dihedral 4` is not faithful (`0` and `2` induce the same reflection `y ↦ -y`). -/
theorem not_isFaithful_dihedral_four : ¬ Rack.IsFaithful (Dihedral 4) := by
  rw [Rack.isFaithful_iff]; intro h
  have h02 : Dihedral.ofZMod (0 : ZMod 4) = Dihedral.ofZMod (2 : ZMod 4) :=
    h _ _ fun z ↦ Dihedral.ext <| by
      simp only [Dihedral.toZMod_act, Dihedral.toZMod_ofZMod]
      rw [mul_zero, (by decide : (2 : ZMod 4) * 2 = 0)]
  exact absurd (congrArg Dihedral.toZMod h02) (by decide)

/-- Parity homomorphism `Quandle.Dihedral 4 →◃ Shelf.Trivial (ZMod 2)` sending each residue class
in `ZMod 4` to its parity in `ZMod 2`. -/
def dihedralFourParityHom : Dihedral 4 →◃ Shelf.Trivial (ZMod 2) where
  toFun x := .ofVal ((Dihedral.toZMod x).val : ZMod 2)
  map_act' {x y} := by
    ext; simp only [Shelf.Trivial.act_eq, Dihedral.toZMod_act]
    generalize Dihedral.toZMod x = a, Dihedral.toZMod y = b; revert a b; decide

/-- Underlying `ZMod 2` value of `Quandle.dihedralFourParityHom x`. -/
@[simp, grind =] theorem val_dihedralFourParityHom (x : Dihedral 4) :
    (dihedralFourParityHom x).val = ((Dihedral.toZMod x).val : ZMod 2) := rfl

/-- `Quandle.dihedralFourParityHom` is surjective onto `Shelf.Trivial (ZMod 2)`. -/
theorem surjective_dihedralFourParityHom : Function.Surjective dihedralFourParityHom := fun u ↦ by
  rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) u.val with hu | hu
  · exact ⟨Dihedral.ofZMod 0,
      Shelf.Trivial.ext ((by decide : (((0 : ZMod 4).val : ZMod 2) = 0)).trans hu.symm)⟩
  · exact ⟨Dihedral.ofZMod 1,
      Shelf.Trivial.ext ((by decide : (((1 : ZMod 4).val : ZMod 2) = 1)).trans hu.symm)⟩

/-- `Quandle.Dihedral 4` is not connected (`x ◃ y` preserves parity modulo `2`). -/
theorem not_isConnected_dihedral_four : ¬ Rack.IsConnected (Dihedral 4) := fun h ↦ by
  have hsub : Subsingleton (ZMod 2) :=
    (Rack.isConnected_trivial_iff.mp
      (h.of_surjective dihedralFourParityHom surjective_dihedralFourParityHom)).2
  exact not_subsingleton (ZMod 2) hsub

/-- The conjugation quandle `Quandle.Conj (Equiv.Perm (Fin 3))` is not involutory. -/
theorem not_isInvolutory_conj_perm_fin3 : ¬ Rack.IsInvolutory (Conj (Equiv.Perm (Fin 3))) := by
  rw [Rack.isInvolutory_iff]; intro h
  have hct := h (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) (Equiv.swap (0 : Fin 3) 1)
  simp only [conj_act_eq_conj] at hct; exact absurd hct (by decide)

/-- The conjugation quandle `Quandle.Conj (Equiv.Perm (Fin 3))` is not medial (`Rack.IsAbelian`). -/
theorem not_isAbelian_conj_perm_fin3 : ¬ Rack.IsAbelian (Conj (Equiv.Perm (Fin 3))) := by
  rw [Rack.isAbelian_iff]; intro h
  have hab := h (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (0 : Fin 3) 2)
    (1 : Equiv.Perm (Fin 3)) (Equiv.swap (1 : Fin 3) 2)
  simp only [conj_act_eq_conj] at hab; exact absurd hab (by decide)

/-- `Quandle.Conj (Equiv.Perm (Fin 3))` is not homogeneous (`1` acts trivially, whereas
`Equiv.swap 0 1` does not). -/
theorem not_isHomogeneous_conj_perm_fin3 : ¬ Rack.IsHomogeneous (Conj (Equiv.Perm (Fin 3))) := by
  rw [Rack.isHomogeneous_iff]; rintro ⟨_, htr⟩
  obtain ⟨α, hα⟩ := htr (1 : Conj (Equiv.Perm (Fin 3))) (Equiv.swap 0 1)
  have h1 : (1 : Conj (Equiv.Perm (Fin 3))) ◃ α.symm (Equiv.swap (1 : Fin 3) 2) =
      α.symm (Equiv.swap (1 : Fin 3) 2) := by simp
  have hbad : (Equiv.swap (0 : Fin 3) 1 : Conj (Equiv.Perm (Fin 3))) ◃ Equiv.swap (1 : Fin 3) 2 =
      Equiv.swap (1 : Fin 3) 2 := by
    simpa only [α.map_act, hα, α.apply_symm_apply] using congrArg α h1
  simp only [conj_act_eq_conj] at hbad; exact absurd hbad (by decide)

/-- `Quandle.Conj (Equiv.Perm (Fin 3))` is not connected (it is not even homogeneous). -/
theorem not_isConnected_conj_perm_fin3 : ¬ Rack.IsConnected (Conj (Equiv.Perm (Fin 3))) :=
  fun h ↦ not_isHomogeneous_conj_perm_fin3 h.isHomogeneous

/-- Nontrivial positive and negative witnesses for `Shelf.IsTrivial`. -/
theorem exists_nontrivial_isTrivial_and_not :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), Shelf.IsTrivial Q) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), ¬ Shelf.IsTrivial Q) := by
  refine ⟨⟨Shelf.Trivial Bool, inferInstance, inferInstance, Shelf.Trivial.isTrivial Bool⟩,
    ⟨Dihedral 3, inferInstance, inferInstance, fun h ↦ ?_⟩⟩
  have h01 := congrArg Dihedral.toZMod (h (Dihedral.ofZMod 0) (Dihedral.ofZMod 1))
  simp only [Dihedral.toZMod_act, Dihedral.toZMod_ofZMod] at h01; exact absurd h01 (by decide)

/-- Nontrivial positive and negative witnesses for `Rack.IsInvolutory`. -/
theorem exists_nontrivial_isInvolutory_and_not :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), Rack.IsInvolutory Q) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), ¬ Rack.IsInvolutory Q) :=
  ⟨⟨Dihedral 3, inferInstance, inferInstance, isInvolutory_dihedral 3⟩,
   ⟨Conj (Equiv.Perm (Fin 3)), inferInstance, inferInstance, not_isInvolutory_conj_perm_fin3⟩⟩

/-- Nontrivial positive and negative witnesses for `Rack.IsAbelian`. -/
theorem exists_nontrivial_isAbelian_and_not :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), Rack.IsAbelian Q) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), ¬ Rack.IsAbelian Q) :=
  ⟨⟨Dihedral 3, inferInstance, inferInstance, isAbelian_dihedral 3⟩,
   ⟨Conj (Equiv.Perm (Fin 3)), inferInstance, inferInstance, not_isAbelian_conj_perm_fin3⟩⟩

/-- Nontrivial positive and negative witnesses for `Rack.IsFaithful`. -/
theorem exists_nontrivial_isFaithful_and_not :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), Rack.IsFaithful Q) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), ¬ Rack.IsFaithful Q) :=
  have : Fact (1 < 4) := ⟨by decide⟩
  ⟨⟨Dihedral 3, inferInstance, inferInstance, isFaithful_dihedral_of_odd ⟨1, rfl⟩⟩,
   ⟨Dihedral 4, inferInstance, inferInstance, not_isFaithful_dihedral_four⟩⟩

/-- Nontrivial positive and negative witnesses for `Rack.IsConnected`. -/
theorem exists_nontrivial_isConnected_and_not :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), Rack.IsConnected Q) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), ¬ Rack.IsConnected Q) :=
  have : Fact (1 < 4) := ⟨by decide⟩
  ⟨⟨Dihedral 3, inferInstance, inferInstance, isConnected_dihedral_of_odd ⟨1, rfl⟩⟩,
   ⟨Dihedral 4, inferInstance, inferInstance, not_isConnected_dihedral_four⟩⟩

/-- Nontrivial positive and negative witnesses for `Rack.IsHomogeneous`. -/
theorem exists_nontrivial_isHomogeneous_and_not :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), Rack.IsHomogeneous Q) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), ¬ Rack.IsHomogeneous Q) :=
  ⟨⟨Dihedral 3, inferInstance, inferInstance,
    (isConnected_dihedral_of_odd (n := 3) ⟨1, rfl⟩).isHomogeneous⟩,
   ⟨Conj (Equiv.Perm (Fin 3)), inferInstance, inferInstance, not_isHomogeneous_conj_perm_fin3⟩⟩
end Quandle

end
