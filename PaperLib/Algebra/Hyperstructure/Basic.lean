module

public import PaperLib.Algebra.Hyperstructure.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.GroupWithZero.Defs

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.End

/-!
# Morphisms, Bijection Transport, and Discrete Hyperstructures

Building on the hyperoperation liftings and `Polygroup` / `AddCanonicalHypergroup` typeclasses in
`PaperLib.Algebra.Hyperstructure.Defs`, this module develops bundled morphisms, isomorphisms,
bijection transport, and the discrete hyperstructure embedding of ordinary groups and monoids with
zero:

1. **Bundled morphisms and equivalences**: inclusion homomorphisms (`HypergroupInclHom`), good
   homomorphisms (`HypergroupHom`), and hypergroup isomorphisms (`HypergroupEquiv`), together with
   automatic negation preservation on polygroups and setwise/list functoriality.
2. **Structure transport along bijections**: `Equiv.hyperAdd`, `Equiv.polygroup`,
   `Equiv.canonicalHypergroup`, and `Equiv.hypergroupEquiv`.
3. **Discrete hyperstructures (`DiscreteHyper`)**: canonical singleton-hyperaddition wrapper
   embedding classical additive groups, monoids with zero, and groups with zero into the
   hyperstructure hierarchy, functorial lifting `AddMonoidHom.toHypergroupHom`, and nontrivial
   commutative and non-commutative polygroup witnesses.

## Main declarations
- `HypergroupInclHom`, `HypergroupHom`, `HypergroupEquiv`: bundled inclusion homomorphisms, good
  homomorphisms, and hypergroup equivalences, with `@[simp]` `map_neg` on polygroups.
- `Equiv.hyperAdd`, `Equiv.polygroup`, `Equiv.canonicalHypergroup`, `Equiv.hypergroupEquiv`:
  pushforward of hypergroup structures along `Equiv`.
- `DiscreteHyper`, `AddMonoidHom.toHypergroupHom`: discrete single-valued hyperstructure wrapper
  and functorial lift of `AddMonoidHom`.
- `exists_canonicalHypergroup`, `exists_polygroup_not_comm`: nontrivial witnesses for canonical
  hypergroups (`DiscreteHyper ℤ`) and non-commutative polygroups
  (`DiscreteHyper (Additive (Equiv.Perm (Option Bool)))`).

## References

* Bijan Davvaz, Akbar Dehghan-Nezhad, *Chemical Examples in Hypergroups*, arXiv:1008.2438 (2010)
  (source licensed under CC BY 3.0).
-/

@[expose] public section

/-! ### Bundled Morphisms, Equivalences, Transport, and `DiscreteHyper` -/

/-- Bundled inclusion homomorphism between pointed additive hyperstructures: preserves `0` and
satisfies `f '' (x + y) ⊆ f x + f y`. -/
@[ext] structure HypergroupInclHom (H H' : Type*) [HyperAdd H] [Zero H] [HyperAdd H'] [Zero H']
    where
  /-- Underlying function of an inclusion homomorphism. -/
  toFun : H → H'
  /-- Preservation of the scalar zero element. -/
  map_zero' : toFun 0 = 0
  /-- Setwise inclusion compatibility `f '' (x + y) ⊆ f x + f y`. -/
  image_hadd_subset' : ∀ x y : H, toFun '' HyperAdd.hadd x y ⊆ HyperAdd.hadd (toFun x) (toFun y)

namespace HypergroupInclHom

/-- Identity inclusion homomorphism on `H`. -/
protected def id (H : Type*) [HyperAdd H] [Zero H] : HypergroupInclHom H H :=
  ⟨fun x ↦ x, rfl, fun _ _ ↦ by simp⟩

section Basic
variable {H H' H'' : Type*} [HyperAdd H] [Zero H] [HyperAdd H'] [Zero H'] [HyperAdd H''] [Zero H'']

/-- `FunLike` coercion for `HypergroupInclHom`. -/
instance instFunLike : FunLike (HypergroupInclHom H H') H H' where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- An inclusion homomorphism preserves the scalar zero element. -/
@[simp, grind =] theorem map_zero (f : HypergroupInclHom H H') : f 0 = 0 := f.map_zero'

/-- Evaluation of the identity inclusion homomorphism. -/
@[simp, grind =] theorem id_apply (x : H) : HypergroupInclHom.id H x = x := rfl

/-- Setwise inclusion law `f '' (x + y) ⊆ f x + f y` for `HypergroupInclHom`. -/
theorem image_hadd_subset (f : HypergroupInclHom H H') (x y : H) :
    f '' HyperAdd.hadd x y ⊆ HyperAdd.hadd (f x) (f y) := f.image_hadd_subset' x y

/-- Membership form of the inclusion homomorphism property: `z ∈ x + y → f z ∈ f x + f y`. -/
theorem mem_hadd_map (f : HypergroupInclHom H H') {x y z : H} (hz : z ∈ HyperAdd.hadd x y) :
    f z ∈ HyperAdd.hadd (f x) (f y) := f.image_hadd_subset x y ⟨z, hz, rfl⟩

/-- Setwise lifting of `image_hadd_subset` to arbitrary subsets `A, B ⊆ H`. -/
theorem image_haddSet_subset (f : HypergroupInclHom H H') (A B : Set H) :
    f '' haddSet A B ⊆ haddSet (f '' A) (f '' B) :=
  Hyperop.IsInclusionHom.image_hopSet_subset f.image_hadd_subset A B

/-- Composition of inclusion homomorphisms. -/
protected def comp (g : HypergroupInclHom H' H'') (f : HypergroupInclHom H H') :
    HypergroupInclHom H H'' where
  toFun := g ∘ f
  map_zero' := by simp
  image_hadd_subset' x y := by
    rw [Set.image_comp]
    exact (Set.image_mono (f.image_hadd_subset x y)).trans (g.image_hadd_subset (f x) (f y))

/-- Evaluation of a composite inclusion homomorphism. -/
@[simp, grind =] theorem comp_apply (g : HypergroupInclHom H' H'') (f : HypergroupInclHom H H')
    (x : H) : g.comp f x = g (f x) := rfl

end Basic

section Polygroup
variable {H H' : Type*} [Polygroup H] [Polygroup H']

/-- Every inclusion homomorphism between polygroups automatically preserves negation, by
uniqueness of additive inverses (`0 ∈ x + (-x)` maps to `0 ∈ f x + f (-x)`). -/
@[simp, grind =] theorem map_neg (f : HypergroupInclHom H H') (x : H) : f (-x) = -f x := by
  have h0 : f 0 ∈ HyperAdd.hadd (f x) (f (-x)) := f.mem_hadd_map (Polygroup.zero_mem_hadd_neg x)
  rwa [f.map_zero, Polygroup.zero_mem_hadd_iff] at h0

end Polygroup
end HypergroupInclHom

/-- Bundled good (strong) homomorphism between pointed additive hyperstructures: preserves `0`
and satisfies the exact equality `f '' (x + y) = f x + f y`. -/
@[ext] structure HypergroupHom (H H' : Type*) [HyperAdd H] [Zero H] [HyperAdd H'] [Zero H'] where
  /-- Underlying function of a good homomorphism. -/
  toFun : H → H'
  /-- Preservation of the scalar zero element. -/
  map_zero' : toFun 0 = 0
  /-- Exact setwise compatibility `f '' (x + y) = f x + f y`. -/
  image_hadd' : ∀ x y : H, toFun '' HyperAdd.hadd x y = HyperAdd.hadd (toFun x) (toFun y)

namespace HypergroupHom

/-- Identity good homomorphism on `H`. -/
protected def id (H : Type*) [HyperAdd H] [Zero H] : HypergroupHom H H :=
  ⟨fun x ↦ x, rfl, fun _ _ ↦ by simp⟩

section Basic
variable {H H' H'' : Type*} [HyperAdd H] [Zero H] [HyperAdd H'] [Zero H'] [HyperAdd H''] [Zero H'']

/-- `FunLike` coercion for `HypergroupHom`. -/
instance instFunLike : FunLike (HypergroupHom H H') H H' where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Forgetful coercion from a good homomorphism to an inclusion homomorphism. -/
def toInclHom (f : HypergroupHom H H') : HypergroupInclHom H H' :=
  ⟨f, f.map_zero', fun x y ↦ (f.image_hadd' x y).subset⟩

/-- Coercion of `toInclHom` agrees with the underlying function. -/
@[simp] theorem coe_toInclHom (f : HypergroupHom H H') : ⇑f.toInclHom = f := rfl

/-- A good homomorphism preserves the scalar zero element. -/
@[simp, grind =] theorem map_zero (f : HypergroupHom H H') : f 0 = 0 := f.map_zero'

/-- Evaluation of the identity good homomorphism. -/
@[simp, grind =] theorem id_apply (x : H) : HypergroupHom.id H x = x := rfl

/-- Exact setwise preservation `f '' (x + y) = f x + f y` for `HypergroupHom`. -/
@[simp, grind =] theorem image_hadd (f : HypergroupHom H H') (x y : H) :
    f '' HyperAdd.hadd x y = HyperAdd.hadd (f x) (f y) := f.image_hadd' x y

/-- A good homomorphism commutes with setwise hyperaddition `haddSet`. -/
theorem image_haddSet (f : HypergroupHom H H') (A B : Set H) :
    f '' haddSet A B = haddSet (f '' A) (f '' B) := Hyperop.IsGoodHom.image_hopSet f.image_hadd A B

/-- A good homomorphism commutes with finite-list hypersums `haddList`. -/
theorem image_haddList (f : HypergroupHom H H') (l : List H) :
    f '' haddList l = haddList (l.map f) :=
  match l with
  | [] | [_] => by simp
  | x :: y :: xs => by
    rw [haddList_cons_cons, ← haddSet_singleton_left, f.image_haddSet, Set.image_singleton,
      f.image_haddList (y :: xs)]
    simp [List.map_cons]

/-- Composition of good homomorphisms. -/
protected def comp (g : HypergroupHom H' H'') (f : HypergroupHom H H') : HypergroupHom H H'' where
  toFun := g ∘ f
  map_zero' := by simp
  image_hadd' x y := by rw [Set.image_comp, f.image_hadd, g.image_hadd]; rfl

/-- Evaluation of a composite good homomorphism. -/
@[simp, grind =] theorem comp_apply (g : HypergroupHom H' H'') (f : HypergroupHom H H') (x : H) :
    g.comp f x = g (f x) := rfl

end Basic

section Polygroup
variable {H H' : Type*} [Polygroup H] [Polygroup H']

/-- Every good homomorphism between polygroups preserves negation. -/
@[simp, grind =] theorem map_neg (f : HypergroupHom H H') (x : H) : f (-x) = -f x :=
  f.toInclHom.map_neg x

end Polygroup
end HypergroupHom

/-- Bundled isomorphism between pointed additive hyperstructures: a bijection `H ≃ H'` preserving
`0` and satisfying `e '' (x + y) = e x + e y`. -/
@[ext] structure HypergroupEquiv (H H' : Type*) [HyperAdd H] [Zero H] [HyperAdd H'] [Zero H']
    extends H ≃ H' where
  /-- Preservation of the scalar zero element. -/
  map_zero' : toFun 0 = 0
  /-- Exact setwise preservation `e '' (x + y) = e x + e y`. -/
  image_hadd' : ∀ x y : H, toFun '' HyperAdd.hadd x y = HyperAdd.hadd (toFun x) (toFun y)

namespace HypergroupEquiv

/-- Reflexive hypergroup equivalence on `H`. -/
protected def refl (H : Type*) [HyperAdd H] [Zero H] : HypergroupEquiv H H :=
  ⟨Equiv.refl H, rfl, fun _ _ ↦ by simp⟩

section Basic
variable {H H' H'' : Type*} [HyperAdd H] [Zero H] [HyperAdd H'] [Zero H'] [HyperAdd H''] [Zero H'']

/-- `EquivLike` instance on `HypergroupEquiv`. -/
instance instEquivLike : EquivLike (HypergroupEquiv H H') H H' where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk e₁ _ _ => cases e₂ with | mk e₂ _ _ => congr; exact Equiv.ext (congrFun h₁)

/-- Underlying good homomorphism of a hypergroup equivalence. -/
def toHypergroupHom (e : HypergroupEquiv H H') : HypergroupHom H H' :=
  ⟨e, e.map_zero', e.image_hadd'⟩

/-- Underlying inclusion homomorphism of a hypergroup equivalence. -/
def toInclHom (e : HypergroupEquiv H H') : HypergroupInclHom H H' := e.toHypergroupHom.toInclHom

/-- Coercion of `toEquiv` agrees with the underlying function. -/
@[simp] theorem coe_toEquiv (e : HypergroupEquiv H H') : ⇑e.toEquiv = e := rfl

/-- Coercion of `toHypergroupHom` agrees with the underlying function. -/
@[simp] theorem coe_toHypergroupHom (e : HypergroupEquiv H H') : ⇑e.toHypergroupHom = e := rfl

/-- Coercion of `toInclHom` agrees with the underlying function. -/
@[simp] theorem coe_toInclHom (e : HypergroupEquiv H H') : ⇑e.toInclHom = e := rfl

/-- A hypergroup equivalence preserves the scalar zero element. -/
@[simp, grind =] theorem map_zero (e : HypergroupEquiv H H') : e 0 = 0 := e.map_zero'

/-- Evaluation of the reflexive hypergroup equivalence. -/
@[simp, grind =] theorem refl_apply (x : H) : HypergroupEquiv.refl H x = x := rfl

/-- Exact setwise preservation `e '' (x + y) = e x + e y` for `HypergroupEquiv`. -/
@[simp, grind =] theorem image_hadd (e : HypergroupEquiv H H') (x y : H) :
    e '' HyperAdd.hadd x y = HyperAdd.hadd (e x) (e y) := e.image_hadd' x y

/-- Inverse hypergroup equivalence `H' ≃ H`. -/
protected def symm (e : HypergroupEquiv H H') : HypergroupEquiv H' H where
  toEquiv := e.toEquiv.symm
  map_zero' := e.toEquiv.symm_apply_eq.mpr e.map_zero.symm
  image_hadd' x' y' := by
    have hxy : HyperAdd.hadd x' y' =
        ⇑e '' HyperAdd.hadd (e.toEquiv.symm x') (e.toEquiv.symm y') := by
      have h1 := (e.image_hadd (e.toEquiv.symm x') (e.toEquiv.symm y')).symm
      rwa [show e (e.toEquiv.symm x') = x' from e.toEquiv.apply_symm_apply x',
        show e (e.toEquiv.symm y') = y' from e.toEquiv.apply_symm_apply y'] at h1
    change ⇑e.toEquiv.symm '' HyperAdd.hadd x' y' =
      HyperAdd.hadd (e.toEquiv.symm x') (e.toEquiv.symm y')
    rw [hxy, ← coe_toEquiv]; exact e.toEquiv.symm_image_image _

/-- Left-inverse cancellation `e.symm (e x) = x` for `HypergroupEquiv`. -/
@[simp, grind =] theorem symm_apply_apply (e : HypergroupEquiv H H') (x : H) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply x

/-- Right-inverse cancellation `e (e.symm y) = y` for `HypergroupEquiv`. -/
@[simp, grind =] theorem apply_symm_apply (e : HypergroupEquiv H H') (y : H') :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y

/-- Transitive composition of hypergroup equivalences. -/
protected def trans (e₁ : HypergroupEquiv H H') (e₂ : HypergroupEquiv H' H'') :
    HypergroupEquiv H H'' where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_zero' := by change e₂ (e₁ 0) = 0; simp
  image_hadd' x y := by
    change (e₂ ∘ e₁) '' HyperAdd.hadd x y = HyperAdd.hadd (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [Set.image_comp, e₁.image_hadd, e₂.image_hadd]

/-- Evaluation of a transitive composition of hypergroup equivalences. -/
@[simp, grind =] theorem trans_apply (e₁ : HypergroupEquiv H H') (e₂ : HypergroupEquiv H' H'')
    (x : H) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

end Basic

section Polygroup
variable {H H' : Type*} [Polygroup H] [Polygroup H']

/-- Every hypergroup equivalence between polygroups preserves negation. -/
@[simp, grind =] theorem map_neg (e : HypergroupEquiv H H') (x : H) : e (-x) = -e x :=
  e.toHypergroupHom.map_neg x

end Polygroup
end HypergroupEquiv

/-! #### Structure Transport Along `Equiv` -/

section EquivTransport

/-- Pushforward of a `HyperAdd` structure along a bijection `e : H ≃ H'`. -/
@[reducible] def Equiv.hyperAdd {H H' : Type*} [HyperAdd H] (e : H ≃ H') : HyperAdd H' where
  hadd x' y' := e '' HyperAdd.hadd (e.symm x') (e.symm y')

/-- Definitional formula for hyperaddition in the pushforward `e.hyperAdd`. -/
lemma Equiv.hyperAdd_hadd {H H' : Type*} [HyperAdd H] (e : H ≃ H') (x' y' : H') :
    @HyperAdd.hadd H' e.hyperAdd x' y' = e '' HyperAdd.hadd (e.symm x') (e.symm y') := rfl

/-- Pushforward of a `Polygroup` structure along a bijection `e : H ≃ H'`. -/
@[reducible] def Equiv.polygroup {H H' : Type*} [Polygroup H] (e : H ≃ H') : Polygroup H' :=
  let _ : HyperAdd H' := e.hyperAdd
  { toHyperAdd := e.hyperAdd
    zero := e 0
    neg := fun x' ↦ e (-e.symm x')
    hadd_nonempty := fun x' y' ↦ (Polygroup.hadd_nonempty (e.symm x') (e.symm y')).image e
    hadd_assoc := fun a' b' c' ↦ by
      ext z'
      simp only [haddRight_def, haddLeft_def, Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff,
        Equiv.hyperAdd_hadd e, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, w, hw, rfl⟩
        rw [e.symm_apply_apply] at hw
        have h : w ∈ haddRight (HyperAdd.hadd (e.symm a') (e.symm b')) (e.symm c') :=
          mem_haddRight_iff.mpr ⟨u, hu, hw⟩
        rw [Polygroup.hadd_assoc] at h; rcases mem_haddLeft_iff.mp h with ⟨v, hv, hwv⟩
        exact ⟨e v, ⟨v, hv, rfl⟩, w, by simpa only [Equiv.symm_apply_apply] using hwv, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, w, hw, rfl⟩
        rw [e.symm_apply_apply] at hw
        have h : w ∈ haddLeft (e.symm a') (HyperAdd.hadd (e.symm b') (e.symm c')) :=
          mem_haddLeft_iff.mpr ⟨v, hv, hw⟩
        rw [← Polygroup.hadd_assoc] at h; rcases mem_haddRight_iff.mp h with ⟨u, hu, hwu⟩
        exact ⟨e u, ⟨u, hu, rfl⟩, w, by simpa only [Equiv.symm_apply_apply] using hwu, rfl⟩
    zero_hadd := fun x' ↦ by
      change e '' HyperAdd.hadd (e.symm (e 0)) (e.symm x') = {x'}; simp
    hadd_zero := fun x' ↦ by
      change e '' HyperAdd.hadd (e.symm x') (e.symm (e 0)) = {x'}; simp
    mem_hadd_rev := fun {x' y' z'} hz' ↦ by
      rcases hz' with ⟨z, hz, rfl⟩; have h := Polygroup.mem_hadd_rev hz
      refine ⟨⟨e.symm x', ?_, e.apply_symm_apply x'⟩, ⟨e.symm y', ?_, e.apply_symm_apply y'⟩⟩
      · simpa only [Equiv.symm_apply_apply] using h.1
      · simpa only [Equiv.symm_apply_apply] using h.2 }

/-- Pushforward of an `AddCanonicalHypergroup` structure along a bijection `e : H ≃ H'`. -/
@[reducible] def Equiv.canonicalHypergroup {H H' : Type*} [AddCanonicalHypergroup H] (e : H ≃ H') :
    AddCanonicalHypergroup H' :=
  { e.polygroup with
    hadd_comm := fun x' y' ↦ by
      change e '' HyperAdd.hadd (e.symm x') (e.symm y') =
        e '' HyperAdd.hadd (e.symm y') (e.symm x')
      rw [AddCanonicalHypergroup.hadd_comm] }

/-- A bijection `e : H ≃ H'` forms a `HypergroupEquiv` against `e.polygroup` on `H'`. -/
def Equiv.hypergroupEquiv {H H' : Type*} [Polygroup H] (e : H ≃ H') :
    @HypergroupEquiv H H' _ _ e.polygroup.toHyperAdd e.polygroup.toZero :=
  @HypergroupEquiv.mk H H' _ _ e.polygroup.toHyperAdd e.polygroup.toZero e rfl fun x y ↦ by
    change e '' HyperAdd.hadd x y = e '' HyperAdd.hadd (e.symm (e x)) (e.symm (e y))
    simp only [Equiv.symm_apply_apply]

/-- Evaluation of the transported equivalence `e.hypergroupEquiv`. -/
@[simp, grind =] theorem Equiv.hypergroupEquiv_apply {H H' : Type*} [Polygroup H] (e : H ≃ H')
    (x : H) : e.hypergroupEquiv x = e x := rfl

/-- Evaluation of the inverse of the transported equivalence `e.hypergroupEquiv`. -/
@[simp, grind =] theorem Equiv.hypergroupEquiv_symm_apply {H H' : Type*} [Polygroup H]
    (e : H ≃ H') (x' : H') :
    @HypergroupEquiv.symm H H' _ _ e.polygroup.toHyperAdd e.polygroup.toZero
      e.hypergroupEquiv x' = e.symm x' := rfl

end EquivTransport

/-! #### Discrete Single-Valued Hyperstructure Wrapper `DiscreteHyper` -/

/-- Type wrapper equipping an ordinary algebraic structure `α` with the singleton hyperaddition
`x + y = {⟨x.val + y.val⟩}` while retaining the multiplicative operations of `α`. -/
@[ext] structure DiscreteHyper (α : Type*) where
  /-- Underlying value in `α`. -/
  val : α

namespace DiscreteHyper
section Basic
variable {α : Type*}

/-- Canonical bijection `α ≃ DiscreteHyper α`. -/
def equiv : α ≃ DiscreteHyper α := ⟨DiscreteHyper.mk, DiscreteHyper.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `DiscreteHyper.equiv`. -/
@[simp, grind =] theorem equiv_apply (a : α) : equiv a = ⟨a⟩ := rfl

/-- Inverse evaluation of `DiscreteHyper.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (x : DiscreteHyper α) : equiv.symm x = x.val := rfl

/-- `DiscreteHyper α` inherits nontriviality from `α`. -/
instance instNontrivial [Nontrivial α] : Nontrivial (DiscreteHyper α) := equiv.symm.nontrivial

/-- Zero element on `DiscreteHyper α`. -/
instance instZero [Zero α] : Zero (DiscreteHyper α) := ⟨⟨0⟩⟩

/-- Multiplicative identity on `DiscreteHyper α`. -/
instance instOne [One α] : One (DiscreteHyper α) := ⟨⟨1⟩⟩

/-- Additive negation on `DiscreteHyper α`. -/
instance instNeg [Neg α] : Neg (DiscreteHyper α) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Multiplicative inverse on `DiscreteHyper α`. -/
instance instInv [Inv α] : Inv (DiscreteHyper α) := ⟨fun x ↦ ⟨x.val⁻¹⟩⟩

/-- Division on `DiscreteHyper α`. -/
instance instDiv [Div α] : Div (DiscreteHyper α) := ⟨fun x y ↦ ⟨x.val / y.val⟩⟩

/-- Multiplication on `DiscreteHyper α`. -/
instance instMul [Mul α] : Mul (DiscreteHyper α) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

/-- Singleton hyperaddition `hadd x y = {⟨x.val + y.val⟩}` induced by `Add α`. -/
instance instHyperAdd [Add α] : HyperAdd (DiscreteHyper α) := ⟨fun x y ↦ {⟨x.val + y.val⟩}⟩

/-- Underlying value of `0 : DiscreteHyper α`. -/
@[simp, grind =] theorem val_zero [Zero α] : (0 : DiscreteHyper α).val = 0 := rfl

/-- Underlying value of `1 : DiscreteHyper α`. -/
@[simp, grind =] theorem val_one [One α] : (1 : DiscreteHyper α).val = 1 := rfl

/-- Underlying value of `-x` in `DiscreteHyper α`. -/
@[simp, grind =] theorem val_neg [Neg α] (x : DiscreteHyper α) : (-x).val = -x.val := rfl

/-- Underlying value of `x⁻¹` in `DiscreteHyper α`. -/
@[simp, grind =] theorem val_inv [Inv α] (x : DiscreteHyper α) : x⁻¹.val = x.val⁻¹ := rfl

/-- Underlying value of `x / y` in `DiscreteHyper α`. -/
@[simp, grind =] theorem val_div [Div α] (x y : DiscreteHyper α) : (x / y).val = x.val / y.val :=
  rfl

/-- Underlying value of `x * y` in `DiscreteHyper α`. -/
@[simp, grind =] theorem val_mul [Mul α] (x y : DiscreteHyper α) : (x * y).val = x.val * y.val :=
  rfl

/-- Wrapping `0 : α` yields `0 : DiscreteHyper α`. -/
@[simp, grind =] theorem mk_zero [Zero α] : (⟨0⟩ : DiscreteHyper α) = 0 := rfl

/-- Wrapping `1 : α` yields `1 : DiscreteHyper α`. -/
@[simp, grind =] theorem mk_one [One α] : (⟨1⟩ : DiscreteHyper α) = 1 := rfl

/-- Wrapping `-a` equals `-⟨a⟩` in `DiscreteHyper α`. -/
@[simp, grind =] theorem mk_neg [Neg α] (a : α) : (⟨-a⟩ : DiscreteHyper α) = -⟨a⟩ := rfl

/-- Wrapping `a * b` equals `⟨a⟩ * ⟨b⟩` in `DiscreteHyper α`. -/
@[simp, grind =] theorem mk_mul [Mul α] (a b : α) : (⟨a * b⟩ : DiscreteHyper α) = ⟨a⟩ * ⟨b⟩ := rfl

/-- Definitional formula for singleton hyperaddition on `DiscreteHyper α`. -/
lemma hadd_def [Add α] (x y : DiscreteHyper α) : HyperAdd.hadd x y = {⟨x.val + y.val⟩} := rfl

/-- Singleton hyperaddition of wrapped elements `⟨a⟩` and `⟨b⟩` in `DiscreteHyper α`. -/
@[simp, grind =] theorem hadd_mk [Add α] (a b : α) :
    HyperAdd.hadd (⟨a⟩ : DiscreteHyper α) ⟨b⟩ = {⟨a + b⟩} := rfl

/-- `Semigroup` instance on `DiscreteHyper α`. -/
instance instSemigroup [Semigroup α] : Semigroup (DiscreteHyper α) where
  mul_assoc a b c := DiscreteHyper.ext (mul_assoc a.val b.val c.val)

/-- `CommSemigroup` instance on `DiscreteHyper α`. -/
instance instCommSemigroup [CommSemigroup α] : CommSemigroup (DiscreteHyper α) where
  mul_comm a b := DiscreteHyper.ext (mul_comm a.val b.val)

/-- `MulZeroClass` instance on `DiscreteHyper α`. -/
instance instMulZeroClass [MulZeroClass α] : MulZeroClass (DiscreteHyper α) where
  zero_mul a := DiscreteHyper.ext (zero_mul a.val)
  mul_zero a := DiscreteHyper.ext (mul_zero a.val)

/-- `SemigroupWithZero` instance on `DiscreteHyper α`. -/
instance instSemigroupWithZero [SemigroupWithZero α] : SemigroupWithZero (DiscreteHyper α) :=
  { instSemigroup, instMulZeroClass with }

/-- `MulZeroOneClass` instance on `DiscreteHyper α`. -/
instance instMulZeroOneClass [MulZeroOneClass α] : MulZeroOneClass (DiscreteHyper α) where
  one_mul a := DiscreteHyper.ext (one_mul a.val)
  mul_one a := DiscreteHyper.ext (mul_one a.val)
  __ := instMulZeroClass

/-- `Monoid` instance on `DiscreteHyper α`. -/
instance instMonoid [Monoid α] : Monoid (DiscreteHyper α) where
  one_mul a := DiscreteHyper.ext (one_mul a.val)
  mul_one a := DiscreteHyper.ext (mul_one a.val)
  npow n a := ⟨a.val ^ n⟩
  npow_zero a := DiscreteHyper.ext (pow_zero a.val)
  npow_succ n a := DiscreteHyper.ext (pow_succ a.val n)

/-- `CommMonoid` instance on `DiscreteHyper α`. -/
instance instCommMonoid [CommMonoid α] : CommMonoid (DiscreteHyper α) :=
  { instMonoid, instCommSemigroup with }

/-- `MonoidWithZero` instance on `DiscreteHyper α`. -/
instance instMonoidWithZero [MonoidWithZero α] : MonoidWithZero (DiscreteHyper α) :=
  { instMonoid, instMulZeroClass with }

/-- `CommMonoidWithZero` instance on `DiscreteHyper α`. -/
instance instCommMonoidWithZero [CommMonoidWithZero α] : CommMonoidWithZero (DiscreteHyper α) :=
  { instCommMonoid, instMulZeroClass with }

/-- `GroupWithZero` instance on `DiscreteHyper α`. -/
instance instGroupWithZero [GroupWithZero α] : GroupWithZero (DiscreteHyper α) where
  __ := instMonoidWithZero
  div_eq_mul_inv a b := DiscreteHyper.ext (div_eq_mul_inv a.val b.val)
  zpow n a := ⟨a.val ^ n⟩
  zpow_zero' a := DiscreteHyper.ext (DivInvMonoid.zpow_zero' a.val)
  zpow_succ' n a := DiscreteHyper.ext (DivInvMonoid.zpow_succ' n a.val)
  zpow_neg' n a := DiscreteHyper.ext (DivInvMonoid.zpow_neg' n a.val)
  exists_pair_ne := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne α
    exact ⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg DiscreteHyper.val h)⟩
  inv_zero := DiscreteHyper.ext inv_zero
  mul_inv_cancel a ha := DiscreteHyper.ext (mul_inv_cancel₀ (fun h ↦ ha (DiscreteHyper.ext h)))

/-- `CommGroupWithZero` instance on `DiscreteHyper α`. -/
instance instCommGroupWithZero [CommGroupWithZero α] : CommGroupWithZero (DiscreteHyper α) :=
  { instGroupWithZero, instCommMonoidWithZero with }

end Basic

section AddGroup

/-- Every additive group `G` induces a `Polygroup` structure on `DiscreteHyper G` via singleton
sums `hadd ⟨x⟩ ⟨y⟩ = {⟨x + y⟩}`. -/
instance instPolygroup {G : Type*} [AddGroup G] : Polygroup (DiscreteHyper G) where
  hadd_nonempty x y := ⟨⟨x.val + y.val⟩, rfl⟩
  hadd_assoc a b c := by ext z; simp [haddRight_def, haddLeft_def, hadd_def, add_assoc]
  zero_hadd x := congrArg singleton (DiscreteHyper.ext (zero_add x.val))
  hadd_zero x := congrArg singleton (DiscreteHyper.ext (add_zero x.val))
  mem_hadd_rev {x y z} hz := by
    have h : z.val = x.val + y.val := DiscreteHyper.ext_iff.mp (Set.mem_singleton_iff.mp hz)
    refine ⟨Set.mem_singleton_iff.mpr (DiscreteHyper.ext ?_),
      Set.mem_singleton_iff.mpr (DiscreteHyper.ext ?_)⟩
    · exact h ▸ (add_neg_cancel_right x.val y.val).symm
    · exact h ▸ (neg_add_cancel_left x.val y.val).symm

/-- Every additive commutative group `G` induces an `AddCanonicalHypergroup` on
`DiscreteHyper G`. -/
instance instCanonicalHypergroup {G : Type*} [AddCommGroup G] :
    AddCanonicalHypergroup (DiscreteHyper G) where
  hadd_comm x y := congrArg singleton (DiscreteHyper.ext (add_comm x.val y.val))

/-- Setwise hyperaddition on `DiscreteHyper G` consists of all wrapped pairwise sums. -/
theorem haddSet_eq {G : Type*} [Add G] (A B : Set (DiscreteHyper G)) :
    haddSet A B = {z : DiscreteHyper G | ∃ a ∈ A, ∃ b ∈ B, z = ⟨a.val + b.val⟩} := by
  ext z; simp [mem_haddSet_iff, hadd_def]

/-- Finite-list hypersum of wrapped elements `l.map DiscreteHyper.mk` equals `{⟨l.sum⟩}`. -/
theorem haddList_eq {G : Type*} [AddMonoid G] (l : List G) :
    haddList (l.map DiscreteHyper.mk) = {DiscreteHyper.mk l.sum} :=
  match l with
  | [] | [_] => by simp
  | x :: y :: xs => by
    rw [List.map_cons, List.map_cons, haddList_cons_cons, ← List.map_cons,
      haddList_eq (y :: xs), haddLeft_singleton, hadd_mk]
    simp [List.sum_cons]

end AddGroup
end DiscreteHyper

/-- Every `AddMonoidHom` `φ : G →+ G'` induces a good hypergroup homomorphism
`HypergroupHom (DiscreteHyper G) (DiscreteHyper G')`. -/
def AddMonoidHom.toHypergroupHom {G G' : Type*} [AddMonoid G] [AddMonoid G'] (φ : G →+ G') :
    HypergroupHom (DiscreteHyper G) (DiscreteHyper G') where
  toFun x := ⟨φ x.val⟩
  map_zero' := DiscreteHyper.ext φ.map_zero
  image_hadd' x y := by
    change (fun z : DiscreteHyper G ↦ (⟨φ z.val⟩ : DiscreteHyper G')) '' {⟨x.val + y.val⟩} =
      {⟨φ x.val + φ y.val⟩}; simp

/-- Definitional unfolding of `AddMonoidHom.toHypergroupHom`. -/
lemma AddMonoidHom.toHypergroupHom_def {G G' : Type*} [AddMonoid G] [AddMonoid G'] (φ : G →+ G') :
    φ.toHypergroupHom = ⟨fun x ↦ ⟨φ x.val⟩, DiscreteHyper.ext φ.map_zero, fun x y ↦ by
      change (fun z : DiscreteHyper G ↦ (⟨φ z.val⟩ : DiscreteHyper G')) '' {⟨x.val + y.val⟩} =
        {⟨φ x.val + φ y.val⟩}; simp⟩ := rfl

/-- Evaluation of the discrete hypergroup homomorphism `φ.toHypergroupHom`. -/
@[simp, grind =] theorem AddMonoidHom.toHypergroupHom_apply {G G' : Type*} [AddMonoid G]
    [AddMonoid G'] (φ : G →+ G') (x : DiscreteHyper G) : φ.toHypergroupHom x = ⟨φ x.val⟩ := rfl

/-- Nontrivial canonical hypergroup witness: `DiscreteHyper ℤ` is a nontrivial canonical
hypergroup. -/
theorem exists_canonicalHypergroup :
    ∃ H : Type, Nontrivial H ∧ Nonempty (AddCanonicalHypergroup H) :=
  ⟨DiscreteHyper ℤ, ⟨⟨0⟩, ⟨1⟩, fun h ↦ absurd (congrArg DiscreteHyper.val h) (by decide)⟩,
    ⟨inferInstance⟩⟩

/-- Nontrivial non-commutative polygroup witness: the symmetric group on the three-element type
`Option Bool`, viewed additively inside `DiscreteHyper`, forms a nontrivial `Polygroup` whose
hyperaddition is not commutative. -/
theorem exists_polygroup_not_comm :
    ∃ (H : Type) (hP : Polygroup H), Nontrivial H ∧
      ∃ x y : H, @HyperAdd.hadd H hP.toHyperAdd x y ≠ @HyperAdd.hadd H hP.toHyperAdd y x := by
  let G := Additive (Equiv.Perm (Option Bool))
  let σ₁ : Equiv.Perm (Option Bool) := Equiv.swap none (some false)
  let σ₂ : Equiv.Perm (Option Bool) := Equiv.swap (some false) (some true)
  have hne12 : σ₁ ≠ σ₂ := fun h ↦ absurd (congrArg (fun τ ↦ τ none) h) (by decide)
  have hne : σ₁ * σ₂ ≠ σ₂ * σ₁ := fun h ↦ absurd (congrArg (fun τ ↦ τ none) h) (by decide)
  refine ⟨DiscreteHyper G, inferInstance, ⟨⟨Additive.ofMul σ₁⟩, ⟨Additive.ofMul σ₂⟩, fun h ↦
    hne12 (Additive.ofMul.injective (congrArg DiscreteHyper.val h))⟩,
    ⟨Additive.ofMul σ₁⟩, ⟨Additive.ofMul σ₂⟩, fun h ↦ hne ?_⟩
  have hmem : (⟨Additive.ofMul (σ₁ * σ₂)⟩ : DiscreteHyper G) ∈
      ({⟨Additive.ofMul (σ₂ * σ₁)⟩} : Set (DiscreteHyper G)) := by
    change (⟨Additive.ofMul σ₁ + Additive.ofMul σ₂⟩ : DiscreteHyper G) ∈
      HyperAdd.hadd (⟨Additive.ofMul σ₂⟩ : DiscreteHyper G) ⟨Additive.ofMul σ₁⟩
    rw [← h]; exact Set.mem_singleton _
  exact Additive.ofMul.injective (congrArg DiscreteHyper.val (Set.mem_singleton_iff.mp hmem))

end
