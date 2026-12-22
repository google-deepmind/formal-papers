module

public import PaperLib.CategoryTheory.Operad.Algebra
public import PaperLib.CategoryTheory.Operad.Associative

import Mathlib.Algebra.Group.Ext

/-!
# Algebras over the Commutative and Associative Operads as Monoid Categories

This module completes the classification of set-theoretic algebras over the commutative operad
`Operad.comm` and the coordinate-free associative operad `Operad.assoc`:
- on a fixed carrier `A : Type v`, `comm`-algebra structures (`comm.{v} ⟶ typeEnd A`) correspond
  bijectively to `CommMonoid A` structures, with `comm`-algebra maps coinciding with monoid
  homomorphisms;
- the categories `Operad.Alg Operad.comm.{v} (Type v)` and `Operad.Alg Operad.assoc.{v} (Type v)`
  are equivalent to `CommMonCat.{v}` and `MonCat.{v}`, respectively;
- contravariant restriction along `Operad.toComm Operad.assoc.{v}` corresponds to the forgetful
  inclusion `forget₂ CommMonCat.{v} MonCat.{v}`, contravariant restriction along the order-reversal
  involution `Operad.assocOp.{v}` corresponds to the opposite-monoid autoequivalence
  `MonCat.opFunctor.{v}`, and the symmetric group `ULift.{v} (Equiv.Perm (Fin 3))` yields an
  `assoc`-algebra `permFin3AssocAlg` not isomorphic to any restricted `comm`-algebra.

## Main declarations

- `CategoryTheory.Operad.commMonoidOfCommToTypeEnd`,
  `CategoryTheory.Operad.commMonoidOfCommToTypeEnd_commToTypeEndOfCommMonoid`,
  `CategoryTheory.Operad.commToTypeEndOfCommMonoid_commMonoidOfCommToTypeEnd`,
  `CategoryTheory.Operad.commHomTypeEndEquivCommMonoid`: mutually inverse correspondence between
  `comm.{v} ⟶ typeEnd A` and `CommMonoid A`.
- `CategoryTheory.Operad.map_commToTypeEndOfCommMonoid_iff`,
  `CategoryTheory.Operad.exists_monoidHom_iff_map_commToTypeEndOfCommMonoid`: coincidence of maps
  commuting with all `comm`-algebra operations and monoid homomorphisms.
- `MonCat.opFunctor`, `MonCat.opOpNatIso`, `MonCat.opEquivalence`: opposite-monoid endofunctor
  `M ↦ Mᵐᵒᵖ` and self-equivalence `MonCat.{v} ≌ MonCat.{v}`.
- `CategoryTheory.Operad.commAlgToCommMonCat`, `CategoryTheory.Operad.commMonCatToCommAlg`,
  `CategoryTheory.Operad.commAlgEquivCommMonCat`: categorical equivalence
  `Operad.Alg Operad.comm.{v} (Type v) ≌ CommMonCat.{v}`.
- `CategoryTheory.Operad.assocAlgToMonCat`, `CategoryTheory.Operad.monCatToAssocAlg`,
  `CategoryTheory.Operad.assocAlgEquivMonCat`: categorical equivalence
  `Operad.Alg Operad.assoc.{v} (Type v) ≌ MonCat.{v}`.
- `CategoryTheory.Operad.commAlgRestrictToCommMulEquiv`,
  `CategoryTheory.Operad.commAlgRestrictToCommIso`,
  `CategoryTheory.Operad.assocAlgRestrictOpMulEquiv`,
  `CategoryTheory.Operad.assocAlgRestrictOpIso`, `CategoryTheory.Operad.permFin3AssocAlg`,
  `CategoryTheory.Operad.not_exists_commAlg_iso_permFin3AssocAlg`: compatibility of operadic
  restriction with `forget₂ CommMonCat MonCat` and `MonCat.opFunctor`, and non-lifting of the
  `Equiv.Perm (Fin 3)` `assoc`-algebra along `toComm assoc`.

## References

* Dylan Rupel, David I. Spivak, *The operad of temporal wiring diagrams: formalizing a graphical
  language for discrete-time processes*, arXiv:1307.6894 (2013) (source licensed under CC BY
  3.0).
-/

@[expose] public section

universe v

namespace MonCat

open CategoryTheory

/-- The opposite-monoid endofunctor `MonCat.{v} ⥤ MonCat.{v}` sending each monoid `M` to `Mᵐᵒᵖ`
and each monoid homomorphism `f : M →* N` to `f.op : Mᵐᵒᵖ →* Nᵐᵒᵖ`. -/
def opFunctor : MonCat.{v} ⥤ MonCat.{v} where
  obj M := MonCat.of Mᵐᵒᵖ
  map f := MonCat.ofHom f.hom.op
  map_id _ := by ext x; cases x; rfl
  map_comp _ _ := by ext x; cases x; rfl

/-- Object action of `MonCat.opFunctor`. -/
@[simp, grind =]
lemma opFunctor_obj (M : MonCat.{v}) : opFunctor.obj M = MonCat.of Mᵐᵒᵖ := rfl

/-- Morphism action of `MonCat.opFunctor`. -/
@[simp, grind =]
lemma opFunctor_map {M N : MonCat.{v}} (f : M ⟶ N) :
    opFunctor.map f = MonCat.ofHom f.hom.op := rfl

/-- Canonical natural isomorphism `𝟭 MonCat.{v} ≅ opFunctor ⋙ opFunctor` given componentwise by
`MulEquiv.opOp`. -/
def opOpNatIso : 𝟭 MonCat.{v} ≅ opFunctor.{v} ⋙ opFunctor.{v} :=
  NatIso.ofComponents (fun M ↦ (MulEquiv.opOp M).toMonCatIso) fun _ ↦ by ext; rfl

/-- Forward component of `MonCat.opOpNatIso` at a monoid `M`. -/
@[simp, grind =]
lemma opOpNatIso_hom_app (M : MonCat.{v}) :
    opOpNatIso.hom.app M = MonCat.ofHom (MulEquiv.opOp M).toMonoidHom := rfl

/-- Inverse component of `MonCat.opOpNatIso` at a monoid `M`. -/
@[simp, grind =]
lemma opOpNatIso_inv_app (M : MonCat.{v}) :
    opOpNatIso.inv.app M = MonCat.ofHom (MulEquiv.opOp M).symm.toMonoidHom := rfl

/-- The involutive opposite-monoid autoequivalence `MonCat.{v} ≌ MonCat.{v}`. -/
def opEquivalence : MonCat.{v} ≌ MonCat.{v} where
  functor := opFunctor
  inverse := opFunctor
  unitIso := opOpNatIso
  counitIso := opOpNatIso.symm
  functor_unitIso_comp _ := by ext x; cases x; rfl

/-- Forward functor of `MonCat.opEquivalence`. -/
@[simp, grind =]
lemma opEquivalence_functor : opEquivalence.{v}.functor = opFunctor.{v} := rfl

/-- Inverse functor of `MonCat.opEquivalence`. -/
@[simp, grind =]
lemma opEquivalence_inverse : opEquivalence.{v}.inverse = opFunctor.{v} := rfl

end MonCat

namespace CategoryTheory

namespace Operad

section CommMonoidClassification

/-- `CommMonoid A` structure extracted from an operad morphism `α : comm.{v} ⟶ typeEnd A`, with
unit `α.app (I := Fin 0) PUnit.unit Fin.elim0` and binary product
`a * b = α.app (I := Fin 2) PUnit.unit (fun i ↦ if i = 0 then a else b)`. -/
@[instance_reducible]
def commMonoidOfCommToTypeEnd {A : Type v} (α : comm.{v} ⟶ typeEnd A) : CommMonoid A where
  toMonoid := monoidOfAssocToTypeEnd (toComm assoc.{v} ≫ α)
  mul_comm a b := by
    let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let u : Fin 2 → A := fun i ↦ if i = 0 then a else b
    have h := congrFun (α.map_reindex τ (PUnit.unit : comm.{v}.Op (Fin 2))) u
    exact h.trans (congrArg (α.app PUnit.unit) <| funext fun i ↦ by fin_cases i <;> rfl)

/-- Underlying `Monoid` of `commMonoidOfCommToTypeEnd α`, obtained by restriction along
`toComm assoc`. -/
lemma commMonoidOfCommToTypeEnd_toMonoid {A : Type v} (α : comm.{v} ⟶ typeEnd A) :
    (commMonoidOfCommToTypeEnd α).toMonoid = monoidOfAssocToTypeEnd (toComm assoc.{v} ≫ α) :=
  rfl

/-- Unit element of `commMonoidOfCommToTypeEnd α`. -/
lemma commMonoidOfCommToTypeEnd_one {A : Type v} (α : comm.{v} ⟶ typeEnd A) :
    (commMonoidOfCommToTypeEnd α).one = α.app (I := Fin 0) PUnit.unit Fin.elim0 := rfl

/-- Binary multiplication of `commMonoidOfCommToTypeEnd α`. -/
lemma commMonoidOfCommToTypeEnd_mul {A : Type v} (α : comm.{v} ⟶ typeEnd A) (a b : A) :
    (commMonoidOfCommToTypeEnd α).mul a b =
      α.app (I := Fin 2) PUnit.unit (fun i ↦ if i = 0 then a else b) := rfl

/-- Extracting the commutative monoid from `commToTypeEndOfCommMonoid A` recovers the original
`CommMonoid A` instance. -/
@[simp, grind =]
theorem commMonoidOfCommToTypeEnd_commToTypeEndOfCommMonoid (A : Type v) [m : CommMonoid A] :
    commMonoidOfCommToTypeEnd (commToTypeEndOfCommMonoid A) = m := by
  refine CommMonoid.ext (funext fun a ↦ funext fun b ↦ ?_)
  have hm : (commMonoidOfCommToTypeEnd (commToTypeEndOfCommMonoid A)).toMonoid = m.toMonoid := by
    rw [commMonoidOfCommToTypeEnd_toMonoid, toComm_comp_commToTypeEndOfCommMonoid,
      monoidOfAssocToTypeEnd_assocToTypeEndOfMonoid]
  exact congrFun (congrFun (congrArg (fun inst : Monoid A ↦ inst.mul) hm) a) b

/-- Forming the `comm`-algebra morphism of `commMonoidOfCommToTypeEnd α` recovers `α` on all
finite input sets. -/
theorem commToTypeEndOfCommMonoid_commMonoidOfCommToTypeEnd {A : Type v}
    (α : comm.{v} ⟶ typeEnd A) :
    @commToTypeEndOfCommMonoid A (commMonoidOfCommToTypeEnd α) = α := by
  let cm : CommMonoid A := commMonoidOfCommToTypeEnd α
  have hcomp : toComm assoc.{v} ≫ @commToTypeEndOfCommMonoid A cm = toComm assoc.{v} ≫ α := by
    rw [@toComm_comp_commToTypeEndOfCommMonoid A cm]
    exact assocToTypeEndOfMonoid_monoidOfAssocToTypeEnd (toComm assoc.{v} ≫ α)
  ext I _ θ
  let θ₀ : assoc.{v}.Op I := ULift.up (pullbackLinearOrder (Finite.equivFin I) inferInstance)
  have h₀ := congrArg (fun k : assoc.{v} ⟶ typeEnd A ↦ k.app θ₀) hcomp
  simpa only [comp_app, Subsingleton.elim ((toComm assoc.{v}).app θ₀) θ] using h₀

/-- Canonical bijection `(comm.{v} ⟶ typeEnd A) ≃ CommMonoid A` classifying set-theoretic algebras
over the commutative operad as commutative monoids. -/
noncomputable def commHomTypeEndEquivCommMonoid (A : Type v) :
    (comm.{v} ⟶ typeEnd A) ≃ CommMonoid A where
  toFun := commMonoidOfCommToTypeEnd
  invFun m := @commToTypeEndOfCommMonoid A m
  left_inv := commToTypeEndOfCommMonoid_commMonoidOfCommToTypeEnd
  right_inv m := @commMonoidOfCommToTypeEnd_commToTypeEndOfCommMonoid A m

/-- Forward application of `commHomTypeEndEquivCommMonoid`. -/
@[simp, grind =]
lemma commHomTypeEndEquivCommMonoid_apply {A : Type v} (α : comm.{v} ⟶ typeEnd A) :
    commHomTypeEndEquivCommMonoid A α = commMonoidOfCommToTypeEnd α := rfl

/-- Inverse application of `commHomTypeEndEquivCommMonoid`. -/
@[simp, grind =]
lemma commHomTypeEndEquivCommMonoid_symm_apply (A : Type v) (m : CommMonoid A) :
    (commHomTypeEndEquivCommMonoid A).symm m = @commToTypeEndOfCommMonoid A m := rfl

/-- Evaluating `commToTypeEndOfCommMonoid A` on the empty index set `Fin 0` yields `1`. -/
lemma commToTypeEndOfCommMonoid_fin_zero (A : Type v) [CommMonoid A]
    (θ : comm.{v}.Op (Fin 0)) (a : Fin 0 → A) :
    (commToTypeEndOfCommMonoid A).app θ a = 1 := by
  simp

/-- Evaluating `commToTypeEndOfCommMonoid A` on `Fin 2` yields the binary product `a 0 * a 1`. -/
lemma commToTypeEndOfCommMonoid_fin_two (A : Type v) [CommMonoid A]
    (θ : comm.{v}.Op (Fin 2)) (a : Fin 2 → A) :
    (commToTypeEndOfCommMonoid A).app θ a = a 0 * a 1 := by
  have h := congrFun (congrArg (fun k : assoc.{v} ⟶ typeEnd A ↦ k.app (assocStdOp 2))
    (toComm_comp_commToTypeEndOfCommMonoid A)) a
  rw [comp_app, Subsingleton.elim ((toComm assoc.{v}).app (assocStdOp 2)) θ,
    assocToTypeEndOfMonoid_app, assocStdOp_down, orderedProd_fin_two_std] at h
  exact h

/-- A map `f : A → B` between commutative monoids commutes with all operations of
`commToTypeEndOfCommMonoid` if and only if `f` preserves `1` and `*` (equivalently lifts to a
`MonoidHom` `A →* B`). -/
theorem map_commToTypeEndOfCommMonoid_iff {A B : Type v} [CommMonoid A] [CommMonoid B]
    (f : A → B) :
    (∀ {I : Type} [Finite I] (θ : comm.{v}.Op I) (a : I → A),
      f ((commToTypeEndOfCommMonoid A).app θ a) = (commToTypeEndOfCommMonoid B).app θ (f ∘ a)) ↔
      f 1 = 1 ∧ ∀ x y : A, f (x * y) = f x * f y := by
  rw [← map_assocToTypeEndOfMonoid_iff]
  constructor
  · intro hf I _ θ a
    rw [← toComm_comp_commToTypeEndOfCommMonoid A, ← toComm_comp_commToTypeEndOfCommMonoid B,
      comp_app, comp_app]
    exact hf ((toComm assoc.{v}).app θ) a
  · intro hf I _ θ a
    let θ₀ : assoc.{v}.Op I := ULift.up (pullbackLinearOrder (Finite.equivFin I) inferInstance)
    have h := hf θ₀ a
    rw [← toComm_comp_commToTypeEndOfCommMonoid A, ← toComm_comp_commToTypeEndOfCommMonoid B,
      comp_app, comp_app, Subsingleton.elim ((toComm assoc.{v}).app θ₀) θ] at h
    exact h

/-- Equivalent `MonoidHom`-lifting form of `map_commToTypeEndOfCommMonoid_iff`. -/
theorem exists_monoidHom_iff_map_commToTypeEndOfCommMonoid {A B : Type v}
    [CommMonoid A] [CommMonoid B] (f : A → B) :
    (∃ φ : A →* B, ⇑φ = f) ↔
      ∀ {I : Type} [Finite I] (θ : comm.{v}.Op I) (a : I → A),
        f ((commToTypeEndOfCommMonoid A).app θ a) =
          (commToTypeEndOfCommMonoid B).app θ (f ∘ a) := by
  rw [map_commToTypeEndOfCommMonoid_iff]
  exact ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ ⟨φ.map_one, φ.map_mul⟩,
    fun ⟨h1, hmul⟩ ↦ ⟨{ toFun := f, map_one' := h1, map_mul' := hmul }, rfl⟩⟩

end CommMonoidClassification

section CategoricalEquivalences

private lemma typeAlg_hom_apply_act {O : Operad.{v}} {A B : Alg O (Type v)} (f : A ⟶ B)
    {I : Type} [Finite I] (θ : O.Op I) (a : I → A.carrier) :
    f.hom (fun _ ↦ A.act θ a) = B.act θ (fun i ↦ f.hom (fun _ ↦ a i)) :=
  (Alg.type_map_act_iff f.hom).mp f.map_act θ a

private lemma eqToHom_typeAlg_hom_apply {O : Operad.{v}} {A B : Alg O (Type v)} (h : A = B)
    (u : PUnit → A.carrier) :
    (eqToHom h).hom u = cast (congrArg Alg.carrier h) (u PUnit.unit) := by
  subst h; rfl

private lemma eqToHom_commMonCat_hom_apply {M N : CommMonCat.{v}} (h : M = N) (x : M) :
    (eqToHom h : M ⟶ N).hom x = cast (congrArg CommMonCat.carrier h) x := by
  subst h; rfl

private lemma eqToHom_monCat_hom_apply {M N : MonCat.{v}} (h : M = N) (x : M) :
    (eqToHom h : M ⟶ N).hom x = cast (congrArg MonCat.carrier h) x := by
  subst h; rfl

/-- Functor `Alg comm.{v} (Type v) ⥤ CommMonCat.{v}` equipping each `comm`-algebra carrier with
`commMonoidOfCommToTypeEnd A.toTypeEndHom`. -/
def commAlgToCommMonCat : Alg comm.{v} (Type v) ⥤ CommMonCat.{v} where
  obj A := @CommMonCat.of A.carrier (commMonoidOfCommToTypeEnd A.toTypeEndHom)
  map {A B} f :=
    let _ : CommMonoid A.carrier := commMonoidOfCommToTypeEnd A.toTypeEndHom
    let _ : CommMonoid B.carrier := commMonoidOfCommToTypeEnd B.toTypeEndHom
    have hEqA := commToTypeEndOfCommMonoid_commMonoidOfCommToTypeEnd A.toTypeEndHom
    have hEqB := commToTypeEndOfCommMonoid_commMonoidOfCommToTypeEnd B.toTypeEndHom
    have hf : (fun x ↦ f.hom (fun _ ↦ x)) 1 = 1 ∧
        ∀ x y : A.carrier, (fun z ↦ f.hom (fun _ ↦ z)) (x * y) =
          f.hom (fun _ ↦ x) * f.hom (fun _ ↦ y) :=
      (map_commToTypeEndOfCommMonoid_iff (fun x ↦ f.hom (fun _ ↦ x))).mp fun θ a ↦ by
        rw [hEqA, hEqB]
        exact typeAlg_hom_apply_act f θ a
    @CommMonCat.ofHom A.carrier B.carrier _ _
      { toFun := fun x ↦ f.hom (fun _ ↦ x)
        map_one' := hf.1
        map_mul' := hf.2 }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Underlying carrier type of `commAlgToCommMonCat.obj A`. -/
lemma commAlgToCommMonCat_obj_coe (A : Alg comm.{v} (Type v)) :
    (commAlgToCommMonCat.obj A : Type v) = A.carrier := rfl

/-- Underlying map of `commAlgToCommMonCat.map f`. -/
@[simp, grind =]
lemma commAlgToCommMonCat_map_apply {A B : Alg comm.{v} (Type v)} (f : A ⟶ B) (x : A.carrier) :
    commAlgToCommMonCat.map f x = f.hom (fun _ ↦ x) := rfl

/-- Functor `CommMonCat.{v} ⥤ Alg comm.{v} (Type v)` equipping each commutative monoid with its
unordered finite-product `comm`-algebra structure `commToTypeEndOfCommMonoid`. -/
noncomputable def commMonCatToCommAlg : CommMonCat.{v} ⥤ Alg comm.{v} (Type v) where
  obj M := Alg.ofTypeEndHom M (commToTypeEndOfCommMonoid M)
  map {M N} f := Alg.mkTypeHom (⇑f.hom)
    ((map_commToTypeEndOfCommMonoid_iff (⇑f.hom)).mpr ⟨f.hom.map_one, f.hom.map_mul⟩)
  map_id _ := by ext : 1; funext _; rfl
  map_comp _ _ := by ext : 1; funext _; rfl

/-- Carrier type of `commMonCatToCommAlg.obj M`. -/
@[simp, grind =]
lemma commMonCatToCommAlg_obj_carrier (M : CommMonCat.{v}) :
    (commMonCatToCommAlg.obj M).carrier = M := rfl

/-- Operadic action of `commMonCatToCommAlg.obj M`. -/
@[simp, grind =]
lemma commMonCatToCommAlg_obj_act (M : CommMonCat.{v}) {I : Type} [Finite I]
    (θ : comm.{v}.Op I) (a : I → M) :
    (commMonCatToCommAlg.obj M).act θ a = (commToTypeEndOfCommMonoid M).app θ a := rfl

/-- Underlying map of `commMonCatToCommAlg.map f`. -/
@[simp, grind =]
lemma commMonCatToCommAlg_map_hom_apply {M N : CommMonCat.{v}} (f : M ⟶ N) (u : PUnit → M) :
    (commMonCatToCommAlg.map f).hom u = f (u PUnit.unit) := rfl

/-- Roundtrip equality `A = commMonCatToCommAlg.obj (commAlgToCommMonCat.obj A)` for any
`comm`-algebra `A` in `Type v`. -/
theorem commAlgToCommMonCat_eta (A : Alg comm.{v} (Type v)) :
    A = commMonCatToCommAlg.obj (commAlgToCommMonCat.obj A) :=
  (Alg.ofTypeEndHom_toTypeEndHom A).symm.trans
    (congrArg (Alg.ofTypeEndHom A.carrier)
      (commToTypeEndOfCommMonoid_commMonoidOfCommToTypeEnd A.toTypeEndHom).symm)

/-- Roundtrip equality `commAlgToCommMonCat.obj (commMonCatToCommAlg.obj M) = M` for any
`M : CommMonCat.{v}`. -/
@[simp, grind =]
theorem commAlgToCommMonCat_commMonCatToCommAlg_obj (M : CommMonCat.{v}) :
    commAlgToCommMonCat.obj (commMonCatToCommAlg.obj M) = M := by
  cases M with | @mk carrier str =>
  exact congrArg (@CommMonCat.mk carrier)
    (@commMonoidOfCommToTypeEnd_commToTypeEndOfCommMonoid carrier str)

/-- Equivalence of categories `Operad.Alg Operad.comm.{v} (Type v) ≌ CommMonCat.{v}` identifying
set-theoretic algebras over the commutative operad with commutative monoids. -/
noncomputable def commAlgEquivCommMonCat : Alg comm.{v} (Type v) ≌ CommMonCat.{v} where
  functor := commAlgToCommMonCat
  inverse := commMonCatToCommAlg
  unitIso := NatIso.ofComponents (fun A ↦ eqToIso (commAlgToCommMonCat_eta A)) fun {A B} f ↦ by
    ext : 1; funext u
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
      Alg.comp_hom, eqToIso.hom]
    change (eqToHom (commAlgToCommMonCat_eta B)).hom (fun _ ↦ f.hom u) =
      f.hom (fun _ ↦ (eqToHom (commAlgToCommMonCat_eta A)).hom u)
    rw [eqToHom_typeAlg_hom_apply, eqToHom_typeAlg_hom_apply]
    exact congrArg f.hom (funext fun ⟨⟩ ↦ rfl)
  counitIso := NatIso.ofComponents
      (fun M ↦ eqToIso (commAlgToCommMonCat_commMonCatToCommAlg_obj M)) fun {M N} f ↦ by
    ext x
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
      CommMonCat.hom_comp, MonoidHom.comp_apply, eqToIso.hom, eqToHom_commMonCat_hom_apply]
    rfl
  functor_unitIso_comp A := by
    ext x
    simp only [Functor.id_obj, Functor.comp_obj, CommMonCat.hom_comp, CommMonCat.hom_id,
      MonoidHom.comp_apply, MonoidHom.id_apply, NatIso.ofComponents_hom_app, eqToIso.hom,
      eqToHom_commMonCat_hom_apply]
    have hx : (commAlgToCommMonCat.map (eqToHom (commAlgToCommMonCat_eta A))).hom x =
        cast (congrArg Alg.carrier (commAlgToCommMonCat_eta A)) x :=
      eqToHom_typeAlg_hom_apply (commAlgToCommMonCat_eta A) (fun _ ↦ x)
    rw [hx]
    rfl

/-- Forward functor of `commAlgEquivCommMonCat`. -/
@[simp, grind =]
lemma commAlgEquivCommMonCat_functor :
    commAlgEquivCommMonCat.{v}.functor = commAlgToCommMonCat.{v} := rfl

/-- Inverse functor of `commAlgEquivCommMonCat`. -/
@[simp, grind =]
lemma commAlgEquivCommMonCat_inverse :
    commAlgEquivCommMonCat.{v}.inverse = commMonCatToCommAlg.{v} := rfl

/-- Functor `Alg assoc.{v} (Type v) ⥤ MonCat.{v}` equipping each `assoc`-algebra carrier with
`monoidOfAssocToTypeEnd A.toTypeEndHom`. -/
def assocAlgToMonCat : Alg assoc.{v} (Type v) ⥤ MonCat.{v} where
  obj A := @MonCat.of A.carrier (monoidOfAssocToTypeEnd A.toTypeEndHom)
  map {A B} f :=
    let _ : Monoid A.carrier := monoidOfAssocToTypeEnd A.toTypeEndHom
    let _ : Monoid B.carrier := monoidOfAssocToTypeEnd B.toTypeEndHom
    have hEqA := assocToTypeEndOfMonoid_monoidOfAssocToTypeEnd A.toTypeEndHom
    have hEqB := assocToTypeEndOfMonoid_monoidOfAssocToTypeEnd B.toTypeEndHom
    have hf : (fun x ↦ f.hom (fun _ ↦ x)) 1 = 1 ∧
        ∀ x y : A.carrier, (fun z ↦ f.hom (fun _ ↦ z)) (x * y) =
          f.hom (fun _ ↦ x) * f.hom (fun _ ↦ y) :=
      (map_assocToTypeEndOfMonoid_iff (fun x ↦ f.hom (fun _ ↦ x))).mp fun θ a ↦ by
        rw [hEqA, hEqB]
        exact typeAlg_hom_apply_act f θ a
    @MonCat.ofHom A.carrier B.carrier _ _
      { toFun := fun x ↦ f.hom (fun _ ↦ x)
        map_one' := hf.1
        map_mul' := hf.2 }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Underlying carrier type of `assocAlgToMonCat.obj A`. -/
lemma assocAlgToMonCat_obj_coe (A : Alg assoc.{v} (Type v)) :
    (assocAlgToMonCat.obj A : Type v) = A.carrier := rfl

/-- Underlying map of `assocAlgToMonCat.map f`. -/
@[simp, grind =]
lemma assocAlgToMonCat_map_apply {A B : Alg assoc.{v} (Type v)} (f : A ⟶ B) (x : A.carrier) :
    assocAlgToMonCat.map f x = f.hom (fun _ ↦ x) := rfl

/-- Functor `MonCat.{v} ⥤ Alg assoc.{v} (Type v)` equipping each monoid with its ordered
finite-product `assoc`-algebra structure `assocToTypeEndOfMonoid`. -/
noncomputable def monCatToAssocAlg : MonCat.{v} ⥤ Alg assoc.{v} (Type v) where
  obj M := Alg.ofTypeEndHom M (assocToTypeEndOfMonoid M)
  map {M N} f := Alg.mkTypeHom (⇑f.hom)
    ((map_assocToTypeEndOfMonoid_iff (⇑f.hom)).mpr ⟨f.hom.map_one, f.hom.map_mul⟩)
  map_id _ := by ext : 1; funext _; rfl
  map_comp _ _ := by ext : 1; funext _; rfl

/-- Carrier type of `monCatToAssocAlg.obj M`. -/
@[simp, grind =]
lemma monCatToAssocAlg_obj_carrier (M : MonCat.{v}) :
    (monCatToAssocAlg.obj M).carrier = M := rfl

/-- Operadic action of `monCatToAssocAlg.obj M`. -/
@[simp, grind =]
lemma monCatToAssocAlg_obj_act (M : MonCat.{v}) {I : Type} [Finite I]
    (θ : assoc.{v}.Op I) (a : I → M) :
    (monCatToAssocAlg.obj M).act θ a = (assocToTypeEndOfMonoid M).app θ a := rfl

/-- Underlying map of `monCatToAssocAlg.map f`. -/
@[simp, grind =]
lemma monCatToAssocAlg_map_hom_apply {M N : MonCat.{v}} (f : M ⟶ N) (u : PUnit → M) :
    (monCatToAssocAlg.map f).hom u = f (u PUnit.unit) := rfl

/-- Roundtrip equality `A = monCatToAssocAlg.obj (assocAlgToMonCat.obj A)` for any
`assoc`-algebra `A` in `Type v`. -/
theorem assocAlgToMonCat_eta (A : Alg assoc.{v} (Type v)) :
    A = monCatToAssocAlg.obj (assocAlgToMonCat.obj A) :=
  (Alg.ofTypeEndHom_toTypeEndHom A).symm.trans
    (congrArg (Alg.ofTypeEndHom A.carrier)
      (assocToTypeEndOfMonoid_monoidOfAssocToTypeEnd A.toTypeEndHom).symm)

/-- Roundtrip equality `assocAlgToMonCat.obj (monCatToAssocAlg.obj M) = M` for any
`M : MonCat.{v}`. -/
@[simp, grind =]
theorem assocAlgToMonCat_monCatToAssocAlg_obj (M : MonCat.{v}) :
    assocAlgToMonCat.obj (monCatToAssocAlg.obj M) = M := by
  cases M with | @mk carrier str =>
  exact congrArg (@MonCat.mk carrier)
    (@monoidOfAssocToTypeEnd_assocToTypeEndOfMonoid carrier str)

/-- Equivalence of categories `Operad.Alg Operad.assoc.{v} (Type v) ≌ MonCat.{v}` identifying
set-theoretic algebras over the coordinate-free associative operad with monoids. -/
noncomputable def assocAlgEquivMonCat : Alg assoc.{v} (Type v) ≌ MonCat.{v} where
  functor := assocAlgToMonCat
  inverse := monCatToAssocAlg
  unitIso := NatIso.ofComponents (fun A ↦ eqToIso (assocAlgToMonCat_eta A)) fun {A B} f ↦ by
    ext : 1; funext u
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
      Alg.comp_hom, eqToIso.hom]
    change (eqToHom (assocAlgToMonCat_eta B)).hom (fun _ ↦ f.hom u) =
      f.hom (fun _ ↦ (eqToHom (assocAlgToMonCat_eta A)).hom u)
    rw [eqToHom_typeAlg_hom_apply, eqToHom_typeAlg_hom_apply]
    exact congrArg f.hom (funext fun ⟨⟩ ↦ rfl)
  counitIso := NatIso.ofComponents
      (fun M ↦ eqToIso (assocAlgToMonCat_monCatToAssocAlg_obj M)) fun {M N} f ↦ by
    ext x
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
      MonCat.hom_comp, MonoidHom.comp_apply, eqToIso.hom, eqToHom_monCat_hom_apply]
    rfl
  functor_unitIso_comp A := by
    ext x
    simp only [Functor.id_obj, Functor.comp_obj, MonCat.hom_comp, MonCat.hom_id,
      MonoidHom.comp_apply, MonoidHom.id_apply, NatIso.ofComponents_hom_app, eqToIso.hom,
      eqToHom_monCat_hom_apply]
    have hx : (assocAlgToMonCat.map (eqToHom (assocAlgToMonCat_eta A))).hom x =
        cast (congrArg Alg.carrier (assocAlgToMonCat_eta A)) x :=
      eqToHom_typeAlg_hom_apply (assocAlgToMonCat_eta A) (fun _ ↦ x)
    rw [hx]
    rfl

/-- Forward functor of `assocAlgEquivMonCat`. -/
@[simp, grind =]
lemma assocAlgEquivMonCat_functor :
    assocAlgEquivMonCat.{v}.functor = assocAlgToMonCat.{v} := rfl

/-- Inverse functor of `assocAlgEquivMonCat`. -/
@[simp, grind =]
lemma assocAlgEquivMonCat_inverse :
    assocAlgEquivMonCat.{v}.inverse = monCatToAssocAlg.{v} := rfl

/-- Componentwise multiplicative equivalence identifying the restriction along `toComm assoc` of
`commMonCatToCommAlg.obj M` with `(forget₂ CommMonCat MonCat).obj M`. -/
def commAlgRestrictToCommMulEquiv (M : CommMonCat.{v}) :
    (assocAlgToMonCat.obj ((Alg.restrict (toComm assoc.{v}) (Type v)).obj
      (commMonCatToCommAlg.obj M))) ≃* (forget₂ CommMonCat.{v} MonCat.{v}).obj M where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' a b := by
    have h := commToTypeEndOfCommMonoid_fin_two M ((toComm assoc.{v}).app (assocStdOp 2))
      (fun i ↦ if i = 0 then (a : M) else (b : M))
    exact h.trans (by simp)

/-- Definitional expansion of `commAlgRestrictToCommMulEquiv`. -/
lemma commAlgRestrictToCommMulEquiv_def (M : CommMonCat.{v}) :
    commAlgRestrictToCommMulEquiv M =
      { toFun := fun x ↦ x
        invFun := fun x ↦ x
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := (commAlgRestrictToCommMulEquiv M).map_mul' } := rfl

/-- Forward application of `commAlgRestrictToCommMulEquiv`. -/
@[simp, grind =]
lemma commAlgRestrictToCommMulEquiv_apply (M : CommMonCat.{v})
    (x : assocAlgToMonCat.obj ((Alg.restrict (toComm assoc.{v}) (Type v)).obj
      (commMonCatToCommAlg.obj M))) :
    @DFunLike.coe (_ ≃* M) _ (fun _ ↦ M) EquivLike.toFunLike
      (commAlgRestrictToCommMulEquiv M) x = x := rfl

/-- Inverse application of `commAlgRestrictToCommMulEquiv`. -/
@[simp, grind =]
lemma commAlgRestrictToCommMulEquiv_symm_apply (M : CommMonCat.{v}) (x : M) :
    @DFunLike.coe (M ≃* _) M (fun _ ↦ _) EquivLike.toFunLike
      (@MulEquiv.symm _ M _ _ (commAlgRestrictToCommMulEquiv M)) x = x := rfl

/-- Under `commAlgEquivCommMonCat` and `assocAlgEquivMonCat`, contravariant restriction of algebras
along `toComm assoc : assoc ⟶ comm` corresponds naturally to the forgetful functor
`forget₂ CommMonCat MonCat`. -/
noncomputable def commAlgRestrictToCommIso :
    commAlgEquivCommMonCat.{v}.inverse ⋙ Alg.restrict (toComm assoc.{v}) (Type v) ⋙
      assocAlgEquivMonCat.{v}.functor ≅ forget₂ CommMonCat.{v} MonCat.{v} :=
  NatIso.ofComponents
    (fun M ↦ (commAlgRestrictToCommMulEquiv M).toMonCatIso)
    fun _ ↦ by ext; rfl

/-- Forward component of `commAlgRestrictToCommIso` at a commutative monoid `M`. -/
@[simp, grind =]
lemma commAlgRestrictToCommIso_hom_app (M : CommMonCat.{v}) :
    commAlgRestrictToCommIso.hom.app M =
      MonCat.ofHom (commAlgRestrictToCommMulEquiv M).toMonoidHom := rfl

/-- Inverse component of `commAlgRestrictToCommIso` at a commutative monoid `M`. -/
@[simp, grind =]
lemma commAlgRestrictToCommIso_inv_app (M : CommMonCat.{v}) :
    commAlgRestrictToCommIso.inv.app M =
      MonCat.ofHom (commAlgRestrictToCommMulEquiv M).symm.toMonoidHom := rfl

/-- Componentwise multiplicative equivalence identifying the restriction along `assocOp` of
`monCatToAssocAlg.obj M` with the opposite monoid `MonCat.opFunctor.obj M`. -/
def assocAlgRestrictOpMulEquiv (M : MonCat.{v}) :
    (assocAlgToMonCat.obj ((Alg.restrict assocOp.{v} (Type v)).obj
      (monCatToAssocAlg.obj M))) ≃* MonCat.opFunctor.obj M where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' a b := by
    apply MulOpposite.unop_injective
    dsimp only [MulOpposite.unop_op]
    have hmul : (a * b : M) =
        (monoidOfAssocToTypeEnd (assocOp.{v} ≫ assocToTypeEndOfMonoid M)).mul a b := rfl
    exact hmul.trans (monoidOfAssocOpComp_mul M a b)

/-- Definitional expansion of `assocAlgRestrictOpMulEquiv`. -/
lemma assocAlgRestrictOpMulEquiv_def (M : MonCat.{v}) :
    assocAlgRestrictOpMulEquiv M =
      { toFun := MulOpposite.op
        invFun := MulOpposite.unop
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := (assocAlgRestrictOpMulEquiv M).map_mul' } := rfl

/-- Forward application of `assocAlgRestrictOpMulEquiv`. -/
@[simp, grind =]
lemma assocAlgRestrictOpMulEquiv_apply (M : MonCat.{v})
    (x : assocAlgToMonCat.obj ((Alg.restrict assocOp.{v} (Type v)).obj
      (monCatToAssocAlg.obj M))) :
    @DFunLike.coe
      (@MulEquiv _ Mᵐᵒᵖ _ (MonCat.opFunctor.obj M).str.toMulOneClass.toMulOne.toMul)
      _ (fun _ ↦ Mᵐᵒᵖ)
      (@EquivLike.toFunLike (_ ≃* MonCat.opFunctor.obj M) _ (MonCat.opFunctor.obj M)
        MulEquiv.instEquivLike)
      (assocAlgRestrictOpMulEquiv M) x = MulOpposite.op (α := M) x := rfl

/-- Inverse application of `assocAlgRestrictOpMulEquiv`. -/
@[simp, grind =]
lemma assocAlgRestrictOpMulEquiv_symm_apply (M : MonCat.{v})
    (x : MonCat.opFunctor.obj M) :
    @DFunLike.coe
      (@MulEquiv Mᵐᵒᵖ _ (MonCat.opFunctor.obj M).str.toMulOneClass.toMulOne.toMul _)
      Mᵐᵒᵖ (fun _ ↦ _)
      (@EquivLike.toFunLike (MonCat.opFunctor.obj M ≃* _) (MonCat.opFunctor.obj M) _
        MulEquiv.instEquivLike)
      (@MulEquiv.symm _ Mᵐᵒᵖ _ (MonCat.opFunctor.obj M).str.toMulOneClass.toMulOne.toMul
        (assocAlgRestrictOpMulEquiv M)) x = MulOpposite.unop (α := M) x := rfl

/-- Under `assocAlgEquivMonCat`, contravariant restriction of algebras along the order-reversal
involution `assocOp : assoc ⟶ assoc` corresponds naturally to `MonCat.opFunctor`. -/
noncomputable def assocAlgRestrictOpIso :
    assocAlgEquivMonCat.{v}.inverse ⋙ Alg.restrict assocOp.{v} (Type v) ⋙
      assocAlgEquivMonCat.{v}.functor ≅ MonCat.opFunctor.{v} :=
  NatIso.ofComponents
    (fun M ↦ (assocAlgRestrictOpMulEquiv M).toMonCatIso)
    fun _ ↦ by ext; rfl

/-- Forward component of `assocAlgRestrictOpIso` at a monoid `M`. -/
@[simp, grind =]
lemma assocAlgRestrictOpIso_hom_app (M : MonCat.{v}) :
    assocAlgRestrictOpIso.hom.app M =
      MonCat.ofHom (assocAlgRestrictOpMulEquiv M).toMonoidHom := rfl

/-- Inverse component of `assocAlgRestrictOpIso` at a monoid `M`. -/
@[simp, grind =]
lemma assocAlgRestrictOpIso_inv_app (M : MonCat.{v}) :
    assocAlgRestrictOpIso.inv.app M =
      MonCat.ofHom (assocAlgRestrictOpMulEquiv M).symm.toMonoidHom := rfl

/-- Canonical `assoc`-algebra in `Type v` carried by the symmetric group
`ULift.{v} (Equiv.Perm (Fin 3))`. -/
noncomputable def permFin3AssocAlg : Alg assoc.{v} (Type v) :=
  Alg.ofTypeEndHom (ULift.{v} (Equiv.Perm (Fin 3)))
    (assocToTypeEndOfMonoid (ULift.{v} (Equiv.Perm (Fin 3))))

/-- Carrier type of `permFin3AssocAlg`. -/
@[simp, grind =]
lemma permFin3AssocAlg_carrier :
    permFin3AssocAlg.{v}.carrier = ULift.{v} (Equiv.Perm (Fin 3)) := rfl

/-- Underlying operad morphism `assoc ⟶ typeEnd (ULift (Equiv.Perm (Fin 3)))` of
`permFin3AssocAlg`. -/
@[simp, grind =]
lemma permFin3AssocAlg_toTypeEndHom :
    permFin3AssocAlg.{v}.toTypeEndHom =
      assocToTypeEndOfMonoid (ULift.{v} (Equiv.Perm (Fin 3))) := rfl

/-- The `assoc`-algebra `permFin3AssocAlg` on `ULift.{v} (Equiv.Perm (Fin 3))` is not isomorphic in
`Operad.Alg Operad.assoc.{v} (Type v)` to the restriction along `toComm assoc` of any
`comm`-algebra. -/
theorem not_exists_commAlg_iso_permFin3AssocAlg :
    ¬ ∃ B : Alg comm.{v} (Type v),
      Nonempty ((Alg.restrict (toComm assoc.{v}) (Type v)).obj B ≅ permFin3AssocAlg.{v}) := by
  rintro ⟨B, ⟨e⟩⟩
  let isoMon : assocAlgToMonCat.obj ((Alg.restrict (toComm assoc.{v}) (Type v)).obj B) ≅
      MonCat.of (ULift.{v} (Equiv.Perm (Fin 3))) :=
    (assocAlgToMonCat.mapIso e).trans
      (eqToIso (assocAlgToMonCat_monCatToAssocAlg_obj (MonCat.of (ULift.{v} (Equiv.Perm (Fin 3))))))
  let mulEqv := isoMon.monCatIsoToMulEquiv
  let s₁ : MonCat.of (ULift.{v} (Equiv.Perm (Fin 3))) := ULift.up (Equiv.swap (0 : Fin 3) 1)
  let s₂ : MonCat.of (ULift.{v} (Equiv.Perm (Fin 3))) := ULift.up (Equiv.swap (1 : Fin 3) 2)
  have hcommB : ∀ x y : assocAlgToMonCat.obj ((Alg.restrict (toComm assoc.{v}) (Type v)).obj B),
      x * y = y * x :=
    (commMonoidOfCommToTypeEnd B.toTypeEndHom).mul_comm
  have hm : mulEqv.symm (s₁ * s₂) = mulEqv.symm (s₂ * s₁) :=
    (mulEqv.symm.map_mul s₁ s₂).trans
      ((hcommB (mulEqv.symm s₁) (mulEqv.symm s₂)).trans (mulEqv.symm.map_mul s₂ s₁).symm)
  have hs : s₁ * s₂ = s₂ * s₁ := mulEqv.symm.injective hm
  have hdown : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 =
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := congrArg ULift.down hs
  revert hdown; decide

end CategoricalEquivalences

end Operad

end CategoryTheory
