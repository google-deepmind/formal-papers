module

public import PaperLib.CategoryTheory.Monoidal.DecoratedCospan.Pushout
public import Mathlib.CategoryTheory.Monoidal.Widesubcategory

/-!
# The Symmetric Monoidal Category of Finite-Set Cospans and its Wide Monic Subcategory

This module constructs the universe-polymorphic symmetric monoidal category
`PaperLib.FintypeCat.Cospan.{u}` of isomorphism classes of finite-set cospans `X → S ← Y` in
`FintypeCat.{u}`, proves its covariant and contravariant embeddings `PaperLib.FintypeCat.toCospan`
and `PaperLib.FintypeCat.opToCospan`, characterizes its isomorphisms as cospans with bijective
legs, equips it with the disjoint-union symmetric monoidal structure, and builds the wide
symmetric monoidal subcategory `PaperLib.FintypeCat.MonicCospan.{u}` of cospans whose input and
output legs are both injective.

## Main declarations

* `PaperLib.FintypeCat.CospanRep`, `PaperLib.FintypeCat.CospanIso`: concrete finite-set cospan
  representatives and leg-commuting apex bijections over `FintypeCat.{u}`, with identity, pushout
  composition, disjoint union, reversal, and monicity predicates.
* `PaperLib.FintypeCat.Cospan`, `PaperLib.FintypeCat.Cospan.of`,
  `PaperLib.FintypeCat.Cospan.asFintype`, `PaperLib.FintypeCat.instCategoryCospan`,
  `PaperLib.FintypeCat.Cospan.mk`, `PaperLib.FintypeCat.Cospan.lift`,
  `PaperLib.FintypeCat.Cospan.flip`: the category of isomorphism classes of finite-set cospans.
* `PaperLib.FintypeCat.toCospan`, `PaperLib.FintypeCat.opToCospan`,
  `PaperLib.FintypeCat.Cospan.isoOfEquiv`,
  `PaperLib.FintypeCat.cospan_mk_eq_toCospan_comp_opToCospan`,
  `PaperLib.FintypeCat.isIso_cospan_mk_iff`: covariant and contravariant embeddings, cospan
  factorization, and isomorphism characterization.
* `PaperLib.FintypeCat.instMonoidalCategoryStructCospan`,
  `PaperLib.FintypeCat.instMonoidalCategoryCospan`,
  `PaperLib.FintypeCat.instBraidedCategoryCospan`,
  `PaperLib.FintypeCat.instSymmetricCategoryCospan`: disjoint-union symmetric monoidal structure
  on `PaperLib.FintypeCat.Cospan.{u}`.
* `PaperLib.FintypeCat.isMonicCospan`, `PaperLib.FintypeCat.MonicCospan`: morphism property of
  monic cospans and its wide symmetric monoidal subcategory.

## References

* Benjamin Merlin Bumpus, Sophie Libkind, Jordy Lopez Garcia, Layla Sorkatti, Samuel Tenka,
  *Additive Invariants of Open Petri Nets*, arXiv:2303.01643 (2023) (source licensed under CC BY
  4.0).
-/

public section

open CategoryTheory Category Limits MonoidalCategory Opposite FintypeCat

namespace PaperLib.FintypeCat

universe u

section CospanCategory

/-! ### Part 1: Cospan representatives and apex isomorphisms -/

/-- Representative of a finite-set cospan `X → apex ← Y` in `FintypeCat.{u}`. -/
@[ext]
structure CospanRep (X Y : FintypeCat.{u}) : Type (u + 1) where
  /-- Apex finite set of the cospan. -/
  apex : FintypeCat.{u}
  /-- Left (input) leg `X ⟶ apex`. -/
  inl : X ⟶ apex
  /-- Right (output) leg `Y ⟶ apex`. -/
  inr : Y ⟶ apex

/-- Equivalence between the apexes of two cospan representatives commuting with both legs. -/
@[ext]
structure CospanIso {X Y : FintypeCat.{u}} (P Q : CospanRep X Y) : Type u where
  /-- Underlying bijection between the cospan apexes. -/
  equiv : P.apex ≃ Q.apex
  /-- Commutation with the left leg. -/
  inl_comm : ∀ x : X, equiv (P.inl x) = Q.inl x
  /-- Commutation with the right leg. -/
  inr_comm : ∀ y : Y, equiv (P.inr y) = Q.inr y

namespace CospanIso

attribute [simp, grind =] inl_comm inr_comm

/-- Identity apex isomorphism on a cospan representative. -/
def refl {X Y : FintypeCat.{u}} (P : CospanRep X Y) : CospanIso P P :=
  ⟨Equiv.refl P.apex, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Unfolding equation for `(CospanIso.refl P).equiv`. -/
@[simp, grind =]
theorem refl_equiv {X Y : FintypeCat.{u}} (P : CospanRep X Y) :
    (refl P).equiv = Equiv.refl P.apex := (rfl)

/-- Inverse of an apex isomorphism between cospan representatives. -/
def symm {X Y : FintypeCat.{u}} {P Q : CospanRep X Y} (e : CospanIso P Q) : CospanIso Q P where
  equiv := e.equiv.symm
  inl_comm x := e.equiv.symm_apply_eq.mpr (e.inl_comm x).symm
  inr_comm y := e.equiv.symm_apply_eq.mpr (e.inr_comm y).symm

/-- Unfolding equation for `(e.symm).equiv`. -/
@[simp, grind =]
theorem symm_equiv {X Y : FintypeCat.{u}} {P Q : CospanRep X Y} (e : CospanIso P Q) :
    e.symm.equiv = e.equiv.symm := (rfl)

/-- Composition of apex isomorphisms between cospan representatives. -/
def trans {X Y : FintypeCat.{u}} {P Q R : CospanRep X Y}
    (e₁ : CospanIso P Q) (e₂ : CospanIso Q R) : CospanIso P R where
  equiv := e₁.equiv.trans e₂.equiv
  inl_comm x := by simp
  inr_comm y := by simp

/-- Unfolding equation for `(e₁.trans e₂).equiv`. -/
@[simp, grind =]
theorem trans_equiv {X Y : FintypeCat.{u}} {P Q R : CospanRep X Y}
    (e₁ : CospanIso P Q) (e₂ : CospanIso Q R) :
    (e₁.trans e₂).equiv = e₁.equiv.trans e₂.equiv := (rfl)

/-- Construct a `CospanIso` from a categorical isomorphism `P.apex ≅ Q.apex` in `FintypeCat.{u}`.
-/
def ofIso {X Y : FintypeCat.{u}} {P Q : CospanRep X Y} (e : P.apex ≅ Q.apex)
    (hl : P.inl ≫ e.hom = Q.inl) (hr : P.inr ≫ e.hom = Q.inr) : CospanIso P Q where
  equiv := equivEquivIso.symm e
  inl_comm x := congr($hl x)
  inr_comm y := congr($hr y)

/-- Unfolding equation for `(CospanIso.ofIso e hl hr).equiv`. -/
@[simp, grind =]
theorem ofIso_equiv {X Y : FintypeCat.{u}} {P Q : CospanRep X Y} (e : P.apex ≅ Q.apex)
    (hl : P.inl ≫ e.hom = Q.inl) (hr : P.inr ≫ e.hom = Q.inr) :
    (ofIso e hl hr).equiv = equivEquivIso.symm e := (rfl)

end CospanIso

namespace CospanRep

/-- Equivalence relation on `CospanRep X Y` identifying cospans with isomorphic apexes over
`X` and `Y`. -/
@[expose]
def setoid (X Y : FintypeCat.{u}) : Setoid (CospanRep X Y) where
  r P Q := Nonempty (CospanIso P Q)
  iseqv := ⟨fun P ↦ ⟨CospanIso.refl P⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

@[simp, grind =]
theorem setoid_rel_iff {X Y : FintypeCat.{u}} (P Q : CospanRep X Y) :
    (setoid X Y).r P Q ↔ Nonempty (CospanIso P Q) := Iff.rfl

/-- Identity cospan representative `X → X ← X`. -/
@[expose]
def id (X : FintypeCat.{u}) : CospanRep X X := ⟨X, 𝟙 X, 𝟙 X⟩

/-- Unfolding equation for `CospanRep.id`. -/
theorem id_def (X : FintypeCat.{u}) : id X = ⟨X, 𝟙 X, 𝟙 X⟩ := rfl

@[simp, grind =] theorem id_apex (X : FintypeCat.{u}) : (id X).apex = X := rfl

@[simp, grind =] theorem id_inl (X : FintypeCat.{u}) : (id X).inl = 𝟙 X := rfl

@[simp, grind =] theorem id_inr (X : FintypeCat.{u}) : (id X).inr = 𝟙 X := rfl

/-- Pushout composition of cospan representatives `X → P.apex ← Y` and `Y → Q.apex ← Z`. -/
@[expose]
def comp {X Y Z : FintypeCat.{u}} (P : CospanRep X Y) (Q : CospanRep Y Z) : CospanRep X Z where
  apex := pushoutObj P.inr Q.inl
  inl := P.inl ≫ pushoutInl P.inr Q.inl
  inr := Q.inr ≫ pushoutInr P.inr Q.inl

/-- Unfolding equation for `CospanRep.comp`. -/
theorem comp_def {X Y Z : FintypeCat.{u}} (P : CospanRep X Y) (Q : CospanRep Y Z) :
    P.comp Q =
      ⟨pushoutObj P.inr Q.inl, P.inl ≫ pushoutInl P.inr Q.inl,
        Q.inr ≫ pushoutInr P.inr Q.inl⟩ := rfl

@[simp, grind =] theorem comp_apex {X Y Z : FintypeCat.{u}} (P : CospanRep X Y)
    (Q : CospanRep Y Z) : (P.comp Q).apex = pushoutObj P.inr Q.inl := rfl

@[simp, grind =] theorem comp_inl {X Y Z : FintypeCat.{u}} (P : CospanRep X Y)
    (Q : CospanRep Y Z) : (P.comp Q).inl = P.inl ≫ pushoutInl P.inr Q.inl := rfl

@[simp, grind =] theorem comp_inr {X Y Z : FintypeCat.{u}} (P : CospanRep X Y)
    (Q : CospanRep Y Z) : (P.comp Q).inr = Q.inr ≫ pushoutInr P.inr Q.inl := rfl

/-- Disjoint union (coproduct) of cospan representatives. -/
@[expose]
def sum {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}} (P : CospanRep X₁ Y₁) (Q : CospanRep X₂ Y₂) :
    CospanRep (FintypeCat.of (X₁ ⊕ X₂)) (FintypeCat.of (Y₁ ⊕ Y₂)) where
  apex := FintypeCat.of (P.apex ⊕ Q.apex)
  inl := homMk (Sum.map P.inl Q.inl)
  inr := homMk (Sum.map P.inr Q.inr)

/-- Unfolding equation for `CospanRep.sum`. -/
theorem sum_def {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}} (P : CospanRep X₁ Y₁) (Q : CospanRep X₂ Y₂) :
    P.sum Q =
      ⟨FintypeCat.of (P.apex ⊕ Q.apex), homMk (Sum.map P.inl Q.inl),
        homMk (Sum.map P.inr Q.inr)⟩ := rfl

@[simp, grind =] theorem sum_apex {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}} (P : CospanRep X₁ Y₁)
    (Q : CospanRep X₂ Y₂) : (P.sum Q).apex = FintypeCat.of (P.apex ⊕ Q.apex) := rfl

@[simp, grind =] theorem sum_inl {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}} (P : CospanRep X₁ Y₁)
    (Q : CospanRep X₂ Y₂) : (P.sum Q).inl = homMk (Sum.map P.inl Q.inl) := rfl

@[simp, grind =] theorem sum_inr {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}} (P : CospanRep X₁ Y₁)
    (Q : CospanRep X₂ Y₂) : (P.sum Q).inr = homMk (Sum.map P.inr Q.inr) := rfl

/-- Reversal of a cospan representative swapping its input and output legs. -/
@[expose]
def flip {X Y : FintypeCat.{u}} (P : CospanRep X Y) : CospanRep Y X := ⟨P.apex, P.inr, P.inl⟩

/-- Unfolding equation for `CospanRep.flip`. -/
theorem flip_def {X Y : FintypeCat.{u}} (P : CospanRep X Y) :
    P.flip = ⟨P.apex, P.inr, P.inl⟩ := rfl

@[simp, grind =] theorem flip_apex {X Y : FintypeCat.{u}} (P : CospanRep X Y) :
    P.flip.apex = P.apex := rfl

@[simp, grind =] theorem flip_inl {X Y : FintypeCat.{u}} (P : CospanRep X Y) :
    P.flip.inl = P.inr := rfl

@[simp, grind =] theorem flip_inr {X Y : FintypeCat.{u}} (P : CospanRep X Y) :
    P.flip.inr = P.inl := rfl

/-- Predicate on `CospanRep X Y` asserting that both legs are injective. -/
def IsMonic {X Y : FintypeCat.{u}} (P : CospanRep X Y) : Prop :=
  Function.Injective P.inl ∧ Function.Injective P.inr

/-- Equivalence characterization of `CospanRep.IsMonic`. -/
@[simp, grind =]
theorem isMonic_iff {X Y : FintypeCat.{u}} (P : CospanRep X Y) :
    P.IsMonic ↔ Function.Injective P.inl ∧ Function.Injective P.inr := Iff.rfl

end CospanRep

namespace CospanIso

/-- Pushout composition of cospan representatives respects `CospanIso`. -/
def comp {X Y Z : FintypeCat.{u}} {P₁ P₂ : CospanRep X Y} {Q₁ Q₂ : CospanRep Y Z}
    (e₁ : CospanIso P₁ P₂) (e₂ : CospanIso Q₁ Q₂) :
    CospanIso (P₁.comp Q₁) (P₂.comp Q₂) :=
  let h₁ : P₁.inr ≫ (FintypeCat.equivEquivIso e₁.equiv).hom ≫ pushoutInl P₂.inr Q₂.inl =
      Q₁.inl ≫ (FintypeCat.equivEquivIso e₂.equiv).hom ≫ pushoutInr P₂.inr Q₂.inl :=
    hom_ext _ _ fun y ↦ by
      change pushoutInl P₂.inr Q₂.inl (e₁.equiv (P₁.inr y)) =
        pushoutInr P₂.inr Q₂.inl (e₂.equiv (Q₁.inl y))
      rw [e₁.inr_comm, e₂.inl_comm]
      exact pushoutInl_apply_eq_pushoutInr_apply P₂.inr Q₂.inl y
  let h₂ : P₂.inr ≫ (FintypeCat.equivEquivIso e₁.equiv.symm).hom ≫ pushoutInl P₁.inr Q₁.inl =
      Q₂.inl ≫ (FintypeCat.equivEquivIso e₂.equiv.symm).hom ≫ pushoutInr P₁.inr Q₁.inl :=
    hom_ext _ _ fun y ↦ by
      change pushoutInl P₁.inr Q₁.inl (e₁.symm.equiv (P₂.inr y)) =
        pushoutInr P₁.inr Q₁.inl (e₂.symm.equiv (Q₂.inl y))
      rw [e₁.symm.inr_comm, e₂.symm.inl_comm]
      exact pushoutInl_apply_eq_pushoutInr_apply P₁.inr Q₁.inl y
  let fwd : pushoutObj P₁.inr Q₁.inl ⟶ pushoutObj P₂.inr Q₂.inl :=
    pushoutDesc ((FintypeCat.equivEquivIso e₁.equiv).hom ≫ pushoutInl P₂.inr Q₂.inl)
      ((FintypeCat.equivEquivIso e₂.equiv).hom ≫ pushoutInr P₂.inr Q₂.inl) h₁
  let bwd : pushoutObj P₂.inr Q₂.inl ⟶ pushoutObj P₁.inr Q₁.inl :=
    pushoutDesc ((FintypeCat.equivEquivIso e₁.equiv.symm).hom ≫ pushoutInl P₁.inr Q₁.inl)
      ((FintypeCat.equivEquivIso e₂.equiv.symm).hom ≫ pushoutInr P₁.inr Q₁.inl) h₂
  let iso : pushoutObj P₁.inr Q₁.inl ≅ pushoutObj P₂.inr Q₂.inl :=
    { hom := fwd
      inv := bwd
      hom_inv_id := pushout_hom_ext
        (by
          rw [← Category.assoc, pushoutInl_desc, Category.assoc, pushoutInl_desc,
            ← Category.assoc, Category.comp_id]
          exact hom_ext _ _ fun a ↦
            congrArg (pushoutInl P₁.inr Q₁.inl) (e₁.equiv.symm_apply_apply a))
        (by
          rw [← Category.assoc, pushoutInr_desc, Category.assoc, pushoutInr_desc,
            ← Category.assoc, Category.comp_id]
          exact hom_ext _ _ fun b ↦
            congrArg (pushoutInr P₁.inr Q₁.inl) (e₂.equiv.symm_apply_apply b))
      inv_hom_id := pushout_hom_ext
        (by
          rw [← Category.assoc, pushoutInl_desc, Category.assoc, pushoutInl_desc,
            ← Category.assoc, Category.comp_id]
          exact hom_ext _ _ fun a ↦
            congrArg (pushoutInl P₂.inr Q₂.inl) (e₁.equiv.apply_symm_apply a))
        (by
          rw [← Category.assoc, pushoutInr_desc, Category.assoc, pushoutInr_desc,
            ← Category.assoc, Category.comp_id]
          exact hom_ext _ _ fun b ↦
            congrArg (pushoutInr P₂.inr Q₂.inl) (e₂.equiv.apply_symm_apply b)) }
  ofIso iso
    (by
      change P₁.inl ≫ pushoutInl P₁.inr Q₁.inl ≫ fwd = P₂.inl ≫ pushoutInl P₂.inr Q₂.inl
      rw [pushoutInl_desc, ← Category.assoc]
      exact hom_ext _ _ fun x ↦ congrArg (pushoutInl P₂.inr Q₂.inl) (e₁.inl_comm x))
    (by
      change Q₁.inr ≫ pushoutInr P₁.inr Q₁.inl ≫ fwd = Q₂.inr ≫ pushoutInr P₂.inr Q₂.inl
      rw [pushoutInr_desc, ← Category.assoc]
      exact hom_ext _ _ fun z ↦ congrArg (pushoutInr P₂.inr Q₂.inl) (e₂.inr_comm z))

/-- Left identity law `(CospanRep.id X).comp P ≃ P` via `pushoutLeftIdEquiv`. -/
def idComp {X Y : FintypeCat.{u}} (P : CospanRep X Y) :
    CospanIso ((CospanRep.id X).comp P) P where
  equiv := pushoutLeftIdEquiv P.inl
  inl_comm x := by
    change pushoutLeftIdEquiv P.inl (pushoutInl (𝟙 X) P.inl x) = P.inl x
    rw [pushoutInl_apply]
    exact pushoutLeftIdEquiv_mk_inl P.inl x
  inr_comm y := by
    change pushoutLeftIdEquiv P.inl (pushoutInr (𝟙 X) P.inl (P.inr y)) = P.inr y
    rw [pushoutInr_apply]
    exact pushoutLeftIdEquiv_mk_inr P.inl (P.inr y)

/-- Unfolding equation for `(CospanIso.idComp P).equiv`. -/
@[simp, grind =]
theorem idComp_equiv {X Y : FintypeCat.{u}} (P : CospanRep X Y) :
    (idComp P).equiv = pushoutLeftIdEquiv P.inl := (rfl)

/-- Right identity law `P.comp (CospanRep.id Y) ≃ P` via `pushoutRightIdEquiv`. -/
def compId {X Y : FintypeCat.{u}} (P : CospanRep X Y) :
    CospanIso (P.comp (CospanRep.id Y)) P where
  equiv := pushoutRightIdEquiv P.inr
  inl_comm x := by
    change pushoutRightIdEquiv P.inr (pushoutInl P.inr (𝟙 Y) (P.inl x)) = P.inl x
    rw [pushoutInl_apply]
    exact pushoutRightIdEquiv_mk_inl P.inr (P.inl x)
  inr_comm y := by
    change pushoutRightIdEquiv P.inr (pushoutInr P.inr (𝟙 Y) y) = P.inr y
    rw [pushoutInr_apply]
    exact pushoutRightIdEquiv_mk_inr P.inr y

/-- Unfolding equation for `(CospanIso.compId P).equiv`. -/
@[simp, grind =]
theorem compId_equiv {X Y : FintypeCat.{u}} (P : CospanRep X Y) :
    (compId P).equiv = pushoutRightIdEquiv P.inr := (rfl)

/-- Associativity isomorphism `((P.comp Q).comp R) ≃ (P.comp (Q.comp R))` for pushout composition
of cospan representatives. -/
def assoc {W X Y Z : FintypeCat.{u}} (P : CospanRep W X) (Q : CospanRep X Y)
    (R : CospanRep Y Z) :
    CospanIso ((P.comp Q).comp R) (P.comp (Q.comp R)) :=
  let pq := pushoutObj P.inr Q.inl
  let qr := pushoutObj Q.inr R.inl
  let l : P.apex ⟶ pushoutObj P.inr (Q.comp R).inl := pushoutInl P.inr (Q.comp R).inl
  let r : qr ⟶ pushoutObj P.inr (Q.comp R).inl := pushoutInr P.inr (Q.comp R).inl
  let l' : pq ⟶ pushoutObj (P.comp Q).inr R.inl := pushoutInl (P.comp Q).inr R.inl
  let r' : R.apex ⟶ pushoutObj (P.comp Q).inr R.inl := pushoutInr (P.comp Q).inr R.inl
  let fwd₁ : pq ⟶ pushoutObj P.inr (Q.comp R).inl :=
    pushoutDesc l (pushoutInl Q.inr R.inl ≫ r) (pushout_condition P.inr (Q.comp R).inl)
  let hfwd₁L : ∀ p : P.apex, fwd₁ (pushoutInl P.inr Q.inl p) = l p := fun p ↦
    congr($(pushoutInl_desc l (pushoutInl Q.inr R.inl ≫ r)
      (pushout_condition P.inr (Q.comp R).inl)) p)
  let hfwd₁R : ∀ q : Q.apex, fwd₁ (pushoutInr P.inr Q.inl q) = r (pushoutInl Q.inr R.inl q) :=
    fun q ↦ congr($(pushoutInr_desc l (pushoutInl Q.inr R.inl ≫ r)
      (pushout_condition P.inr (Q.comp R).inl)) q)
  let fwd : pushoutObj (P.comp Q).inr R.inl ⟶ pushoutObj P.inr (Q.comp R).inl :=
    pushoutDesc fwd₁ (pushoutInr Q.inr R.inl ≫ r) (hom_ext _ _ fun y ↦ by
      change fwd₁ (pushoutInr P.inr Q.inl (Q.inr y)) = r (pushoutInr Q.inr R.inl (R.inl y))
      rw [hfwd₁R, pushoutInl_apply_eq_pushoutInr_apply])
  let bwd₁ : qr ⟶ pushoutObj (P.comp Q).inr R.inl :=
    pushoutDesc (pushoutInr P.inr Q.inl ≫ l') r' (pushout_condition (P.comp Q).inr R.inl)
  let hbwd₁L : ∀ q : Q.apex, bwd₁ (pushoutInl Q.inr R.inl q) = l' (pushoutInr P.inr Q.inl q) :=
    fun q ↦ congr($(pushoutInl_desc (pushoutInr P.inr Q.inl ≫ l') r'
      (pushout_condition (P.comp Q).inr R.inl)) q)
  let hbwd₁R : ∀ r₀ : R.apex, bwd₁ (pushoutInr Q.inr R.inl r₀) = r' r₀ := fun r₀ ↦
    congr($(pushoutInr_desc (pushoutInr P.inr Q.inl ≫ l') r'
      (pushout_condition (P.comp Q).inr R.inl)) r₀)
  let bwd : pushoutObj P.inr (Q.comp R).inl ⟶ pushoutObj (P.comp Q).inr R.inl :=
    pushoutDesc (pushoutInl P.inr Q.inl ≫ l') bwd₁ (hom_ext _ _ fun x ↦ by
      change l' (pushoutInl P.inr Q.inl (P.inr x)) = bwd₁ (pushoutInl Q.inr R.inl (Q.inl x))
      rw [hbwd₁L, pushoutInl_apply_eq_pushoutInr_apply])
  let hfwdL : ∀ s : pq, fwd (l' s) = fwd₁ s := fun s ↦
    congr($(pushoutInl_desc fwd₁ (pushoutInr Q.inr R.inl ≫ r) _) s)
  let hfwdR : ∀ z : R.apex, fwd (r' z) = r (pushoutInr Q.inr R.inl z) := fun z ↦
    congr($(pushoutInr_desc fwd₁ (pushoutInr Q.inr R.inl ≫ r) _) z)
  let hbwdL : ∀ p : P.apex, bwd (l p) = l' (pushoutInl P.inr Q.inl p) := fun p ↦
    congr($(pushoutInl_desc (pushoutInl P.inr Q.inl ≫ l') bwd₁ _) p)
  let hbwdR : ∀ t : qr, bwd (r t) = bwd₁ t := fun t ↦
    congr($(pushoutInr_desc (pushoutInl P.inr Q.inl ≫ l') bwd₁ _) t)
  let iso : pushoutObj (P.comp Q).inr R.inl ≅ pushoutObj P.inr (Q.comp R).inl :=
    { hom := fwd
      inv := bwd
      hom_inv_id := pushout_hom_ext
        (hom_ext _ _ fun (s : pq) ↦ by
          change bwd (fwd (l' s)) = l' s
          rw [hfwdL]
          induction s using Quot.ind with
          | _ s =>
            rcases s with p | q
            · rw [← pushoutInl_apply, hfwd₁L, hbwdL]
            · rw [← pushoutInr_apply, hfwd₁R, hbwdR, hbwd₁L])
        (hom_ext _ _ fun z ↦ by
          change bwd (fwd (r' z)) = r' z
          rw [hfwdR, hbwdR, hbwd₁R])
      inv_hom_id := pushout_hom_ext
        (hom_ext _ _ fun p ↦ by
          change fwd (bwd (l p)) = l p
          rw [hbwdL, hfwdL, hfwd₁L])
        (hom_ext _ _ fun (t : qr) ↦ by
          change fwd (bwd (r t)) = r t
          rw [hbwdR]
          induction t using Quot.ind with
          | _ t =>
            rcases t with q | r₀
            · rw [← pushoutInl_apply, hbwd₁L, hfwdL, hfwd₁R]
            · rw [← pushoutInr_apply, hbwd₁R, hfwdR]) }
  ofIso iso
    (hom_ext _ _ fun w ↦ by
      change fwd (l' (pushoutInl P.inr Q.inl (P.inl w))) = l (P.inl w)
      rw [hfwdL, hfwd₁L])
    (hom_ext _ _ fun z ↦ by
      change fwd (r' (R.inr z)) = r (pushoutInr Q.inr R.inl (R.inr z))
      rw [hfwdR])

/-- Disjoint union of cospan representatives respects `CospanIso`. -/
def sum {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}} {P₁ P₂ : CospanRep X₁ Y₁} {Q₁ Q₂ : CospanRep X₂ Y₂}
    (e₁ : CospanIso P₁ P₂) (e₂ : CospanIso Q₁ Q₂) :
    CospanIso (P₁.sum Q₁) (P₂.sum Q₂) where
  equiv := Equiv.sumCongr e₁.equiv e₂.equiv
  inl_comm x := by
    rcases x with x₁ | x₂
    · exact congrArg Sum.inl (e₁.inl_comm x₁)
    · exact congrArg Sum.inr (e₂.inl_comm x₂)
  inr_comm y := by
    rcases y with y₁ | y₂
    · exact congrArg Sum.inl (e₁.inr_comm y₁)
    · exact congrArg Sum.inr (e₂.inr_comm y₂)

/-- Unfolding equation for `(CospanIso.sum e₁ e₂).equiv`. -/
@[simp, grind =]
theorem sum_equiv {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}} {P₁ P₂ : CospanRep X₁ Y₁}
    {Q₁ Q₂ : CospanRep X₂ Y₂} (e₁ : CospanIso P₁ P₂) (e₂ : CospanIso Q₁ Q₂) :
    (sum e₁ e₂).equiv = Equiv.sumCongr e₁.equiv e₂.equiv := (rfl)

/-- Interchange isomorphism `((P₁.sum P₂).comp (Q₁.sum Q₂)) ≃ ((P₁.comp Q₁).sum (P₂.comp Q₂))`
between disjoint union and pushout composition. -/
def sumComp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : FintypeCat.{u}}
    (P₁ : CospanRep X₁ Y₁) (P₂ : CospanRep X₂ Y₂)
    (Q₁ : CospanRep Y₁ Z₁) (Q₂ : CospanRep Y₂ Z₂) :
    CospanIso ((P₁.sum P₂).comp (Q₁.sum Q₂)) ((P₁.comp Q₁).sum (P₂.comp Q₂)) :=
  let sumInl : FintypeCat.of (P₁.apex ⊕ P₂.apex) ⟶
      FintypeCat.of (pushoutObj P₁.inr Q₁.inl ⊕ pushoutObj P₂.inr Q₂.inl) :=
    homMk (Sum.map (pushoutInl P₁.inr Q₁.inl) (pushoutInl P₂.inr Q₂.inl))
  let sumInr : FintypeCat.of (Q₁.apex ⊕ Q₂.apex) ⟶
      FintypeCat.of (pushoutObj P₁.inr Q₁.inl ⊕ pushoutObj P₂.inr Q₂.inl) :=
    homMk (Sum.map (pushoutInr P₁.inr Q₁.inl) (pushoutInr P₂.inr Q₂.inl))
  let hComm : (P₁.sum P₂).inr ≫ sumInl = (Q₁.sum Q₂).inl ≫ sumInr := hom_ext _ _ fun y ↦ by
    rcases y with y₁ | y₂
    · exact congrArg Sum.inl (pushoutInl_apply_eq_pushoutInr_apply P₁.inr Q₁.inl y₁)
    · exact congrArg Sum.inr (pushoutInl_apply_eq_pushoutInr_apply P₂.inr Q₂.inl y₂)
  let fwd : pushoutObj (P₁.sum P₂).inr (Q₁.sum Q₂).inl ⟶
      FintypeCat.of (pushoutObj P₁.inr Q₁.inl ⊕ pushoutObj P₂.inr Q₂.inl) :=
    pushoutDesc sumInl sumInr hComm
  let inl₁ : P₁.apex ⟶ (P₁.sum P₂).apex := homMk Sum.inl
  let inr₁ : Q₁.apex ⟶ (Q₁.sum Q₂).apex := homMk Sum.inl
  let inl₂ : P₂.apex ⟶ (P₁.sum P₂).apex := homMk Sum.inr
  let inr₂ : Q₂.apex ⟶ (Q₁.sum Q₂).apex := homMk Sum.inr
  let bwd₁ : pushoutObj P₁.inr Q₁.inl ⟶ pushoutObj (P₁.sum P₂).inr (Q₁.sum Q₂).inl :=
    pushoutDesc
      (inl₁ ≫ pushoutInl (P₁.sum P₂).inr (Q₁.sum Q₂).inl)
      (inr₁ ≫ pushoutInr (P₁.sum P₂).inr (Q₁.sum Q₂).inl)
      (hom_ext _ _ fun y₁ ↦
        pushoutInl_apply_eq_pushoutInr_apply (P₁.sum P₂).inr (Q₁.sum Q₂).inl (Sum.inl y₁))
  let bwd₂ : pushoutObj P₂.inr Q₂.inl ⟶ pushoutObj (P₁.sum P₂).inr (Q₁.sum Q₂).inl :=
    pushoutDesc
      (inl₂ ≫ pushoutInl (P₁.sum P₂).inr (Q₁.sum Q₂).inl)
      (inr₂ ≫ pushoutInr (P₁.sum P₂).inr (Q₁.sum Q₂).inl)
      (hom_ext _ _ fun y₂ ↦
        pushoutInl_apply_eq_pushoutInr_apply (P₁.sum P₂).inr (Q₁.sum Q₂).inl (Sum.inr y₂))
  let bwd : FintypeCat.of (pushoutObj P₁.inr Q₁.inl ⊕ pushoutObj P₂.inr Q₂.inl) ⟶
      pushoutObj (P₁.sum P₂).inr (Q₁.sum Q₂).inl :=
    homMk (Sum.elim (fun q₁ ↦ bwd₁ q₁) (fun q₂ ↦ bwd₂ q₂))
  let hfInl : ∀ a, fwd (pushoutInl (P₁.sum P₂).inr (Q₁.sum Q₂).inl a) = sumInl a := fun a ↦
    congr($(pushoutInl_desc sumInl sumInr hComm) a)
  let hfInr : ∀ b, fwd (pushoutInr (P₁.sum P₂).inr (Q₁.sum Q₂).inl b) = sumInr b := fun b ↦
    congr($(pushoutInr_desc sumInl sumInr hComm) b)
  let hb₁L : ∀ a₁, bwd₁ (pushoutInl P₁.inr Q₁.inl a₁) =
      pushoutInl (P₁.sum P₂).inr (Q₁.sum Q₂).inl (Sum.inl a₁) := fun a₁ ↦
    congr($(pushoutInl_desc (inl₁ ≫ pushoutInl (P₁.sum P₂).inr (Q₁.sum Q₂).inl)
      (inr₁ ≫ pushoutInr (P₁.sum P₂).inr (Q₁.sum Q₂).inl) _) a₁)
  let hb₁R : ∀ b₁, bwd₁ (pushoutInr P₁.inr Q₁.inl b₁) =
      pushoutInr (P₁.sum P₂).inr (Q₁.sum Q₂).inl (Sum.inl b₁) := fun b₁ ↦
    congr($(pushoutInr_desc (inl₁ ≫ pushoutInl (P₁.sum P₂).inr (Q₁.sum Q₂).inl)
      (inr₁ ≫ pushoutInr (P₁.sum P₂).inr (Q₁.sum Q₂).inl) _) b₁)
  let hb₂L : ∀ a₂, bwd₂ (pushoutInl P₂.inr Q₂.inl a₂) =
      pushoutInl (P₁.sum P₂).inr (Q₁.sum Q₂).inl (Sum.inr a₂) := fun a₂ ↦
    congr($(pushoutInl_desc (inl₂ ≫ pushoutInl (P₁.sum P₂).inr (Q₁.sum Q₂).inl)
      (inr₂ ≫ pushoutInr (P₁.sum P₂).inr (Q₁.sum Q₂).inl) _) a₂)
  let hb₂R : ∀ b₂, bwd₂ (pushoutInr P₂.inr Q₂.inl b₂) =
      pushoutInr (P₁.sum P₂).inr (Q₁.sum Q₂).inl (Sum.inr b₂) := fun b₂ ↦
    congr($(pushoutInr_desc (inl₂ ≫ pushoutInl (P₁.sum P₂).inr (Q₁.sum Q₂).inl)
      (inr₂ ≫ pushoutInr (P₁.sum P₂).inr (Q₁.sum Q₂).inl) _) b₂)
  let iso : pushoutObj (P₁.sum P₂).inr (Q₁.sum Q₂).inl ≅
      FintypeCat.of (pushoutObj P₁.inr Q₁.inl ⊕ pushoutObj P₂.inr Q₂.inl) :=
    { hom := fwd
      inv := bwd
      hom_inv_id := pushout_hom_ext
        (hom_ext _ _ fun a ↦ by
          change bwd (fwd (pushoutInl (P₁.sum P₂).inr (Q₁.sum Q₂).inl a)) =
            pushoutInl (P₁.sum P₂).inr (Q₁.sum Q₂).inl a
          rw [hfInl]
          rcases a with a₁ | a₂
          · change bwd₁ (pushoutInl P₁.inr Q₁.inl a₁) = _
            exact hb₁L a₁
          · change bwd₂ (pushoutInl P₂.inr Q₂.inl a₂) = _
            exact hb₂L a₂)
        (hom_ext _ _ fun b ↦ by
          change bwd (fwd (pushoutInr (P₁.sum P₂).inr (Q₁.sum Q₂).inl b)) =
            pushoutInr (P₁.sum P₂).inr (Q₁.sum Q₂).inl b
          rw [hfInr]
          rcases b with b₁ | b₂
          · change bwd₁ (pushoutInr P₁.inr Q₁.inl b₁) = _
            exact hb₁R b₁
          · change bwd₂ (pushoutInr P₂.inr Q₂.inl b₂) = _
            exact hb₂R b₂)
      inv_hom_id := hom_ext _ _ fun q ↦ by
        rcases q with q₁ | q₂
        · change fwd (bwd₁ q₁) = Sum.inl q₁
          induction q₁ using Quot.ind with
          | _ s =>
            rcases s with a₁ | b₁
            · rw [← pushoutInl_apply, hb₁L]
              exact hfInl (Sum.inl a₁)
            · rw [← pushoutInr_apply, hb₁R]
              exact hfInr (Sum.inl b₁)
        · change fwd (bwd₂ q₂) = Sum.inr q₂
          induction q₂ using Quot.ind with
          | _ s =>
            rcases s with a₂ | b₂
            · rw [← pushoutInl_apply, hb₂L]
              exact hfInl (Sum.inr a₂)
            · rw [← pushoutInr_apply, hb₂R]
              exact hfInr (Sum.inr b₂) }
  ofIso iso
    (hom_ext _ _ fun x ↦ by
      change fwd (pushoutInl (P₁.sum P₂).inr (Q₁.sum Q₂).inl ((P₁.sum P₂).inl x)) = _
      rw [hfInl]
      rcases x with x₁ | x₂ <;> rfl)
    (hom_ext _ _ fun z ↦ by
      change fwd (pushoutInr (P₁.sum P₂).inr (Q₁.sum Q₂).inl ((Q₁.sum Q₂).inr z)) = _
      rw [hfInr]
      rcases z with z₁ | z₂ <;> rfl)

/-- Reversal of cospan representatives respects `CospanIso`. -/
def flip {X Y : FintypeCat.{u}} {P Q : CospanRep X Y} (e : CospanIso P Q) :
    CospanIso P.flip Q.flip := ⟨e.equiv, e.inr_comm, e.inl_comm⟩

/-- Unfolding equation for `(CospanIso.flip e).equiv`. -/
@[simp, grind =]
theorem flip_equiv {X Y : FintypeCat.{u}} {P Q : CospanRep X Y} (e : CospanIso P Q) :
    (flip e).equiv = e.equiv := (rfl)

/-- Reversal of a pushout composite reverses the order of composition via `pushoutSymmEquiv`. -/
def flipComp {X Y Z : FintypeCat.{u}} (P : CospanRep X Y) (Q : CospanRep Y Z) :
    CospanIso (P.comp Q).flip (Q.flip.comp P.flip) where
  equiv := pushoutSymmEquiv P.inr Q.inl
  inl_comm z := by
    change pushoutSymmEquiv P.inr Q.inl (pushoutInr P.inr Q.inl (Q.inr z)) =
      pushoutInl Q.inl P.inr (Q.inr z)
    rw [pushoutInr_apply, pushoutInl_apply]
    exact pushoutSymmEquiv_mk_inr P.inr Q.inl (Q.inr z)
  inr_comm x := by
    change pushoutSymmEquiv P.inr Q.inl (pushoutInl P.inr Q.inl (P.inl x)) =
      pushoutInr Q.inl P.inr (P.inl x)
    rw [pushoutInl_apply, pushoutInr_apply]
    exact pushoutSymmEquiv_mk_inl P.inr Q.inl (P.inl x)

/-- Unfolding equation for `(CospanIso.flipComp P Q).equiv`. -/
@[simp, grind =]
theorem flipComp_equiv {X Y Z : FintypeCat.{u}} (P : CospanRep X Y) (Q : CospanRep Y Z) :
    (flipComp P Q).equiv = pushoutSymmEquiv P.inr Q.inl := (rfl)

/-- `CospanIso` preserves and reflects leg injectivity of cospan representatives. -/
theorem isMonic_iff {X Y : FintypeCat.{u}} {P Q : CospanRep X Y} (e : CospanIso P Q) :
    P.IsMonic ↔ Q.IsMonic :=
  ⟨fun ⟨hl, hr⟩ ↦
    ⟨fun _ _ h ↦ hl (e.equiv.injective (by rw [e.inl_comm, e.inl_comm, h])),
     fun _ _ h ↦ hr (e.equiv.injective (by rw [e.inr_comm, e.inr_comm, h]))⟩,
   fun ⟨hl, hr⟩ ↦
    ⟨fun _ _ h ↦ hl (by rw [← e.inl_comm, ← e.inl_comm, h]),
     fun _ _ h ↦ hr (by rw [← e.inr_comm, ← e.inr_comm, h])⟩⟩

end CospanIso

/-! ### Part 2: Category `PaperLib.FintypeCat.Cospan.{u}` and functorial embeddings -/

/-- The category of finite sets in `FintypeCat.{u}` and isomorphism classes of cospans between
them. -/
@[expose]
def Cospan : Type (u + 1) := FintypeCat.{u}

/-- Unfolding equation for `PaperLib.FintypeCat.Cospan`. -/
theorem cospan_def : Cospan.{u} = FintypeCat.{u} := rfl

/-- Reducible view of an object of `FintypeCat.{u}` in `PaperLib.FintypeCat.Cospan.{u}`. -/
abbrev Cospan.of (X : FintypeCat.{u}) : Cospan.{u} := X

/-- Reducible underlying `FintypeCat.{u}` object of `X : PaperLib.FintypeCat.Cospan.{u}`. -/
abbrev Cospan.asFintype (X : Cospan.{u}) : FintypeCat.{u} := X

/-- Coercion of an object of `PaperLib.FintypeCat.Cospan.{u}` to its underlying carrier type. -/
instance Cospan.instCoeSort : CoeSort Cospan.{u} (Type u) := ⟨fun X ↦ X.asFintype.obj⟩

/-- Finiteness of the underlying carrier type of `X : PaperLib.FintypeCat.Cospan.{u}`. -/
instance Cospan.instFinite (X : Cospan.{u}) : Finite X := X.asFintype.property

/-- Category structure on `PaperLib.FintypeCat.Cospan.{u}` with isomorphism classes of cospans as
morphisms and concrete pushout composition. -/
@[instance_reducible]
instance instCategoryCospan : Category.{u + 1} Cospan.{u} where
  Hom X Y := _root_.Quotient (CospanRep.setoid X.asFintype Y.asFintype)
  id X := _root_.Quotient.mk (CospanRep.setoid X.asFintype X.asFintype) (CospanRep.id X.asFintype)
  comp {X Y Z} f g :=
    _root_.Quotient.lift₂ (s₁ := CospanRep.setoid X.asFintype Y.asFintype)
      (s₂ := CospanRep.setoid Y.asFintype Z.asFintype)
      (fun P Q ↦ _root_.Quotient.mk (CospanRep.setoid X.asFintype Z.asFintype) (P.comp Q))
      (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦
        _root_.Quotient.sound (s := CospanRep.setoid X.asFintype Z.asFintype)
          ⟨CospanIso.comp e₁ e₂⟩) f g
  id_comp {X Y} :=
    _root_.Quotient.ind (s := CospanRep.setoid X.asFintype Y.asFintype) fun P ↦
      _root_.Quotient.sound (s := CospanRep.setoid X.asFintype Y.asFintype) ⟨CospanIso.idComp P⟩
  comp_id {X Y} :=
    _root_.Quotient.ind (s := CospanRep.setoid X.asFintype Y.asFintype) fun P ↦
      _root_.Quotient.sound (s := CospanRep.setoid X.asFintype Y.asFintype) ⟨CospanIso.compId P⟩
  assoc {W X Y Z} f g h :=
    _root_.Quotient.inductionOn₃ (s₁ := CospanRep.setoid W.asFintype X.asFintype)
      (s₂ := CospanRep.setoid X.asFintype Y.asFintype)
      (s₃ := CospanRep.setoid Y.asFintype Z.asFintype) f g h fun P Q R ↦
      _root_.Quotient.sound (s := CospanRep.setoid W.asFintype Z.asFintype)
        ⟨CospanIso.assoc P Q R⟩

namespace Cospan

/-- Quotient constructor sending a cospan representative `P : CospanRep X Y` to its morphism in
`PaperLib.FintypeCat.Cospan.{u}`. -/
@[expose]
def mk {X Y : Cospan.{u}} (P : CospanRep X.asFintype Y.asFintype) : X ⟶ Y :=
  _root_.Quotient.mk (CospanRep.setoid X.asFintype Y.asFintype) P

/-- Unfolding equation for `PaperLib.FintypeCat.Cospan.mk`. -/
theorem mk_def {X Y : Cospan.{u}} (P : CospanRep X.asFintype Y.asFintype) :
    mk P = _root_.Quotient.mk (CospanRep.setoid X.asFintype Y.asFintype) P := rfl

/-- Every morphism in `PaperLib.FintypeCat.Cospan.{u}` is represented by some
`P : CospanRep X Y`. -/
theorem exists_mk {X Y : Cospan.{u}} (f : X ⟶ Y) :
    ∃ P : CospanRep X.asFintype Y.asFintype, f = mk P :=
  _root_.Quotient.inductionOn (s := CospanRep.setoid X.asFintype Y.asFintype) f fun P ↦ ⟨P, rfl⟩

/-- Lift an invariant operation from `CospanRep` to morphisms in
`PaperLib.FintypeCat.Cospan.{u}`. -/
@[expose]
def lift {X Y : Cospan.{u}} {α : Sort*} (F : CospanRep X.asFintype Y.asFintype → α)
    (hF : ∀ P Q, Nonempty (CospanIso P Q) → F P = F Q) (f : X ⟶ Y) : α :=
  _root_.Quotient.lift (s := CospanRep.setoid X.asFintype Y.asFintype) F hF f

/-- Unfolding equation for `PaperLib.FintypeCat.Cospan.lift`. -/
theorem lift_def {X Y : Cospan.{u}} {α : Sort*} (F : CospanRep X.asFintype Y.asFintype → α)
    (hF : ∀ P Q, Nonempty (CospanIso P Q) → F P = F Q) (f : X ⟶ Y) :
    lift F hF f = _root_.Quotient.lift (s := CospanRep.setoid X.asFintype Y.asFintype) F hF f :=
  rfl

@[simp, grind =]
theorem lift_mk {X Y : Cospan.{u}} {α : Sort*} (F : CospanRep X.asFintype Y.asFintype → α)
    (hF : ∀ P Q, Nonempty (CospanIso P Q) → F P = F Q)
    (P : CospanRep X.asFintype Y.asFintype) : lift F hF (mk P) = F P := rfl

/-- Identity morphism in `PaperLib.FintypeCat.Cospan.{u}` as `Cospan.mk ⟨X, 𝟙 X, 𝟙 X⟩`. -/
theorem id_eq_mk (X : Cospan.{u}) :
    (𝟙 X : X ⟶ X) = mk ⟨X.asFintype, 𝟙 X.asFintype, 𝟙 X.asFintype⟩ := rfl

/-- Composition of cospan classes is given by `CospanRep.comp`. -/
@[simp, grind =]
theorem mk_comp_mk {X Y Z : Cospan.{u}} (P : CospanRep X.asFintype Y.asFintype)
    (Q : CospanRep Y.asFintype Z.asFintype) : mk P ≫ mk Q = mk (P.comp Q) := rfl

/-- Equality of morphisms `mk P = mk Q` in `PaperLib.FintypeCat.Cospan.{u}` holds if and only
if `P` and `Q` are connected by a `CospanIso`. -/
theorem mk_eq_mk_iff {X Y : Cospan.{u}} (P Q : CospanRep X.asFintype Y.asFintype) :
    mk P = mk Q ↔ Nonempty (CospanIso P Q) :=
  _root_.Quotient.eq (r := CospanRep.setoid X.asFintype Y.asFintype)

/-- Reversal involution on morphisms in `PaperLib.FintypeCat.Cospan.{u}` swapping input and
output legs. -/
def flip {X Y : Cospan.{u}} (f : X ⟶ Y) : Y ⟶ X :=
  lift (fun P ↦ mk P.flip) (fun _ _ ⟨e⟩ ↦ (mk_eq_mk_iff _ _).mpr ⟨CospanIso.flip e⟩) f

/-- Unfolding equation for `PaperLib.FintypeCat.Cospan.flip`. -/
theorem flip_def {X Y : Cospan.{u}} (f : X ⟶ Y) :
    flip f =
      lift (fun P ↦ mk P.flip) (fun _ _ ⟨e⟩ ↦ (mk_eq_mk_iff _ _).mpr ⟨CospanIso.flip e⟩) f :=
  (rfl)

@[simp, grind =]
theorem flip_mk {X Y : Cospan.{u}} (P : CospanRep X.asFintype Y.asFintype) :
    flip (mk P) = mk P.flip := (rfl)

@[simp, grind =]
theorem flip_id (X : Cospan.{u}) : flip (𝟙 X) = 𝟙 X := by
  rw [id_eq_mk, flip_mk, CospanRep.flip_def]

@[simp, grind =]
theorem flip_comp {X Y Z : Cospan.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    flip (f ≫ g) = flip g ≫ flip f := by
  obtain ⟨P, rfl⟩ := exists_mk f
  obtain ⟨Q, rfl⟩ := exists_mk g
  exact (mk_eq_mk_iff _ _).mpr ⟨CospanIso.flipComp P Q⟩

end Cospan

/-- Covariant embedding `FintypeCat.{u} ⥤ PaperLib.FintypeCat.Cospan.{u}` sending `f : X ⟶ Y` to
`X → Y ← Y`. -/
@[expose]
def toCospan : FintypeCat.{u} ⥤ Cospan.{u} where
  obj X := Cospan.of X
  map {_ Y} f := Cospan.mk (X := Cospan.of _) (Y := Cospan.of Y) ⟨Y, f, 𝟙 Y⟩
  map_id _ := rfl
  map_comp {_ Y Z} f g := by
    change Cospan.mk (X := Cospan.of _) (Y := Cospan.of Z) ⟨Z, f ≫ g, 𝟙 Z⟩ =
      Cospan.mk (X := Cospan.of _) (Y := Cospan.of Y) ⟨Y, f, 𝟙 Y⟩ ≫
        Cospan.mk (X := Cospan.of Y) (Y := Cospan.of Z) ⟨Z, g, 𝟙 Z⟩
    rw [Cospan.mk_comp_mk]
    refine (Cospan.mk_eq_mk_iff _ _).mpr
      ⟨⟨(pushoutLeftIdEquiv g).symm, fun x ↦ ?_, fun y ↦ ?_⟩⟩
    · change (pushoutLeftIdEquiv g).symm (g (f x)) = pushoutInl (𝟙 Y) g (f x)
      rw [pushoutLeftIdEquiv_symm_apply, ← pushoutInr_apply]
      exact (pushoutInl_apply_eq_pushoutInr_apply (𝟙 Y) g (f x)).symm
    · change (pushoutLeftIdEquiv g).symm y = pushoutInr (𝟙 Y) g y
      rw [pushoutLeftIdEquiv_symm_apply, pushoutInr_apply]

/-- Action of `toCospan` on objects. -/
@[simp, grind =]
theorem toCospan_obj (X : FintypeCat.{u}) : toCospan.obj X = Cospan.of X := rfl

/-- Action of `toCospan` on morphisms. -/
@[simp, grind =]
theorem toCospan_map {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    toCospan.map f = Cospan.mk (X := Cospan.of X) (Y := Cospan.of Y) ⟨Y, f, 𝟙 Y⟩ := (rfl)

/-- Contravariant embedding `(FintypeCat.{u})ᵒᵖ ⥤ PaperLib.FintypeCat.Cospan.{u}` sending `f.op`
(`f : Y ⟶ X`) to `X → X ← Y`. -/
@[expose]
def opToCospan : (FintypeCat.{u})ᵒᵖ ⥤ Cospan.{u} where
  obj X := Cospan.of X.unop
  map {X Y} f :=
    Cospan.mk (X := Cospan.of X.unop) (Y := Cospan.of Y.unop) ⟨X.unop, 𝟙 X.unop, f.unop⟩
  map_id _ := rfl
  map_comp {X Y _} f g := by
    change Cospan.mk (X := Cospan.of X.unop) (Y := Cospan.of _) ⟨X.unop, 𝟙 X.unop, (f ≫ g).unop⟩ =
      Cospan.mk (X := Cospan.of X.unop) (Y := Cospan.of Y.unop) ⟨X.unop, 𝟙 X.unop, f.unop⟩ ≫
        Cospan.mk (X := Cospan.of Y.unop) (Y := Cospan.of _) ⟨Y.unop, 𝟙 Y.unop, g.unop⟩
    rw [Cospan.mk_comp_mk]
    refine (Cospan.mk_eq_mk_iff _ _).mpr
      ⟨⟨(pushoutRightIdEquiv f.unop).symm, fun x ↦ ?_, fun z ↦ ?_⟩⟩
    · change (pushoutRightIdEquiv f.unop).symm x = pushoutInl f.unop (𝟙 Y.unop) x
      rw [pushoutRightIdEquiv_symm_apply, pushoutInl_apply]
    · change (pushoutRightIdEquiv f.unop).symm (f.unop (g.unop z)) =
        pushoutInr f.unop (𝟙 Y.unop) (g.unop z)
      rw [pushoutRightIdEquiv_symm_apply, ← pushoutInl_apply]
      exact pushoutInl_apply_eq_pushoutInr_apply f.unop (𝟙 Y.unop) (g.unop z)

/-- Action of `opToCospan` on objects. -/
@[simp, grind =]
theorem opToCospan_obj (X : (FintypeCat.{u})ᵒᵖ) : opToCospan.obj X = Cospan.of X.unop := rfl

/-- Action of `opToCospan` on morphisms. -/
@[simp, grind =]
theorem opToCospan_map {X Y : (FintypeCat.{u})ᵒᵖ} (f : X ⟶ Y) :
    opToCospan.map f =
      Cospan.mk (X := Cospan.of X.unop) (Y := Cospan.of Y.unop) ⟨X.unop, 𝟙 X.unop, f.unop⟩ :=
  (rfl)

@[grind =]
theorem flip_toCospan_map {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    Cospan.flip (toCospan.map f) = opToCospan.map (op f) := by
  change Cospan.flip (Cospan.mk (X := Cospan.of X) (Y := Cospan.of Y) ⟨Y, f, 𝟙 Y⟩) =
    Cospan.mk (X := Cospan.of Y) (Y := Cospan.of X) ⟨Y, 𝟙 Y, f⟩
  rfl

/-- Lift an equivalence `e : X ≃ Y` directly to an isomorphism `X ≅ Y` in
`PaperLib.FintypeCat.Cospan.{u}`. -/
def Cospan.isoOfEquiv {X Y : Cospan.{u}} (e : X ≃ Y) : X ≅ Y :=
  toCospan.mapIso (@equivEquivIso X.asFintype Y.asFintype e)

/-- Unfolding equation for `PaperLib.FintypeCat.Cospan.isoOfEquiv`. -/
theorem Cospan.isoOfEquiv_def {X Y : Cospan.{u}} (e : X ≃ Y) :
    Cospan.isoOfEquiv e = toCospan.mapIso (@equivEquivIso X.asFintype Y.asFintype e) := (rfl)

@[simp, grind =]
theorem Cospan.isoOfEquiv_hom {X Y : Cospan.{u}} (e : X ≃ Y) :
    (Cospan.isoOfEquiv e).hom = Cospan.mk ⟨Y.asFintype, homMk e, 𝟙 Y.asFintype⟩ := by
  rw [Cospan.isoOfEquiv_def, Functor.mapIso_hom, toCospan_map]
  rfl

@[simp, grind =]
theorem Cospan.isoOfEquiv_inv {X Y : Cospan.{u}} (e : X ≃ Y) :
    (Cospan.isoOfEquiv e).inv = Cospan.mk ⟨X.asFintype, homMk e.symm, 𝟙 X.asFintype⟩ := by
  rw [Cospan.isoOfEquiv_def, Functor.mapIso_inv, toCospan_map]
  rfl

/-- Precomposing `Cospan.mk P` with `Cospan.mk ⟨X, f, 𝟙 X⟩` precomposes the left leg with `f`. -/
theorem mk_inl_id_comp_mk {X' X Y : Cospan.{u}} (f : X'.asFintype ⟶ X.asFintype)
    (P : CospanRep X.asFintype Y.asFintype) :
    Cospan.mk (X := X') (Y := X) ⟨X.asFintype, f, 𝟙 X.asFintype⟩ ≫ Cospan.mk P =
      Cospan.mk ⟨P.apex, f ≫ P.inl, P.inr⟩ := by
  rw [Cospan.mk_comp_mk]
  refine (Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨pushoutLeftIdEquiv P.inl, fun x ↦ ?_, fun y ↦ ?_⟩⟩
  · change pushoutLeftIdEquiv P.inl (pushoutInl (𝟙 X.asFintype) P.inl (f x)) = P.inl (f x)
    rw [pushoutInl_apply]
    exact pushoutLeftIdEquiv_mk_inl P.inl (f x)
  · change pushoutLeftIdEquiv P.inl (pushoutInr (𝟙 X.asFintype) P.inl (P.inr y)) = P.inr y
    rw [pushoutInr_apply]
    exact pushoutLeftIdEquiv_mk_inr P.inl (P.inr y)

/-- Postcomposing `Cospan.mk P` with `Cospan.mk ⟨Y, 𝟙 Y, g⟩` precomposes the right leg with
`g`. -/
theorem mk_comp_mk_id_inr {X Y Y' : Cospan.{u}} (P : CospanRep X.asFintype Y.asFintype)
    (g : Y'.asFintype ⟶ Y.asFintype) :
    Cospan.mk P ≫ Cospan.mk (X := Y) (Y := Y') ⟨Y.asFintype, 𝟙 Y.asFintype, g⟩ =
      Cospan.mk ⟨P.apex, P.inl, g ≫ P.inr⟩ := by
  rw [Cospan.mk_comp_mk]
  refine (Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨pushoutRightIdEquiv P.inr, fun x ↦ ?_, fun y ↦ ?_⟩⟩
  · change pushoutRightIdEquiv P.inr (pushoutInl P.inr (𝟙 Y.asFintype) (P.inl x)) = P.inl x
    rw [pushoutInl_apply]
    exact pushoutRightIdEquiv_mk_inl P.inr (P.inl x)
  · change pushoutRightIdEquiv P.inr (pushoutInr P.inr (𝟙 Y.asFintype) (g y)) = P.inr (g y)
    rw [pushoutInr_apply]
    exact pushoutRightIdEquiv_mk_inr P.inr (g y)

/-- Every cospan `X → S ← Y` factors canonically as `toCospan.map i ≫ opToCospan.map (op o)`. -/
theorem cospan_mk_eq_toCospan_comp_opToCospan {X Y S : FintypeCat.{u}} (i : X ⟶ S) (o : Y ⟶ S) :
    (Cospan.mk (X := Cospan.of X) (Y := Cospan.of Y) ⟨S, i, o⟩ :
        toCospan.obj X ⟶ toCospan.obj Y) =
      toCospan.map i ≫ opToCospan.map (op o) := by
  change Cospan.mk (X := Cospan.of X) (Y := Cospan.of Y) ⟨S, i, o⟩ =
    Cospan.mk (X := Cospan.of X) (Y := Cospan.of S) ⟨S, i, 𝟙 S⟩ ≫
      Cospan.mk (X := Cospan.of S) (Y := Cospan.of Y) ⟨S, 𝟙 S, o⟩
  rw [Cospan.mk_comp_mk]
  refine (Cospan.mk_eq_mk_iff _ _).mpr
    ⟨⟨(pushoutLeftIdEquiv (𝟙 S)).symm, fun x ↦ ?_, fun y ↦ ?_⟩⟩
  · change (pushoutLeftIdEquiv (𝟙 S)).symm (i x) = pushoutInl (𝟙 S) (𝟙 S) (i x)
    rw [pushoutLeftIdEquiv_symm_apply, ← pushoutInr_apply]
    exact (pushoutInl_apply_eq_pushoutInr_apply (𝟙 S) (𝟙 S) (i x)).symm
  · change (pushoutLeftIdEquiv (𝟙 S)).symm (o y) = pushoutInr (𝟙 S) (𝟙 S) (o y)
    rw [pushoutLeftIdEquiv_symm_apply, pushoutInr_apply]

/-- Postcomposing `Cospan.mk P` with `(Cospan.isoOfEquiv e).hom` precomposes the right leg with
`e.symm`. -/
theorem mk_comp_isoOfEquiv_hom {X Y Y' : Cospan.{u}} (P : CospanRep X.asFintype Y.asFintype)
    (e : Y ≃ Y') :
    Cospan.mk P ≫ (Cospan.isoOfEquiv e).hom =
      Cospan.mk ⟨P.apex, P.inl, homMk e.symm ≫ P.inr⟩ := by
  have hEq : (Cospan.isoOfEquiv e).hom =
      Cospan.mk (X := Y) (Y := Y') ⟨Y.asFintype, 𝟙 Y.asFintype, homMk e.symm⟩ := by
    rw [Cospan.isoOfEquiv_hom]
    exact (Cospan.mk_eq_mk_iff _ _).mpr
      ⟨⟨e.symm, fun y ↦ by simp, fun _ ↦ rfl⟩⟩
  rw [hEq, mk_comp_mk_id_inr]

/-- Precomposing `Cospan.mk P` with `(Cospan.isoOfEquiv e).hom` precomposes the left leg with
`e`. -/
theorem isoOfEquiv_hom_comp_mk {X' X Y : Cospan.{u}} (e : X' ≃ X)
    (P : CospanRep X.asFintype Y.asFintype) :
    (Cospan.isoOfEquiv e).hom ≫ Cospan.mk P =
      Cospan.mk ⟨P.apex, homMk e ≫ P.inl, P.inr⟩ := by
  rw [Cospan.isoOfEquiv_hom]
  exact mk_inl_id_comp_mk (homMk e) P

/-- `Cospan.isoOfEquiv` preserves composition of equivalences. -/
theorem Cospan.isoOfEquiv_hom_comp {X Y Z : Cospan.{u}} (e₁ : X ≃ Y) (e₂ : Y ≃ Z) :
    (Cospan.isoOfEquiv e₁).hom ≫ (Cospan.isoOfEquiv e₂).hom =
      (Cospan.isoOfEquiv (e₁.trans e₂)).hom := by
  rw [Cospan.isoOfEquiv_hom, Cospan.isoOfEquiv_hom, Cospan.isoOfEquiv_hom, Cospan.mk_comp_mk]
  refine (Cospan.mk_eq_mk_iff _ _).mpr
    ⟨⟨pushoutLeftIdEquiv (homMk e₂), fun x ↦ ?_, fun z ↦ ?_⟩⟩
  · change pushoutLeftIdEquiv (homMk e₂) (pushoutInl (𝟙 Y.asFintype) (homMk e₂) (e₁ x)) =
      e₂ (e₁ x)
    rw [pushoutInl_apply]
    exact pushoutLeftIdEquiv_mk_inl (homMk e₂) (e₁ x)
  · change pushoutLeftIdEquiv (homMk e₂) (pushoutInr (𝟙 Y.asFintype) (homMk e₂) z) = z
    rw [pushoutInr_apply]
    exact pushoutLeftIdEquiv_mk_inr (homMk e₂) z

/-! ### Part 3: Coproduct symmetric monoidal structure on `PaperLib.FintypeCat.Cospan.{u}` -/

/-- Tensor product of morphisms in `PaperLib.FintypeCat.Cospan.{u}` given by disjoint union of
cospans. -/
def Cospan.tensorHom {X₁ Y₁ X₂ Y₂ : Cospan.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    Cospan.of (FintypeCat.of (X₁ ⊕ X₂)) ⟶ Cospan.of (FintypeCat.of (Y₁ ⊕ Y₂)) :=
  _root_.Quotient.lift₂ (s₁ := CospanRep.setoid X₁.asFintype Y₁.asFintype)
    (s₂ := CospanRep.setoid X₂.asFintype Y₂.asFintype)
    (fun P Q ↦ Cospan.mk (P.sum Q))
    (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ (Cospan.mk_eq_mk_iff _ _).mpr ⟨CospanIso.sum e₁ e₂⟩) f g

/-- Unfolding equation for `PaperLib.FintypeCat.Cospan.tensorHom`. -/
theorem Cospan.tensorHom_def {X₁ Y₁ X₂ Y₂ : Cospan.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    Cospan.tensorHom f g =
      _root_.Quotient.lift₂ (s₁ := CospanRep.setoid X₁.asFintype Y₁.asFintype)
        (s₂ := CospanRep.setoid X₂.asFintype Y₂.asFintype)
        (fun P Q ↦ Cospan.mk (P.sum Q))
        (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ (Cospan.mk_eq_mk_iff _ _).mpr ⟨CospanIso.sum e₁ e₂⟩) f g :=
  (rfl)

/-- `Cospan.of (finObj.{u} 0)` (the monoidal unit of `PaperLib.FintypeCat.Cospan.{u}`) is
empty. -/
instance Cospan.instIsEmptyOfFinObjZero : IsEmpty (Cospan.of (finObj.{u} 0)) :=
  instIsEmptyFinObjZero

/-- Monoidal structure data on `PaperLib.FintypeCat.Cospan.{u}` with unit `finObj.{u} 0` and
disjoint-union tensor product. -/
@[instance_reducible]
noncomputable instance instMonoidalCategoryStructCospan : MonoidalCategoryStruct Cospan.{u} where
  tensorObj X Y := Cospan.of (FintypeCat.of (X ⊕ Y))
  whiskerLeft X {_ _} f := Cospan.tensorHom (𝟙 X) f
  whiskerRight f Y := Cospan.tensorHom f (𝟙 Y)
  tensorHom f g := Cospan.tensorHom f g
  tensorUnit := Cospan.of (finObj.{u} 0)
  associator X Y Z := Cospan.isoOfEquiv (Equiv.sumAssoc X Y Z)
  leftUnitor X := Cospan.isoOfEquiv (Equiv.emptySum (Cospan.of (finObj.{u} 0)) X)
  rightUnitor X := Cospan.isoOfEquiv (Equiv.sumEmpty X (Cospan.of (finObj.{u} 0)))

/-- Tensor product of objects in `PaperLib.FintypeCat.Cospan.{u}` is disjoint union. -/
@[grind =]
theorem Cospan.tensorObj_def (X Y : Cospan.{u}) :
    X ⊗ Y = Cospan.of (FintypeCat.of (X ⊕ Y)) := rfl

/-- Monoidal unit in `PaperLib.FintypeCat.Cospan.{u}` is `Cospan.of (finObj.{u} 0)`. -/
@[grind =]
theorem Cospan.tensorUnit_def :
    (𝟙_ Cospan.{u}) = Cospan.of (finObj.{u} 0) := rfl

/-- Tensor product of morphisms in `PaperLib.FintypeCat.Cospan.{u}` equals
`Cospan.tensorHom`. -/
@[grind =]
theorem Cospan.tensorHom_eq {X₁ Y₁ X₂ Y₂ : Cospan.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = Cospan.tensorHom f g := rfl

/-- Left whiskering in `PaperLib.FintypeCat.Cospan.{u}` equals `𝟙 X ⊗ₘ f`. -/
@[simp, grind =]
theorem Cospan.whiskerLeft_eq (X : Cospan.{u}) {Y₁ Y₂ : Cospan.{u}} (f : Y₁ ⟶ Y₂) :
    X ◁ f = 𝟙 X ⊗ₘ f := rfl

/-- Right whiskering in `PaperLib.FintypeCat.Cospan.{u}` equals `f ⊗ₘ 𝟙 Y`. -/
@[simp, grind =]
theorem Cospan.whiskerRight_eq {X₁ X₂ : Cospan.{u}} (f : X₁ ⟶ X₂) (Y : Cospan.{u}) :
    f ▷ Y = f ⊗ₘ 𝟙 Y := rfl

/-- Forward morphism of the associator in `PaperLib.FintypeCat.Cospan.{u}`. -/
@[simp, grind =]
theorem Cospan.associator_hom_eq (X Y Z : Cospan.{u}) :
    (α_ X Y Z).hom =
      (Cospan.isoOfEquiv (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ (Y ⊗ Z)) (Equiv.sumAssoc X Y Z)).hom := rfl

/-- Inverse morphism of the associator in `PaperLib.FintypeCat.Cospan.{u}`. -/
@[simp, grind =]
theorem Cospan.associator_inv_eq (X Y Z : Cospan.{u}) :
    (α_ X Y Z).inv =
      (Cospan.isoOfEquiv (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ (Y ⊗ Z)) (Equiv.sumAssoc X Y Z)).inv := rfl

/-- Forward morphism of the left unitor in `PaperLib.FintypeCat.Cospan.{u}`. -/
@[simp, grind =]
theorem Cospan.leftUnitor_hom_eq (X : Cospan.{u}) :
    (λ_ X).hom =
      (Cospan.isoOfEquiv (X := 𝟙_ Cospan.{u} ⊗ X) (Y := X)
        (Equiv.emptySum (Cospan.of (finObj.{u} 0)) X)).hom := rfl

/-- Inverse morphism of the left unitor in `PaperLib.FintypeCat.Cospan.{u}`. -/
@[simp, grind =]
theorem Cospan.leftUnitor_inv_eq (X : Cospan.{u}) :
    (λ_ X).inv =
      (Cospan.isoOfEquiv (X := 𝟙_ Cospan.{u} ⊗ X) (Y := X)
        (Equiv.emptySum (Cospan.of (finObj.{u} 0)) X)).inv := rfl

/-- Forward morphism of the right unitor in `PaperLib.FintypeCat.Cospan.{u}`. -/
@[simp, grind =]
theorem Cospan.rightUnitor_hom_eq (X : Cospan.{u}) :
    (ρ_ X).hom =
      (Cospan.isoOfEquiv (X := X ⊗ 𝟙_ Cospan.{u}) (Y := X)
        (Equiv.sumEmpty X (Cospan.of (finObj.{u} 0)))).hom := rfl

/-- Inverse morphism of the right unitor in `PaperLib.FintypeCat.Cospan.{u}`. -/
@[simp, grind =]
theorem Cospan.rightUnitor_inv_eq (X : Cospan.{u}) :
    (ρ_ X).inv =
      (Cospan.isoOfEquiv (X := X ⊗ 𝟙_ Cospan.{u}) (Y := X)
        (Equiv.sumEmpty X (Cospan.of (finObj.{u} 0)))).inv := rfl

@[simp, grind =]
theorem Cospan.mk_tensorHom_mk {X₁ Y₁ X₂ Y₂ : Cospan.{u}}
    (P : CospanRep X₁.asFintype Y₁.asFintype) (Q : CospanRep X₂.asFintype Y₂.asFintype) :
    Cospan.mk P ⊗ₘ Cospan.mk Q = Cospan.mk (X := X₁ ⊗ X₂) (Y := Y₁ ⊗ Y₂) (P.sum Q) := by
  rw [Cospan.tensorHom_eq, Cospan.tensorHom_def]
  rfl

@[simp, grind =]
theorem Cospan.flip_tensorHom {X₁ Y₁ X₂ Y₂ : Cospan.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    Cospan.flip (f ⊗ₘ g) = Cospan.flip f ⊗ₘ Cospan.flip g := by
  obtain ⟨P, rfl⟩ := Cospan.exists_mk f
  obtain ⟨Q, rfl⟩ := Cospan.exists_mk g
  rw [Cospan.mk_tensorHom_mk, Cospan.flip_mk, Cospan.flip_mk, Cospan.flip_mk,
    Cospan.mk_tensorHom_mk, CospanRep.flip_def, CospanRep.sum_def, CospanRep.sum_def,
    CospanRep.flip_def, CospanRep.flip_def]

/-- `toCospan` sends disjoint-union maps `Sum.map f g` to `toCospan.map f ⊗ₘ toCospan.map g`. -/
theorem toCospan_map_tensorHom {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    toCospan.map f ⊗ₘ toCospan.map g =
      toCospan.map (homMk (Sum.map f g) : FintypeCat.of (X₁ ⊕ X₂) ⟶ FintypeCat.of (Y₁ ⊕ Y₂)) := by
  change Cospan.mk (X := Cospan.of X₁) (Y := Cospan.of Y₁) ⟨Y₁, f, 𝟙 Y₁⟩ ⊗ₘ
      Cospan.mk (X := Cospan.of X₂) (Y := Cospan.of Y₂) ⟨Y₂, g, 𝟙 Y₂⟩ =
    Cospan.mk (X := Cospan.of (FintypeCat.of (X₁ ⊕ X₂)))
      (Y := Cospan.of (FintypeCat.of (Y₁ ⊕ Y₂)))
      ⟨FintypeCat.of (Y₁ ⊕ Y₂), homMk (Sum.map f g), 𝟙 (FintypeCat.of (Y₁ ⊕ Y₂))⟩
  rw [Cospan.mk_tensorHom_mk]
  refine (Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨Equiv.refl _, fun _ ↦ rfl, fun y ↦ ?_⟩⟩
  rcases y with y₁ | y₂ <;> rfl

private def sumCongrTensorEquiv {X₁ Y₁ X₂ Y₂ : Cospan.{u}} (e₁ : X₁ ≃ Y₁) (e₂ : X₂ ≃ Y₂) :
    (X₁ ⊗ X₂ : Cospan.{u}) ≃ (Y₁ ⊗ Y₂ : Cospan.{u}) :=
  Equiv.sumCongr e₁ e₂

private theorem isoOfEquiv_hom_tensor {X₁ Y₁ X₂ Y₂ : Cospan.{u}} (e₁ : X₁ ≃ Y₁) (e₂ : X₂ ≃ Y₂) :
    (Cospan.isoOfEquiv e₁).hom ⊗ₘ (Cospan.isoOfEquiv e₂).hom =
      (Cospan.isoOfEquiv (sumCongrTensorEquiv e₁ e₂)).hom := by
  rw [Cospan.isoOfEquiv_hom, Cospan.isoOfEquiv_hom, Cospan.isoOfEquiv_hom,
    Cospan.mk_tensorHom_mk]
  refine (Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨Equiv.refl _, fun _ ↦ rfl, fun y ↦ ?_⟩⟩
  rcases y with y₁ | y₂ <;> rfl

private theorem id_eq_isoOfEquiv_refl (X : Cospan.{u}) :
    (𝟙 X : X ⟶ X) = (Cospan.isoOfEquiv (Equiv.refl X)).hom := by
  rw [Cospan.id_eq_mk, Cospan.isoOfEquiv_hom]
  exact (Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨Equiv.refl X, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

private theorem cospan_associator_inv_eq_symm (X Y Z : Cospan.{u}) :
    (α_ X Y Z).inv =
      (Cospan.isoOfEquiv (X := X ⊗ (Y ⊗ Z)) (Y := (X ⊗ Y) ⊗ Z)
        (Equiv.sumAssoc X Y Z).symm).hom := by
  rw [Cospan.associator_inv_eq, Cospan.isoOfEquiv_inv, Cospan.isoOfEquiv_hom]

/-- Monoidal category structure on `PaperLib.FintypeCat.Cospan.{u}` under disjoint union. -/
noncomputable instance instMonoidalCategoryCospan : MonoidalCategory Cospan.{u} :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ ↦ by
      rw [Cospan.id_eq_mk, Cospan.id_eq_mk, Cospan.id_eq_mk, Cospan.mk_tensorHom_mk]
      refine (Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨Equiv.refl _, fun x ↦ ?_, fun y ↦ ?_⟩⟩
      · rcases x with x₁ | x₂ <;> rfl
      · rcases y with y₁ | y₂ <;> rfl)
    (id_tensorHom := fun _ {_ _} _ ↦ rfl)
    (tensorHom_id := fun {_ _} _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ by
      obtain ⟨P₁, rfl⟩ := Cospan.exists_mk f₁
      obtain ⟨P₂, rfl⟩ := Cospan.exists_mk f₂
      obtain ⟨Q₁, rfl⟩ := Cospan.exists_mk g₁
      obtain ⟨Q₂, rfl⟩ := Cospan.exists_mk g₂
      exact (Cospan.mk_eq_mk_iff _ _).mpr ⟨CospanIso.sumComp P₁ P₂ Q₁ Q₂⟩)
    (associator_naturality := fun f₁ f₂ f₃ ↦ by
      obtain ⟨P₁, rfl⟩ := Cospan.exists_mk f₁
      obtain ⟨P₂, rfl⟩ := Cospan.exists_mk f₂
      obtain ⟨P₃, rfl⟩ := Cospan.exists_mk f₃
      rw [Cospan.associator_hom_eq, Cospan.associator_hom_eq, Cospan.mk_tensorHom_mk,
        Cospan.mk_tensorHom_mk, Cospan.mk_tensorHom_mk, Cospan.mk_tensorHom_mk,
        mk_comp_isoOfEquiv_hom, isoOfEquiv_hom_comp_mk]
      refine (Cospan.mk_eq_mk_iff _ _).mpr
        ⟨⟨Equiv.sumAssoc P₁.apex P₂.apex P₃.apex, fun x ↦ ?_, fun y ↦ ?_⟩⟩
      · rcases x with (x₁ | x₂) | x₃ <;> rfl
      · rcases y with y₁ | (y₂ | y₃) <;> rfl)
    (leftUnitor_naturality := fun {X Y} f ↦ by
      obtain ⟨P, rfl⟩ := Cospan.exists_mk f
      rw [Cospan.leftUnitor_hom_eq, Cospan.leftUnitor_hom_eq, Cospan.id_eq_mk,
        Cospan.mk_tensorHom_mk, mk_comp_isoOfEquiv_hom, isoOfEquiv_hom_comp_mk]
      refine (Cospan.mk_eq_mk_iff _ _).mpr
        ⟨⟨Equiv.emptySum (finObj.{u} 0) P.apex, fun x ↦ ?_, fun _ ↦ rfl⟩⟩
      rcases x with i | x; exacts [Fin.elim0 i.down, rfl])
    (rightUnitor_naturality := fun {X Y} f ↦ by
      obtain ⟨P, rfl⟩ := Cospan.exists_mk f
      rw [Cospan.rightUnitor_hom_eq, Cospan.rightUnitor_hom_eq, Cospan.id_eq_mk,
        Cospan.mk_tensorHom_mk, mk_comp_isoOfEquiv_hom, isoOfEquiv_hom_comp_mk]
      refine (Cospan.mk_eq_mk_iff _ _).mpr
        ⟨⟨Equiv.sumEmpty P.apex (finObj.{u} 0), fun x ↦ ?_, fun _ ↦ rfl⟩⟩
      rcases x with x | i; exacts [rfl, Fin.elim0 i.down])
    (pentagon := fun W X Y Z ↦ by
      rw [Cospan.associator_hom_eq, Cospan.associator_hom_eq, Cospan.associator_hom_eq,
        Cospan.associator_hom_eq, Cospan.associator_hom_eq, id_eq_isoOfEquiv_refl Z,
        id_eq_isoOfEquiv_refl W, isoOfEquiv_hom_tensor, isoOfEquiv_hom_tensor,
        Cospan.isoOfEquiv_hom_comp, Cospan.isoOfEquiv_hom_comp, Cospan.isoOfEquiv_hom_comp]
      exact congrArg (fun e ↦ (Cospan.isoOfEquiv e).hom)
        (Equiv.ext fun s ↦ by rcases s with ((w | x) | y) | z <;> rfl))
    (triangle := fun X Y ↦ by
      rw [Cospan.associator_hom_eq, Cospan.leftUnitor_hom_eq, Cospan.rightUnitor_hom_eq,
        id_eq_isoOfEquiv_refl X, id_eq_isoOfEquiv_refl Y, isoOfEquiv_hom_tensor,
        isoOfEquiv_hom_tensor, Cospan.isoOfEquiv_hom_comp]
      exact congrArg (fun e ↦ (Cospan.isoOfEquiv e).hom)
        (Equiv.ext fun s ↦ by rcases s with (x | i) | y; exacts [rfl, Fin.elim0 i.down, rfl]))

/-- Braided monoidal structure on `PaperLib.FintypeCat.Cospan.{u}` given by `Equiv.sumComm`. -/
@[instance_reducible]
noncomputable instance instBraidedCategoryCospan : BraidedCategory Cospan.{u} where
  braiding X Y := Cospan.isoOfEquiv (X := X ⊗ Y) (Y := Y ⊗ X) (Equiv.sumComm X Y)
  braiding_naturality_right X {_ _} f := by
    obtain ⟨P, rfl⟩ := Cospan.exists_mk f
    rw [Cospan.whiskerLeft_eq, Cospan.whiskerRight_eq, Cospan.id_eq_mk, Cospan.mk_tensorHom_mk,
      Cospan.mk_tensorHom_mk, mk_comp_isoOfEquiv_hom, isoOfEquiv_hom_comp_mk]
    refine (Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨Equiv.sumComm X P.apex, fun s ↦ ?_, fun s ↦ ?_⟩⟩
    · rcases s with x | y <;> rfl
    · rcases s with y | x <;> rfl
  braiding_naturality_left {_ _} f Z := by
    obtain ⟨P, rfl⟩ := Cospan.exists_mk f
    rw [Cospan.whiskerLeft_eq, Cospan.whiskerRight_eq, Cospan.id_eq_mk, Cospan.mk_tensorHom_mk,
      Cospan.mk_tensorHom_mk, mk_comp_isoOfEquiv_hom, isoOfEquiv_hom_comp_mk]
    refine (Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨Equiv.sumComm P.apex Z, fun s ↦ ?_, fun s ↦ ?_⟩⟩
    · rcases s with x | z <;> rfl
    · rcases s with z | y <;> rfl
  hexagon_forward X Y Z := by
    rw [Cospan.whiskerRight_eq, Cospan.whiskerLeft_eq, Cospan.associator_hom_eq,
      Cospan.associator_hom_eq, Cospan.associator_hom_eq, id_eq_isoOfEquiv_refl Z,
      id_eq_isoOfEquiv_refl Y, isoOfEquiv_hom_tensor, isoOfEquiv_hom_tensor,
      Cospan.isoOfEquiv_hom_comp, Cospan.isoOfEquiv_hom_comp,
      Cospan.isoOfEquiv_hom_comp, Cospan.isoOfEquiv_hom_comp]
    exact congrArg (fun e ↦ (Cospan.isoOfEquiv e).hom)
      (Equiv.ext fun s ↦ by rcases s with (x | y) | z <;> rfl)
  hexagon_reverse X Y Z := by
    rw [Cospan.whiskerRight_eq, Cospan.whiskerLeft_eq, cospan_associator_inv_eq_symm,
      cospan_associator_inv_eq_symm, cospan_associator_inv_eq_symm, id_eq_isoOfEquiv_refl X,
      id_eq_isoOfEquiv_refl Y, isoOfEquiv_hom_tensor, isoOfEquiv_hom_tensor,
      Cospan.isoOfEquiv_hom_comp, Cospan.isoOfEquiv_hom_comp,
      Cospan.isoOfEquiv_hom_comp, Cospan.isoOfEquiv_hom_comp]
    exact congrArg (fun e ↦ (Cospan.isoOfEquiv e).hom)
      (Equiv.ext fun s ↦ by rcases s with x | (y | z) <;> rfl)

/-- Forward morphism of the symmetry braiding in `PaperLib.FintypeCat.Cospan.{u}`. -/
@[simp, grind =]
theorem Cospan.braiding_hom_eq (X Y : Cospan.{u}) :
    (β_ X Y).hom =
      (Cospan.isoOfEquiv (X := X ⊗ Y) (Y := Y ⊗ X) (Equiv.sumComm X Y)).hom := rfl

/-- Symmetric monoidal structure on `PaperLib.FintypeCat.Cospan.{u}`. -/
noncomputable instance instSymmetricCategoryCospan : SymmetricCategory Cospan.{u} where
  symmetry X Y := by
    rw [Cospan.braiding_hom_eq, Cospan.braiding_hom_eq, Cospan.isoOfEquiv_hom_comp,
      id_eq_isoOfEquiv_refl]
    exact congrArg (fun e ↦ (Cospan.isoOfEquiv e).hom)
      (Equiv.ext fun s ↦ by rcases s with x | y <;> rfl)

/-! ### Part 4: Isomorphisms and the wide subcategory `PaperLib.FintypeCat.MonicCospan.{u}` -/

/-- Morphism property on `PaperLib.FintypeCat.Cospan.{u}` selecting cospans whose input and
output legs are both injective. -/
def isMonicCospan : MorphismProperty Cospan.{u} :=
  fun _ _ f ↦ Cospan.lift CospanRep.IsMonic (fun _ _ ⟨e⟩ ↦ propext (CospanIso.isMonic_iff e)) f

/-- Unfolding equation for `PaperLib.FintypeCat.isMonicCospan`. -/
theorem isMonicCospan_def {X Y : Cospan.{u}} (f : X ⟶ Y) :
    isMonicCospan f ↔
      Cospan.lift CospanRep.IsMonic (fun _ _ ⟨e⟩ ↦ propext (CospanIso.isMonic_iff e)) f :=
  Iff.rfl

@[simp, grind =]
theorem isMonicCospan_mk {X Y : Cospan.{u}} (P : CospanRep X.asFintype Y.asFintype) :
    isMonicCospan (Cospan.mk P) ↔ Function.Injective P.inl ∧ Function.Injective P.inr :=
  Iff.rfl

/-- Every isomorphism in `PaperLib.FintypeCat.Cospan.{u}` has injective input and output legs. -/
theorem isMonicCospan_of_isIso {X Y : Cospan.{u}} (f : X ⟶ Y) [IsIso f] : isMonicCospan f := by
  have hf_inv : f ≫ inv f = 𝟙 X := IsIso.hom_inv_id f
  have hinv_f : inv f ≫ f = 𝟙 Y := IsIso.inv_hom_id f
  obtain ⟨Q, hQ_eq⟩ := Cospan.exists_mk (inv f)
  obtain ⟨P, rfl⟩ := Cospan.exists_mk f
  rw [hQ_eq] at hf_inv hinv_f
  obtain ⟨e₁⟩ := (Cospan.mk_eq_mk_iff _ _).mp hf_inv
  obtain ⟨e₂⟩ := (Cospan.mk_eq_mk_iff _ _).mp hinv_f
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun y₁ y₂ hy ↦ ?_⟩
  · have h₁ : e₁.equiv (pushoutInl P.inr Q.inl (P.inl x₁)) = x₁ := e₁.inl_comm x₁
    have h₂ : e₁.equiv (pushoutInl P.inr Q.inl (P.inl x₂)) = x₂ := e₁.inl_comm x₂
    exact h₁.symm.trans (by rw [hx]; exact h₂)
  · have h₁ : e₂.equiv (pushoutInr Q.inr P.inl (P.inr y₁)) = y₁ := e₂.inr_comm y₁
    have h₂ : e₂.equiv (pushoutInr Q.inr P.inl (P.inr y₂)) = y₂ := e₂.inr_comm y₂
    exact h₁.symm.trans (by rw [hy]; exact h₂)

/-- Reversal preserves isomorphisms in `PaperLib.FintypeCat.Cospan.{u}`. -/
theorem Cospan.isIso_flip {X Y : Cospan.{u}} (f : X ⟶ Y) [IsIso f] : IsIso (Cospan.flip f) :=
  ⟨⟨Cospan.flip (inv f), by rw [← Cospan.flip_comp, IsIso.inv_hom_id, Cospan.flip_id],
    by rw [← Cospan.flip_comp, IsIso.hom_inv_id, Cospan.flip_id]⟩⟩

/-- Characterization of isomorphisms in `PaperLib.FintypeCat.Cospan.{u}`: `Cospan.mk P` is an
isomorphism if and only if both legs `P.inl` and `P.inr` are bijective. -/
theorem isIso_cospan_mk_iff {X Y : FintypeCat.{u}} (P : CospanRep X Y) :
    IsIso (Cospan.mk (X := Cospan.of X) (Y := Cospan.of Y) P) ↔
      Function.Bijective P.inl ∧ Function.Bijective P.inr := by
  let f : Cospan.of X ⟶ Cospan.of Y := Cospan.mk P
  change IsIso f ↔ _
  constructor
  · intro _
    have hP : isMonicCospan f := isMonicCospan_of_isIso f
    have hQ : isMonicCospan (inv f) := isMonicCospan_of_isIso (inv f)
    have hComp : f ≫ inv f = 𝟙 _ := IsIso.hom_inv_id f
    obtain ⟨Q, hQ_eq⟩ := Cospan.exists_mk (inv f)
    rw [hQ_eq] at hQ hComp
    obtain ⟨e⟩ := (Cospan.mk_eq_mk_iff _ _).mp hComp
    have hCardEq : Nat.card (pushoutObj P.inr Q.inl) = Nat.card X := by
      simpa using Nat.card_congr e.equiv
    rw [natCard_pushoutObj_of_injective P.inr hQ.1] at hCardEq
    have hXP : Nat.card X ≤ Nat.card P.apex := natCard_le_of_injective hP.1
    have hYP : Nat.card Y ≤ Nat.card P.apex := natCard_le_of_injective hP.2
    have hYQ : Nat.card Y ≤ Nat.card Q.apex := natCard_le_of_injective hQ.1
    have hXQ : Nat.card X ≤ Nat.card Q.apex := natCard_le_of_injective hQ.2
    have hPeqX : Nat.card P.apex.obj ≤ Nat.card X.obj := by omega
    have hPeqY : Nat.card P.apex.obj ≤ Nat.card Y.obj := by omega
    exact ⟨hP.1.bijective_of_nat_card_le hPeqX, hP.2.bijective_of_nat_card_le hPeqY⟩
  · rintro ⟨hl, hr⟩
    let el : X ≃ P.apex := Equiv.ofBijective P.inl hl
    let er : Y ≃ P.apex := Equiv.ofBijective P.inr hr
    have hEq : f = (Cospan.isoOfEquiv (X := Cospan.of X) (Y := Cospan.of Y)
        (el.trans er.symm)).hom := by
      rw [Cospan.isoOfEquiv_hom]
      refine (Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨er.symm, fun x ↦ ?_, fun y ↦ ?_⟩⟩
      · simp [el, homMk_apply]
      · simp [er]
    rw [hEq]
    infer_instance

/-- `isMonicCospan` contains identities and is closed under pushout composition. -/
instance instIsMultiplicativeIsMonicCospan : isMonicCospan.IsMultiplicative where
  id_mem _ := ⟨Function.injective_id, Function.injective_id⟩
  comp_mem f g hP hQ := by
    obtain ⟨P, rfl⟩ := Cospan.exists_mk f
    obtain ⟨Q, rfl⟩ := Cospan.exists_mk g
    exact ⟨(pushoutInl_injective_of_injective P.inr hQ.1).comp hP.1,
      (pushoutInr_injective_of_injective hP.2 Q.inl).comp hQ.2⟩

/-- `isMonicCospan` is compatible with the disjoint-union monoidal product on
`PaperLib.FintypeCat.Cospan.{u}`. -/
instance instIsMonoidalIsMonicCospan : isMonicCospan.IsMonoidal :=
  MorphismProperty.IsMonoidal.mk' isMonicCospan fun f g hP hQ ↦ by
    obtain ⟨P, rfl⟩ := Cospan.exists_mk f
    obtain ⟨Q, rfl⟩ := Cospan.exists_mk g
    rw [Cospan.mk_tensorHom_mk, isMonicCospan_mk]
    exact ⟨Sum.map_injective.mpr ⟨hP.1, hQ.1⟩, Sum.map_injective.mpr ⟨hP.2, hQ.2⟩⟩

/-- `isMonicCospan` contains the associator isomorphisms of `PaperLib.FintypeCat.Cospan.{u}`. -/
instance instIsStableUnderAssociatorIsMonicCospan : isMonicCospan.IsStableUnderAssociator where
  associator_hom_mem _ _ _ := isMonicCospan_of_isIso _
  associator_inv_mem _ _ _ := isMonicCospan_of_isIso _

/-- `isMonicCospan` contains the left and right unitor isomorphisms of
`PaperLib.FintypeCat.Cospan.{u}`. -/
instance instIsStableUnderUnitorIsMonicCospan : isMonicCospan.IsStableUnderUnitor where
  leftUnitor_hom_mem _ := isMonicCospan_of_isIso _
  leftUnitor_inv_mem _ := isMonicCospan_of_isIso _
  rightUnitor_hom_mem _ := isMonicCospan_of_isIso _
  rightUnitor_inv_mem _ := isMonicCospan_of_isIso _

/-- `isMonicCospan` is monoidal-stable on `PaperLib.FintypeCat.Cospan.{u}`. -/
instance instIsMonoidalStableIsMonicCospan : isMonicCospan.IsMonoidalStable where

/-- `isMonicCospan` is stable under the symmetric braiding of `PaperLib.FintypeCat.Cospan.{u}`. -/
instance instIsStableUnderBraidingIsMonicCospan : isMonicCospan.IsStableUnderBraiding where
  braiding_hom_mem _ _ := isMonicCospan_of_isIso _
  braiding_inv_mem _ _ := isMonicCospan_of_isIso _

/-- The wide symmetric monoidal subcategory of `PaperLib.FintypeCat.Cospan.{u}` consisting of
cospans with injective input and output legs. -/
abbrev MonicCospan : Type (u + 1) := WideSubcategory isMonicCospan.{u}

/-- Unfolding equation for `PaperLib.FintypeCat.MonicCospan`. -/
theorem monicCospan_def : MonicCospan.{u} = WideSubcategory isMonicCospan.{u} := rfl

end CospanCategory

end PaperLib.FintypeCat
