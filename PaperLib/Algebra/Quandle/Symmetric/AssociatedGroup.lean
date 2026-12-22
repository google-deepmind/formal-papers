module

public import PaperLib.Algebra.Quandle.Symmetric.Constructions
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.GroupTheory.Perm.Fin

/-!
# Associated Group and Canonical Action of a Symmetric Rack or Symmetric Quandle

This module defines the Kamada--Oshiro associated group `Quandle.SymRack.AssociatedGroup R` of a
symmetric rack or symmetric quandle `R` in Mathlib's left-acting convention `y ◃ x`
(matching the right-acting presentation
`⟨ e_x (x ∈ R) | e_{x * y} = e_y⁻¹ e_x e_y, e_{ρ(x)} = e_x⁻¹ ⟩` via `(y, x) ↦ y ◃ x`),
establishes its universal property, generator-monoid induction, functoriality on
`Quandle.SymRackHom` and `Quandle.SymRackEquiv`, parity augmentation, canonical right action
`MulAction (AssociatedGroup R)ᵐᵒᵖ R` via `Quandle.SymRack.leftTranslation`, and explicit
computations on `Quandle.SymQuandle.TrivialSwapBool` and `Quandle.Conj G`.

## Main declarations

- `Quandle.SymRack.associatedRelSet`, `Quandle.SymRack.AssociatedGroup`,
  `Quandle.SymRack.AssociatedGroup.of`, `Quandle.SymRack.AssociatedGroup.of_act`,
  `Quandle.SymRack.AssociatedGroup.of_symm`, `Quandle.SymRack.AssociatedGroup.of_invAct`,
  `Quandle.SymRack.AssociatedGroup.lift`, `Quandle.SymRack.AssociatedGroup.lift_of`,
  `Quandle.SymRack.AssociatedGroup.hom_ext`, `Quandle.SymRack.AssociatedGroup.eq_lift_iff`,
  `Quandle.SymRack.AssociatedGroup.closure_range_of`,
  `Quandle.SymRack.AssociatedGroup.induction_on`, `Quandle.SymRack.AssociatedGroup.liftEquiv`:
  presentation, relations, universal property, and generator induction.
- `Quandle.SymRack.AssociatedGroup.mapHom`, `Quandle.SymRack.AssociatedGroup.mapEquiv`:
  functoriality on `Quandle.SymRackHom` and `Quandle.SymRackEquiv`.
- `Quandle.SymRack.AssociatedGroup.parityAug`, `Quandle.SymRack.AssociatedGroup.of_ne_one`,
  `Quandle.SymRack.AssociatedGroup.nontrivial_iff`: canonical mod-2 augmentation and nontriviality.
- `Quandle.SymRack.leftTranslation`, `Quandle.SymRack.leftTranslation_symm`,
  `Quandle.SymRack.leftTranslation_act`, `Quandle.SymRack.leftTranslation_invAct`,
  `Quandle.SymRack.AssociatedGroup.toAutOp`, `Quandle.SymRack.AssociatedGroup.instMulActionOp`,
  `Quandle.SymRack.AssociatedGroup.op_of_smul`, `Quandle.SymRack.AssociatedGroup.inv_op_of_smul`,
  `Quandle.SymRack.AssociatedGroup.op_inv_of_smul`, `Quandle.SymRack.AssociatedGroup.smul_act`,
  `Quandle.SymRack.AssociatedGroup.smul_symm`, `Quandle.SymRack.AssociatedGroup.conj_of`,
  `Quandle.SymRack.AssociatedGroup.act_mem_orbit`,
  `Quandle.SymRack.AssociatedGroup.invAct_mem_orbit`,
  `Quandle.SymRack.AssociatedGroup.isConj_of_mem_orbit`,
  `Quandle.SymRack.AssociatedGroup.not_mem_orbit_symm_trivialSwapBool`: canonical right action on
  `R`, orbit conjugacy, and non-closure of orbits under `symm`.
- `Quandle.SymRack.AssociatedGroup.trivialSwapBoolEquivInt`,
  `Quandle.SymRack.AssociatedGroup.conjToGroupOp`,
  `Quandle.SymRack.AssociatedGroup.surjective_conjToGroupOp`,
  `Quandle.SymRack.AssociatedGroup.exists_nontrivial_associatedGroup_noncomm`,
  `Quandle.SymRack.AssociatedGroup.exists_nontrivial_associatedGroup_comm_and_noncomm`: isomorphism
  `AssociatedGroup SymQuandle.TrivialSwapBool ≃* Multiplicative ℤ`, surjection onto `Gᵐᵒᵖ` for
  conjugation quandles, and `[Nontrivial]` non-abelianity witness on `Conj (Equiv.Perm (Fin 3))`.

## References

* Biswadeep Karmakar, Deepanshi Saraf, Mahender Singh, *Generalized (co)homology of symmetric
  quandles over homogeneous Beck modules*, arXiv:2401.14143 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Quandles

namespace Quandle

namespace SymRack

/-! ### Defining Relations, Associated Group, and Universal Property -/

section Definition
variable {R : Type*} [SymmetricRack R]

variable (R) in
/-- Defining relation set in `FreeGroup R` for `Quandle.SymRack.AssociatedGroup R`, encoding
`of (y ◃ x) = (of y)⁻¹ * of x * of y` and `of (symm x) = (of x)⁻¹`. -/
def associatedRelSet : Set (FreeGroup R) :=
  { r | (∃ x y : R,
      r = FreeGroup.of (y ◃ x) * ((FreeGroup.of y)⁻¹ * FreeGroup.of x * FreeGroup.of y)⁻¹) ∨
    (∃ x : R, r = FreeGroup.of (SymmetricRack.symm x) * FreeGroup.of x) }

variable (R) in
/-- Definitional unfolding of `SymRack.associatedRelSet`. -/
theorem associatedRelSet_def :
    associatedRelSet R =
      { r | (∃ x y : R, r = FreeGroup.of (y ◃ x) *
          ((FreeGroup.of y)⁻¹ * FreeGroup.of x * FreeGroup.of y)⁻¹) ∨
        (∃ x : R, r = FreeGroup.of (SymmetricRack.symm x) * FreeGroup.of x) } := rfl

/-- Membership characterization for `SymRack.associatedRelSet R`. -/
theorem mem_associatedRelSet_iff {r : FreeGroup R} :
    r ∈ associatedRelSet R ↔
      (∃ x y : R,
        r = FreeGroup.of (y ◃ x) * ((FreeGroup.of y)⁻¹ * FreeGroup.of x * FreeGroup.of y)⁻¹) ∨
      (∃ x : R, r = FreeGroup.of (SymmetricRack.symm x) * FreeGroup.of x) := Iff.rfl

/-- Every rack-action relation word belongs to `SymRack.associatedRelSet R`. -/
theorem act_rel_mem_associatedRelSet (x y : R) :
    FreeGroup.of (y ◃ x) * ((FreeGroup.of y)⁻¹ * FreeGroup.of x * FreeGroup.of y)⁻¹ ∈
      associatedRelSet R := Or.inl ⟨x, y, rfl⟩

/-- Every good-involution relation word belongs to `SymRack.associatedRelSet R`. -/
theorem symm_rel_mem_associatedRelSet (x : R) :
    FreeGroup.of (SymmetricRack.symm x) * FreeGroup.of x ∈ associatedRelSet R := Or.inr ⟨x, rfl⟩

variable (R) in
/-- The **associated group** of a symmetric rack (or symmetric quandle) `R`, presented by
generators `of x` subject to `of (y ◃ x) = (of y)⁻¹ * of x * of y` and
`of (SymmetricRack.symm x) = (of x)⁻¹`. -/
def AssociatedGroup : Type _ := PresentedGroup (associatedRelSet R)

namespace AssociatedGroup

/-- Group structure on `SymRack.AssociatedGroup R` inherited from `PresentedGroup`. -/
instance instGroup : Group (AssociatedGroup R) :=
  inferInstanceAs (Group (PresentedGroup (associatedRelSet R)))

/-- Inhabited instance on `SymRack.AssociatedGroup R` with default element `1`. -/
instance instInhabited : Inhabited (AssociatedGroup R) := ⟨1⟩

/-- Canonical generator map `R → SymRack.AssociatedGroup R`. -/
def of (x : R) : AssociatedGroup R := PresentedGroup.of x

/-- Definitional unfolding of `SymRack.AssociatedGroup.of`. -/
theorem of_def (x : R) : of x = (PresentedGroup.of x : PresentedGroup (associatedRelSet R)) := rfl

/-- Fundamental rack-action relation `of (y ◃ x) = (of y)⁻¹ * of x * of y`. -/
@[simp, grind =] theorem of_act (x y : R) : of (y ◃ x) = (of y)⁻¹ * of x * of y := by
  have hmk := PresentedGroup.mk_eq_mk_of_mul_inv_mem (act_rel_mem_associatedRelSet x y)
  simp only [map_mul, map_inv] at hmk; exact hmk

/-- Fundamental good-involution relation `of (SymmetricRack.symm x) = (of x)⁻¹`. -/
@[simp, grind =] theorem of_symm (x : R) : of (SymmetricRack.symm x) = (of x)⁻¹ := by
  have hone := PresentedGroup.one_of_mem (symm_rel_mem_associatedRelSet x)
  rw [map_mul] at hone; exact eq_inv_of_mul_eq_one_left hone

/-- Inverse rack-action relation `of (y ◃⁻¹ x) = of y * of x * (of y)⁻¹`. -/
@[simp, grind =] theorem of_invAct (x y : R) : of (y ◃⁻¹ x) = of y * of x * (of y)⁻¹ := by
  rw [← SymmetricRack.symm_act_eq_invAct, of_act, of_symm, inv_inv]

/-- Universal property of `SymRack.AssociatedGroup R`: any map `f : R → G` satisfying
`f (y ◃ x) = (f y)⁻¹ * f x * f y` and `f (SymmetricRack.symm x) = (f x)⁻¹` extends uniquely to
`AssociatedGroup R →* G`. -/
def lift {G : Type*} [Group G] (f : R → G)
    (hf_act : ∀ x y : R, f (y ◃ x) = (f y)⁻¹ * f x * f y)
    (hf_symm : ∀ x : R, f (SymmetricRack.symm x) = (f x)⁻¹) : AssociatedGroup R →* G :=
  PresentedGroup.toGroup (f := f) fun r hr ↦ by
    rcases hr with ⟨x, y, rfl⟩ | ⟨x, rfl⟩
    · simp [hf_act]
    · simp [hf_symm]

/-- Evaluation of `SymRack.AssociatedGroup.lift` on a generator `of x`. -/
@[simp, grind =] theorem lift_of {G : Type*} [Group G] (f : R → G)
    (hf_act : ∀ x y : R, f (y ◃ x) = (f y)⁻¹ * f x * f y)
    (hf_symm : ∀ x : R, f (SymmetricRack.symm x) = (f x)⁻¹) (x : R) :
    lift f hf_act hf_symm (of x) = f x := PresentedGroup.toGroup.of _

/-- Two group homomorphisms out of `SymRack.AssociatedGroup R` are equal iff they agree on all
generators `of x`. -/
@[ext] theorem hom_ext {G : Type*} [Group G] {φ ψ : AssociatedGroup R →* G}
    (h : ∀ x : R, φ (of x) = ψ (of x)) : φ = ψ := PresentedGroup.ext h

/-- Uniqueness characterization of `SymRack.AssociatedGroup.lift` by its values on generators. -/
theorem eq_lift_iff {G : Type*} [Group G] (f : R → G)
    (hf_act : ∀ x y : R, f (y ◃ x) = (f y)⁻¹ * f x * f y)
    (hf_symm : ∀ x : R, f (SymmetricRack.symm x) = (f x)⁻¹) {φ : AssociatedGroup R →* G} :
    φ = lift f hf_act hf_symm ↔ ∀ x : R, φ (of x) = f x := by
  rw [AssociatedGroup.hom_ext_iff]; simp only [lift_of]

variable (R) in
/-- The image of `of : R → AssociatedGroup R` generates `AssociatedGroup R` as a subgroup. -/
@[simp] theorem closure_range_of :
    Subgroup.closure (Set.range (of : R → AssociatedGroup R)) = ⊤ :=
  PresentedGroup.closure_range_of (associatedRelSet R)

/-- Monoid-generator induction principle on `SymRack.AssociatedGroup R`: because
`(of x)⁻¹ = of (SymmetricRack.symm x)`, every element lies in the submonoid generated by `of`. -/
@[elab_as_elim, induction_eliminator]
theorem induction_on {motive : AssociatedGroup R → Prop} (g : AssociatedGroup R)
    (one : motive 1) (of : ∀ x : R, motive (of x))
    (mul : ∀ u v : AssociatedGroup R, motive u → motive v → motive (u * v)) : motive g := by
  refine PresentedGroup.induction_on g fun z ↦ ?_
  induction z using FreeGroup.induction_on with
  | one => rw [map_one]; exact one
  | of x => exact of x
  | inv_of x _ =>
    have hinv : PresentedGroup.mk (associatedRelSet R) (FreeGroup.of x)⁻¹ =
        SymRack.AssociatedGroup.of (SymmetricRack.symm x) := by
      rw [map_inv]; exact (of_symm x).symm
    rw [hinv]; exact of (SymmetricRack.symm x)
  | mul u v ihu ihv => rw [map_mul]; exact mul _ _ ihu ihv

variable (R) in
/-- Universal bijection between compatible maps `R → G` and homomorphisms
`SymRack.AssociatedGroup R →* G`. -/
def liftEquiv (G : Type*) [Group G] :
    { f : R → G // (∀ x y : R, f (y ◃ x) = (f y)⁻¹ * f x * f y) ∧
        (∀ x : R, f (SymmetricRack.symm x) = (f x)⁻¹) } ≃ (AssociatedGroup R →* G) where
  toFun f := lift f.val f.property.1 f.property.2
  invFun φ := ⟨fun x ↦ φ (of x), fun x y ↦ by simp, fun x ↦ by simp⟩
  left_inv f := Subtype.ext (funext fun x ↦ lift_of _ _ _ x)
  right_inv φ := hom_ext fun x ↦ lift_of _ _ _ x

/-- Evaluation of `SymRack.AssociatedGroup.liftEquiv R G` on a compatible map. -/
@[simp] theorem liftEquiv_apply {G : Type*} [Group G]
    (f : { f : R → G // (∀ x y : R, f (y ◃ x) = (f y)⁻¹ * f x * f y) ∧
        (∀ x : R, f (SymmetricRack.symm x) = (f x)⁻¹) }) :
    liftEquiv R G f = lift f.val f.property.1 f.property.2 := rfl

/-- Evaluation of `(SymRack.AssociatedGroup.liftEquiv R G).symm` at `x : R`. -/
@[simp, grind =] theorem liftEquiv_symm_apply {G : Type*} [Group G] (φ : AssociatedGroup R →* G)
    (x : R) : ((liftEquiv R G).symm φ).val x = φ (of x) := rfl

end AssociatedGroup
end Definition

/-! ### Functoriality on `SymRackHom` and `SymRackEquiv` -/

namespace AssociatedGroup

section Functoriality
variable {R₁ R₂ R₃ : Type*} [SymmetricRack R₁] [SymmetricRack R₂] [SymmetricRack R₃]

/-- Group homomorphism `AssociatedGroup R₁ →* AssociatedGroup R₂` induced by `f : SymRackHom R₁ R₂`.
-/
def mapHom (f : SymRackHom R₁ R₂) : AssociatedGroup R₁ →* AssociatedGroup R₂ :=
  lift (fun x ↦ of (f x)) (fun x y ↦ by rw [f.map_act, of_act])
    (fun x ↦ by rw [f.map_symm, of_symm])

/-- Definitional unfolding of `SymRack.AssociatedGroup.mapHom`. -/
theorem mapHom_def (f : SymRackHom R₁ R₂) :
    mapHom f = lift (fun x ↦ of (f x)) (fun x y ↦ by rw [f.map_act, of_act])
      (fun x ↦ by rw [f.map_symm, of_symm]) := rfl

/-- Action of `SymRack.AssociatedGroup.mapHom f` on a generator `of x`. -/
@[simp, grind =] theorem mapHom_of (f : SymRackHom R₁ R₂) (x : R₁) :
    mapHom f (of x) = of (f x) := lift_of _ _ _ x

/-- Uniqueness characterization of `SymRack.AssociatedGroup.mapHom f` on generators. -/
theorem eq_mapHom_iff {f : SymRackHom R₁ R₂} {φ : AssociatedGroup R₁ →* AssociatedGroup R₂} :
    φ = mapHom f ↔ ∀ x : R₁, φ (of x) = of (f x) := by
  rw [AssociatedGroup.hom_ext_iff]
  simp only [mapHom_of]

/-- `SymRack.AssociatedGroup.mapHom` preserves `SymRackHom.id R₁`. -/
@[simp] theorem mapHom_id : mapHom (SymRackHom.id R₁) = MonoidHom.id (AssociatedGroup R₁) := by
  ext x; simp

/-- Functoriality of `SymRack.AssociatedGroup.mapHom` under composition of `SymRackHom`. -/
theorem mapHom_comp (g : SymRackHom R₂ R₃) (f : SymRackHom R₁ R₂) :
    mapHom (g.comp f) = (mapHom g).comp (mapHom f) := by ext x; simp

/-- Pointwise composition law for `SymRack.AssociatedGroup.mapHom`. -/
@[simp] theorem mapHom_comp_apply (g : SymRackHom R₂ R₃) (f : SymRackHom R₁ R₂)
    (w : AssociatedGroup R₁) : mapHom g (mapHom f w) = mapHom (g.comp f) w :=
  (DFunLike.congr_fun (mapHom_comp g f) w).symm

/-- Group isomorphism `AssociatedGroup R₁ ≃* AssociatedGroup R₂` induced by
`e : SymRackEquiv R₁ R₂`. -/
def mapEquiv (e : SymRackEquiv R₁ R₂) : AssociatedGroup R₁ ≃* AssociatedGroup R₂ :=
  { mapHom e.toSymRackHom with
    invFun := mapHom e.symm.toSymRackHom
    left_inv := fun w ↦ by
      have h : (mapHom e.symm.toSymRackHom).comp (mapHom e.toSymRackHom) =
          MonoidHom.id (AssociatedGroup R₁) := by ext x; simp
      exact DFunLike.congr_fun h w
    right_inv := fun w ↦ by
      have h : (mapHom e.toSymRackHom).comp (mapHom e.symm.toSymRackHom) =
          MonoidHom.id (AssociatedGroup R₂) := by ext x; simp
      exact DFunLike.congr_fun h w }

/-- Underlying `MonoidHom` of `SymRack.AssociatedGroup.mapEquiv e`. -/
@[simp] theorem toMonoidHom_mapEquiv (e : SymRackEquiv R₁ R₂) :
    (mapEquiv e : AssociatedGroup R₁ →* AssociatedGroup R₂) = mapHom e.toSymRackHom := rfl

/-- Evaluation of `SymRack.AssociatedGroup.mapEquiv e` as `mapHom e.toSymRackHom`. -/
@[simp, grind =] theorem mapEquiv_apply (e : SymRackEquiv R₁ R₂) (w : AssociatedGroup R₁) :
    mapEquiv e w = mapHom e.toSymRackHom w := rfl

/-- Evaluation of `(SymRack.AssociatedGroup.mapEquiv e).symm`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (e : SymRackEquiv R₁ R₂) (w : AssociatedGroup R₂) :
    (mapEquiv e).symm w = mapHom e.symm.toSymRackHom w := rfl

/-- Action of `SymRack.AssociatedGroup.mapEquiv e` on a generator `of x`. -/
theorem mapEquiv_of (e : SymRackEquiv R₁ R₂) (x : R₁) : mapEquiv e (of x) = of (e x) := by simp

/-- Compatibility of `SymRack.AssociatedGroup.mapEquiv` with `SymRackEquiv.symm`. -/
theorem mapEquiv_symm (e : SymRackEquiv R₁ R₂) : (mapEquiv e).symm = mapEquiv e.symm := rfl

/-- `SymRack.AssociatedGroup.mapEquiv` preserves `SymRackEquiv.refl R₁`. -/
@[simp] theorem mapEquiv_refl :
    mapEquiv (SymRackEquiv.refl R₁) = MulEquiv.refl (AssociatedGroup R₁) := by ext w; simp

/-- Compatibility of `SymRack.AssociatedGroup.mapEquiv` with `SymRackEquiv.trans`. -/
theorem mapEquiv_trans (e₁ : SymRackEquiv R₁ R₂) (e₂ : SymRackEquiv R₂ R₃) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by ext w; simp

end Functoriality

/-! ### Canonical Parity Augmentation and Nontriviality -/

section ParityAugmentation
variable {R : Type*} [SymmetricRack R]

variable (R) in
/-- Canonical mod-2 parity augmentation `AssociatedGroup R →* Multiplicative (ZMod 2)` sending
every generator `of x` to `Multiplicative.ofAdd 1`. -/
def parityAug : AssociatedGroup R →* Multiplicative (ZMod 2) :=
  lift (fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)) (fun _ _ ↦ by simp) (fun _ ↦ by decide)

/-- Evaluation of `SymRack.AssociatedGroup.parityAug R` on a generator `of x`. -/
@[simp, grind =] theorem parityAug_of (x : R) :
    parityAug R (of x) = Multiplicative.ofAdd (1 : ZMod 2) := lift_of _ _ _ x

/-- Every generator `of x` is nontrivial in `SymRack.AssociatedGroup R`. -/
theorem of_ne_one (x : R) : (of x : AssociatedGroup R) ≠ 1 := by
  intro h
  have haug : parityAug R (of x) = 1 := by rw [h, map_one]
  rw [parityAug_of] at haug
  exact absurd haug (by decide)

/-- Whenever `R` is nonempty, `SymRack.AssociatedGroup R` is nontrivial. -/
instance instNontrivial [Nonempty R] : Nontrivial (AssociatedGroup R) := by
  obtain ⟨x⟩ := ‹Nonempty R›
  exact ⟨⟨of x, 1, of_ne_one x⟩⟩

/-- When `R` is empty, `SymRack.AssociatedGroup R` is a subsingleton. -/
instance instSubsingletonOfIsEmpty [IsEmpty R] : Subsingleton (AssociatedGroup R) := by
  have hid : MonoidHom.id (AssociatedGroup R) = (1 : AssociatedGroup R →* AssociatedGroup R) := by
    ext x; exact IsEmpty.elim ‹IsEmpty R› x
  exact ⟨fun u v ↦ (DFunLike.congr_fun hid u).trans (DFunLike.congr_fun hid v).symm⟩

variable (R) in
/-- `SymRack.AssociatedGroup R` is nontrivial if and only if `R` is nonempty. -/
theorem nontrivial_iff : Nontrivial (AssociatedGroup R) ↔ Nonempty R := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hne
  have : IsEmpty R := not_nonempty_iff.mp hne
  exact not_subsingleton (AssociatedGroup R) inferInstance

end ParityAugmentation
end AssociatedGroup

/-! ### Left Translations, Automorphism Action, and Right `AssociatedGroup` Action -/

section Action
variable {R : Type*} [SymmetricRack R]

/-- Left translation `z ↦ y ◃ z` on `R` bundled as a symmetric rack automorphism
`SymRackEquiv R R`. -/
def leftTranslation (y : R) : SymRackEquiv R R where
  toFun z := y ◃ z
  invFun z := y ◃⁻¹ z
  left_inv := Rack.left_inv y
  right_inv := Rack.right_inv y
  map_act' := Shelf.self_distrib
  map_symm' z := (SymmetricRack.symm_act z y).symm

/-- Definitional unfolding of `SymRack.leftTranslation`. -/
theorem leftTranslation_def (y : R) :
    leftTranslation y =
      { toFun := fun z ↦ y ◃ z
        invFun := fun z ↦ y ◃⁻¹ z
        left_inv := Rack.left_inv y
        right_inv := Rack.right_inv y
        map_act' := Shelf.self_distrib
        map_symm' := fun z ↦ (SymmetricRack.symm_act z y).symm } := rfl

/-- Evaluation of `SymRack.leftTranslation y` at `x : R`. -/
@[simp, grind =] theorem leftTranslation_apply (y x : R) : leftTranslation y x = y ◃ x := rfl

/-- Evaluation of `(SymRack.leftTranslation y).symm` at `x : R`. -/
@[simp, grind =] theorem leftTranslation_symm_apply (y x : R) :
    (leftTranslation y).symm x = y ◃⁻¹ x := rfl

/-- Evaluation of `(SymRack.leftTranslation y)⁻¹` at `x : R`. -/
theorem leftTranslation_inv_apply (y x : R) : (leftTranslation y)⁻¹ x = y ◃⁻¹ x := rfl

/-- Underlying `ShelfEquiv` of `SymRack.leftTranslation y` coincides with `Rack.innerAut y`. -/
@[simp] theorem toShelfEquiv_leftTranslation (y : R) :
    (leftTranslation y).toShelfEquiv = Rack.innerAut y := by ext x; simp

/-- Conjugating `leftTranslation x` by any `α : SymRackEquiv R R` gives `leftTranslation (α x)`. -/
theorem conj_leftTranslation (α : SymRackEquiv R R) (x : R) :
    α * leftTranslation x * α⁻¹ = leftTranslation (α x) := by ext z; simp

/-- `SymRack.leftTranslation` sends `SymmetricRack.symm x` to `(leftTranslation x)⁻¹`. -/
@[simp, grind =] theorem leftTranslation_symm (x : R) :
    leftTranslation (SymmetricRack.symm x) = (leftTranslation x)⁻¹ := by ext z; simp

/-- Self-distributivity in `SymRackEquiv R R`:
`leftTranslation (y ◃ x) = leftTranslation y * leftTranslation x * (leftTranslation y)⁻¹`. -/
@[simp, grind =] theorem leftTranslation_act (x y : R) :
    leftTranslation (y ◃ x) =
      leftTranslation y * leftTranslation x * (leftTranslation y)⁻¹ :=
  (conj_leftTranslation (leftTranslation y) x).symm

/-- Inverse-action conjugation formula for `SymRack.leftTranslation`:
`leftTranslation (y ◃⁻¹ x) = (leftTranslation y)⁻¹ * leftTranslation x * leftTranslation y`. -/
@[simp, grind =] theorem leftTranslation_invAct (x y : R) :
    leftTranslation (y ◃⁻¹ x) =
      (leftTranslation y)⁻¹ * leftTranslation x * leftTranslation y := by
  rw [← SymmetricRack.symm_act_eq_invAct, leftTranslation_act, leftTranslation_symm, inv_inv]

namespace AssociatedGroup

variable (R) in
/-- Canonical group homomorphism `AssociatedGroup R →* (SymRackEquiv R R)ᵐᵒᵖ` sending
`of y ↦ MulOpposite.op (SymRack.leftTranslation y)`. -/
def toAutOp : AssociatedGroup R →* (SymRackEquiv R R)ᵐᵒᵖ :=
  lift (fun y ↦ MulOpposite.op (leftTranslation y))
    (fun x y ↦ by
      rw [leftTranslation_act]
      simp only [← MulOpposite.op_inv, ← MulOpposite.op_mul, mul_assoc])
    (fun x ↦ by rw [leftTranslation_symm, MulOpposite.op_inv])

variable (R) in
/-- Definitional unfolding of `SymRack.AssociatedGroup.toAutOp`. -/
theorem toAutOp_def :
    toAutOp R = lift (fun y ↦ MulOpposite.op (leftTranslation y))
      (fun x y ↦ by
        rw [leftTranslation_act]
        simp only [← MulOpposite.op_inv, ← MulOpposite.op_mul, mul_assoc])
      (fun x ↦ by rw [leftTranslation_symm, MulOpposite.op_inv]) := rfl

/-- Evaluation of `SymRack.AssociatedGroup.toAutOp R` on a generator `of y`. -/
@[simp, grind =] theorem toAutOp_of (y : R) :
    toAutOp R (of y) = MulOpposite.op (leftTranslation y) := lift_of _ _ _ y

/-- Canonical right action of `SymRack.AssociatedGroup R` on `R` as a `MulAction` of
`(AssociatedGroup R)ᵐᵒᵖ` via `toAutOp`. -/
instance instMulActionOp : MulAction (AssociatedGroup R)ᵐᵒᵖ R where
  smul g x := (toAutOp R g.unop).unop x
  one_smul x := by
    change (toAutOp R (1 : (AssociatedGroup R)ᵐᵒᵖ).unop).unop x = x
    simp
  mul_smul g₁ g₂ x := by
    change (toAutOp R (g₁ * g₂).unop).unop x =
      (toAutOp R g₁.unop).unop ((toAutOp R g₂.unop).unop x)
    rw [MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul, SymRackEquiv.mul_apply]

/-- Definitional formula for the canonical action of `g : (AssociatedGroup R)ᵐᵒᵖ` on `x : R`. -/
theorem smul_def (g : (AssociatedGroup R)ᵐᵒᵖ) (x : R) : g • x = (toAutOp R g.unop).unop x := rfl

/-- Definitional formula for `MulOpposite.op g • x`. -/
theorem op_smul_def (g : AssociatedGroup R) (x : R) :
    MulOpposite.op g • x = (toAutOp R g).unop x := rfl

/-- Action of a generator `MulOpposite.op (of y)` on `x : R` equals `y ◃ x`. -/
@[simp, grind =] theorem op_of_smul (y x : R) : MulOpposite.op (of y) • x = y ◃ x := by
  rw [op_smul_def, toAutOp_of, MulOpposite.unop_op, leftTranslation_apply]

/-- Action of an inverse generator `(MulOpposite.op (of y))⁻¹` on `x : R` equals `y ◃⁻¹ x`. -/
@[simp, grind =] theorem inv_op_of_smul (y x : R) : (MulOpposite.op (of y))⁻¹ • x = y ◃⁻¹ x := by
  rw [← MulOpposite.op_inv, ← of_symm, op_of_smul, SymmetricRack.symm_act_eq_invAct]

/-- Action of `MulOpposite.op (of y)⁻¹` on `x : R` equals `y ◃⁻¹ x`. -/
theorem op_inv_of_smul (y x : R) : MulOpposite.op (of y)⁻¹ • x = y ◃⁻¹ x := by simp

/-- Every element of `(AssociatedGroup R)ᵐᵒᵖ` preserves `◃`. -/
@[simp, grind =] theorem smul_act (g : (AssociatedGroup R)ᵐᵒᵖ) (a b : R) :
    g • (a ◃ b) = (g • a) ◃ (g • b) := ((toAutOp R g.unop).unop).map_act a b

/-- Every element of `(AssociatedGroup R)ᵐᵒᵖ` preserves `◃⁻¹`. -/
@[simp, grind =] theorem smul_invAct (g : (AssociatedGroup R)ᵐᵒᵖ) (a b : R) :
    g • (a ◃⁻¹ b) = (g • a) ◃⁻¹ (g • b) := ((toAutOp R g.unop).unop).map_invAct a b

/-- Every element of `(AssociatedGroup R)ᵐᵒᵖ` commutes with `SymmetricRack.symm`. -/
@[simp, grind =] theorem smul_symm (g : (AssociatedGroup R)ᵐᵒᵖ) (x : R) :
    g • SymmetricRack.symm x = SymmetricRack.symm (g • x) := ((toAutOp R g.unop).unop).map_symm x

/-- Conjugating a generator `of x` by `w : AssociatedGroup R` yields
`w⁻¹ * of x * w = of (MulOpposite.op w • x)`. -/
theorem conj_of (w : AssociatedGroup R) (x : R) :
    w⁻¹ * of x * w = of (MulOpposite.op w • x) := by
  revert x
  induction w with
  | one => intro x; simp
  | of y => intro x; simp
  | mul u v ihu ihv =>
    intro x
    calc
      (u * v)⁻¹ * of x * (u * v) = v⁻¹ * (u⁻¹ * of x * u) * v := by
        rw [mul_inv_rev]; simp only [mul_assoc]
      _ = v⁻¹ * of (MulOpposite.op u • x) * v := by rw [ihu]
      _ = of (MulOpposite.op v • (MulOpposite.op u • x)) := ihv _
      _ = of ((MulOpposite.op v * MulOpposite.op u) • x) := by rw [mul_smul]
      _ = of (MulOpposite.op (u * v) • x) := by rw [MulOpposite.op_mul]

/-- Orbits of `MulAction (AssociatedGroup R)ᵐᵒᵖ R` are closed under `y ◃ ·`. -/
theorem act_mem_orbit {x z : R} (y : R) (hz : z ∈ MulAction.orbit (AssociatedGroup R)ᵐᵒᵖ x) :
    y ◃ z ∈ MulAction.orbit (AssociatedGroup R)ᵐᵒᵖ x := by
  obtain ⟨g, rfl⟩ := hz
  refine ⟨MulOpposite.op (of y) * g, ?_⟩
  change (MulOpposite.op (of y) * g) • x = y ◃ g • x
  rw [mul_smul, op_of_smul]

/-- Orbits of `MulAction (AssociatedGroup R)ᵐᵒᵖ R` are closed under `y ◃⁻¹ ·`. -/
theorem invAct_mem_orbit {x z : R} (y : R) (hz : z ∈ MulAction.orbit (AssociatedGroup R)ᵐᵒᵖ x) :
    y ◃⁻¹ z ∈ MulAction.orbit (AssociatedGroup R)ᵐᵒᵖ x := by
  obtain ⟨g, rfl⟩ := hz
  refine ⟨(MulOpposite.op (of y))⁻¹ * g, ?_⟩
  change ((MulOpposite.op (of y))⁻¹ * g) • x = y ◃⁻¹ g • x
  rw [mul_smul, inv_op_of_smul]

/-- For every `x y : R`, `y ◃ x` lies in the `(AssociatedGroup R)ᵐᵒᵖ`-orbit of `x`. -/
theorem act_self_mem_orbit (y x : R) : y ◃ x ∈ MulAction.orbit (AssociatedGroup R)ᵐᵒᵖ x :=
  act_mem_orbit y (MulAction.mem_orbit_self x)

/-- For every `x y : R`, `y ◃⁻¹ x` lies in the `(AssociatedGroup R)ᵐᵒᵖ`-orbit of `x`. -/
theorem invAct_self_mem_orbit (y x : R) :
    y ◃⁻¹ x ∈ MulAction.orbit (AssociatedGroup R)ᵐᵒᵖ x :=
  invAct_mem_orbit y (MulAction.mem_orbit_self x)

/-- Elements in the same `(AssociatedGroup R)ᵐᵒᵖ`-orbit map to conjugate generators. -/
theorem isConj_of_mem_orbit {x y : R} (h : y ∈ MulAction.orbit (AssociatedGroup R)ᵐᵒᵖ x) :
    IsConj (of x) (of y) := by
  obtain ⟨g, rfl⟩ := h
  refine isConj_iff.mpr ⟨g.unop⁻¹, ?_⟩
  simpa only [MulOpposite.op_unop, inv_inv] using conj_of g.unop x

/-- The good involution `SymmetricRack.symm` sends `(AssociatedGroup R)ᵐᵒᵖ`-orbits to orbits. -/
theorem symm_mem_orbit_symm_iff {x y : R} :
    SymmetricRack.symm y ∈ MulAction.orbit (AssociatedGroup R)ᵐᵒᵖ (SymmetricRack.symm x) ↔
      y ∈ MulAction.orbit (AssociatedGroup R)ᵐᵒᵖ x := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, SymmetricRack.symm_injective ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩⟩
  · simpa only [smul_symm] using hg
  · simp only [smul_symm]; exact congrArg SymmetricRack.symm hg

/-- On any trivial symmetric rack (`Shelf.IsTrivial R`), `(AssociatedGroup R)ᵐᵒᵖ` acts trivially.
-/
theorem smul_eq_self_of_isTrivial (hR : Shelf.IsTrivial R)
    (g : (AssociatedGroup R)ᵐᵒᵖ) (x : R) : g • x = x := by
  obtain ⟨w⟩ := g
  change (toAutOp R w).unop x = x
  have htriv : toAutOp R = 1 := by
    ext y
    apply MulOpposite.unop_injective
    ext z
    change leftTranslation y z = (1 : SymRackEquiv R R) z
    simp only [leftTranslation_apply, hR y z, SymRackEquiv.one_apply]
  rw [htriv, MonoidHom.one_apply, MulOpposite.unop_one, SymRackEquiv.one_apply]

/-- On any trivial symmetric rack, `y` lies in the `(AssociatedGroup R)ᵐᵒᵖ`-orbit of `x` iff
`y = x`. -/
theorem mem_orbit_iff_of_isTrivial (hR : Shelf.IsTrivial R) {x y : R} :
    y ∈ MulAction.orbit (AssociatedGroup R)ᵐᵒᵖ x ↔ y = x := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, ?_⟩
  · change g • x = y at hg; rw [smul_eq_self_of_isTrivial hR] at hg; exact hg.symm
  · rintro rfl; exact MulAction.mem_orbit_self _

/-- On `Quandle.SymQuandle.TrivialSwapBool`, the `(AssociatedGroup _)ᵐᵒᵖ`-orbit of `.ofVal false`
does not contain `SymmetricRack.symm (.ofVal false)`. -/
theorem not_mem_orbit_symm_trivialSwapBool :
    SymmetricRack.symm (SymQuandle.TrivialWith.ofVal false : SymQuandle.TrivialSwapBool) ∉
      MulAction.orbit (AssociatedGroup SymQuandle.TrivialSwapBool)ᵐᵒᵖ (.ofVal false) := by
  rw [mem_orbit_iff_of_isTrivial SymQuandle.trivialSwapBool_isTrivial]
  exact SymQuandle.trivialSwapBool_symm_ne _

end AssociatedGroup
end Action

/-! ### Standard Examples and Non-Abelianity Witness -/

namespace AssociatedGroup

/-- Explicit group isomorphism
`Quandle.SymRack.AssociatedGroup Quandle.SymQuandle.TrivialSwapBool ≃* Multiplicative ℤ` sending
`of (.ofVal false) ↦ Multiplicative.ofAdd 1` and `of (.ofVal true) ↦ Multiplicative.ofAdd (-1)`.
-/
def trivialSwapBoolEquivInt : AssociatedGroup SymQuandle.TrivialSwapBool ≃* Multiplicative ℤ :=
  let fwd : AssociatedGroup SymQuandle.TrivialSwapBool →* Multiplicative ℤ :=
    lift (fun x ↦ if x.val then Multiplicative.ofAdd (-1 : ℤ) else Multiplicative.ofAdd (1 : ℤ))
      (fun x y ↦ by
        simp only [SymQuandle.TrivialWith.act_eq]; rw [mul_right_comm, inv_mul_cancel, one_mul])
      (fun x ↦ by cases hx : x.val <;> simp [hx, ofAdd_neg])
  let inv : Multiplicative ℤ →* AssociatedGroup SymQuandle.TrivialSwapBool :=
    { toFun := fun m ↦ of (.ofVal false : SymQuandle.TrivialSwapBool) ^ m.toAdd
      map_one' := by simp
      map_mul' := fun m₁ m₂ ↦ zpow_add _ m₁.toAdd m₂.toAdd }
  { fwd with
    invFun := inv
    left_inv := fun w ↦ by
      have h : inv.comp fwd = MonoidHom.id (AssociatedGroup SymQuandle.TrivialSwapBool) := by
        ext x
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, inv, lift_of]
        cases hx : x.val
        · have hxf : x = .ofVal false := SymQuandle.TrivialWith.ext hx; simp [hxf]
        · have hxt : x = SymmetricRack.symm (.ofVal false) :=
            SymQuandle.TrivialWith.ext (by simp [hx])
          rw [hxt, of_symm]; simp [ofAdd_neg]
      exact DFunLike.congr_fun h w
    right_inv := fun m ↦ by
      apply Multiplicative.toAdd.injective
      change (fwd (of (.ofVal false : SymQuandle.TrivialSwapBool) ^ m.toAdd)).toAdd = m.toAdd
      have hff : fwd (of (.ofVal false : SymQuandle.TrivialSwapBool)) =
          Multiplicative.ofAdd (1 : ℤ) :=
        lift_of _ _ _ (.ofVal false : SymQuandle.TrivialSwapBool)
      rw [map_zpow, hff, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_id, mul_one] }

/-- Evaluation of `trivialSwapBoolEquivInt` on `of x`. -/
theorem trivialSwapBoolEquivInt_of (x : SymQuandle.TrivialSwapBool) :
    trivialSwapBoolEquivInt (of x) =
      if x.val then Multiplicative.ofAdd (-1 : ℤ) else Multiplicative.ofAdd (1 : ℤ) := by
  change lift
      (fun y : SymQuandle.TrivialSwapBool ↦
        if y.val then Multiplicative.ofAdd (-1 : ℤ) else Multiplicative.ofAdd (1 : ℤ))
      (fun y z ↦ by
        simp only [SymQuandle.TrivialWith.act_eq]; rw [mul_right_comm, inv_mul_cancel, one_mul])
      (fun y ↦ by cases hy : y.val <;> simp [hy, ofAdd_neg]) (of x) = _
  exact lift_of _ _ _ x

/-- Evaluation of `trivialSwapBoolEquivInt` on `of (.ofVal false)`. -/
@[simp, grind =] theorem trivialSwapBoolEquivInt_of_false :
    trivialSwapBoolEquivInt (of (.ofVal false : SymQuandle.TrivialSwapBool)) =
      Multiplicative.ofAdd (1 : ℤ) := trivialSwapBoolEquivInt_of (.ofVal false)

/-- Evaluation of `trivialSwapBoolEquivInt` on `of (.ofVal true)`. -/
@[simp, grind =] theorem trivialSwapBoolEquivInt_of_true :
    trivialSwapBoolEquivInt (of (.ofVal true : SymQuandle.TrivialSwapBool)) =
      Multiplicative.ofAdd (-1 : ℤ) := trivialSwapBoolEquivInt_of (.ofVal true)

/-- Evaluation of `trivialSwapBoolEquivInt.symm` on `Multiplicative.ofAdd k`. -/
@[simp, grind =] theorem trivialSwapBoolEquivInt_symm_ofAdd (k : ℤ) :
    trivialSwapBoolEquivInt.symm (Multiplicative.ofAdd k) =
      of (.ofVal false : SymQuandle.TrivialSwapBool) ^ k := rfl

/-- Canonical group homomorphism `AssociatedGroup (Quandle.Conj G) →* Gᵐᵒᵖ` sending each
generator `of x` to `MulOpposite.op (x : G)`. -/
def conjToGroupOp (G : Type*) [Group G] : AssociatedGroup (Conj G) →* Gᵐᵒᵖ :=
  lift (fun x : Conj G ↦ MulOpposite.op (x : G))
    (fun x y ↦ by
      rw [conj_act_eq_conj, MulOpposite.op_mul, MulOpposite.op_mul, MulOpposite.op_inv,
        mul_assoc])
    (fun x ↦ by rw [conj_symm_eq, MulOpposite.op_inv])

/-- Definitional unfolding of `SymRack.AssociatedGroup.conjToGroupOp`. -/
theorem conjToGroupOp_def (G : Type*) [Group G] :
    conjToGroupOp G = lift (fun x : Conj G ↦ MulOpposite.op (x : G))
      (fun x y ↦ by
        rw [conj_act_eq_conj, MulOpposite.op_mul, MulOpposite.op_mul, MulOpposite.op_inv,
          mul_assoc])
      (fun x ↦ by rw [conj_symm_eq, MulOpposite.op_inv]) := rfl

/-- Evaluation of `SymRack.AssociatedGroup.conjToGroupOp G` on a generator `of x`. -/
@[simp, grind =] theorem conjToGroupOp_of (G : Type*) [Group G] (x : Conj G) :
    conjToGroupOp G (of x) = MulOpposite.op (x : G) := lift_of _ _ _ x

/-- `SymRack.AssociatedGroup.conjToGroupOp G` is surjective onto `Gᵐᵒᵖ` for every group `G`. -/
theorem surjective_conjToGroupOp (G : Type*) [Group G] : Function.Surjective (conjToGroupOp G) :=
  fun y ↦ ⟨of (y.unop : Conj G), by simp⟩

/-- In `AssociatedGroup (Quandle.Conj (Equiv.Perm (Fin 3)))`, the generators corresponding to the
transpositions `Equiv.swap 0 1` and `Equiv.swap 1 2` do not commute. -/
theorem exists_noncomm_conj_perm_fin3 :
    ∃ g h : AssociatedGroup (Conj (Equiv.Perm (Fin 3))), g * h ≠ h * g := by
  refine ⟨of (Equiv.swap (0 : Fin 3) 1 : Conj (Equiv.Perm (Fin 3))),
    of (Equiv.swap (1 : Fin 3) 2 : Conj (Equiv.Perm (Fin 3))), fun hcomm ↦ ?_⟩
  have hop := congrArg (fun w ↦ (conjToGroupOp (Equiv.Perm (Fin 3)) w).unop) hcomm
  simp only [map_mul, conjToGroupOp_of, MulOpposite.unop_mul, MulOpposite.unop_op] at hop
  exact absurd hop (by decide)

/-- Non-vacuity and non-abelianity witness: there exists a `[Nontrivial]` symmetric quandle `Q`
whose associated group `AssociatedGroup Q` is non-commutative. -/
theorem exists_nontrivial_associatedGroup_noncomm :
    ∃ (Q : Type) (_ : SymmetricQuandle Q) (_ : Nontrivial Q),
      ∃ g h : AssociatedGroup Q, g * h ≠ h * g :=
  ⟨Conj (Equiv.Perm (Fin 3)), inferInstance, ⟨⟨1, Equiv.swap 0 1, by decide⟩⟩,
    exists_noncomm_conj_perm_fin3⟩

/-- Contrast witness: there exist `[Nontrivial]` symmetric quandles with commutative associated
groups (`SymQuandle.TrivialSwapBool`) and non-commutative ones (`Conj (Equiv.Perm (Fin 3))`). -/
theorem exists_nontrivial_associatedGroup_comm_and_noncomm :
    (∃ (Q : Type) (_ : SymmetricQuandle Q) (_ : Nontrivial Q),
      ∀ g h : AssociatedGroup Q, g * h = h * g) ∧
    (∃ (Q : Type) (_ : SymmetricQuandle Q) (_ : Nontrivial Q),
      ∃ g h : AssociatedGroup Q, g * h ≠ h * g) :=
  ⟨⟨SymQuandle.TrivialSwapBool, inferInstance, inferInstance, fun g h ↦
    trivialSwapBoolEquivInt.injective (by rw [map_mul, map_mul, mul_comm])⟩,
   exists_nontrivial_associatedGroup_noncomm⟩

end AssociatedGroup
end SymRack

end Quandle

end
