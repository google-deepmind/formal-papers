module

public import PaperLib.Algebra.Quandle.Composition
public import PaperLib.Algebra.Quandle.Subrack

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel

/-!
# Mediality and Crans--Nelson Homomorphism Quandles

Building on `PaperLib.Algebra.Quandle.Basic`, `PaperLib.Algebra.Quandle.Subrack`,
`PaperLib.Algebra.Quandle.Constructions`, and `PaperLib.Algebra.Quandle.Composition`, this
module introduces the `Shelf.Medial` typeclass mixin, relates mediality to `Rack.IsAbelian` and
multiplicativity of the shelf operation `S × S →◃ S`, registers mediality across canonical shelf,
rack, and quandle constructions (including subshelves and subracks), and constructs the
Crans--Nelson homomorphism shelf/rack/quandle `S →◃ T` under pointwise action whenever `T` is
medial, together with constant embeddings and bifunctoriality.

## Main declarations
- `Shelf.Medial`, `Shelf.medial_iff`, `Rack.medial_iff_isAbelian`, `Shelf.Medial.of_isAbelian`,
  `Rack.IsAbelian.of_medial`: mediality mixin class and equivalence with `Rack.IsAbelian`.
- `Shelf.Medial.instTrivial`, `Quandle.Medial.instDihedral`, `Quandle.Medial.instAddCore`,
  `Quandle.Medial.instAlexander`, `Quandle.Medial.instAddAlexander`, `Shelf.Medial.instProd`,
  `Shelf.Medial.instPi`, `Subshelf.Medial.instSubshelf`, `Subrack.Medial.instSubrack`:
  mediality instances for trivial, dihedral, abelian core, module/additive Alexander, binary and
  indexed product, subshelf, and subrack carriers.
- `Shelf.medial_iff_act_map_act`, `Shelf.actShelfHom`, `Shelf.actShelfHom_apply`:
  characterization of mediality via preservation of `◃` by the action map `S × S → S`.
- `ShelfHom.instShelf`, `ShelfHom.instMedial`, `ShelfHom.instRack`, `ShelfHom.isAbelian`,
  `ShelfHom.instQuandle`, `ShelfHom.act_apply`, `ShelfHom.invAct_apply`,
  `Shelf.isTrivial_shelfHom_of_isTrivial`, `Rack.isInvolutory_shelfHom_of_isInvolutory`:
  Crans--Nelson homomorphism shelf, medial rack, and medial quandle structures on `S →◃ T`.
- `Quandle.constHom`, `Quandle.constHom_apply`, `Quandle.constHom_injective`,
  `Quandle.constShelfHom`, `Quandle.constShelfHom_apply`, `Quandle.constShelfHom_injective`:
  constant-homomorphism embedding `Q ↪ S →◃ Q`.
- `ShelfHom.precomp`, `ShelfHom.postcomp`, `ShelfEquiv.congrShelfHom`: contravariant and covariant
  hom-quandle functoriality and isomorphism invariance, plus `[Nontrivial]` witnesses and a
  counterexample showing sharpness of mediality on `Quandle.Conj (Equiv.Perm (Fin 3))`.

## References

* Mohamed Elhamdadi, Brandon Nunez, Mahender Singh, *Enhancements of link colorings via
  idempotents of quandle rings*, arXiv:2207.09257 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Quandles

/-! ### Mediality Mixin Class and Canonical Instances -/

namespace Shelf

/-- A shelf `S` is medial (entropic) if `(x ◃ y) ◃ (z ◃ w) = (x ◃ z) ◃ (y ◃ w)` holds for
all `x, y, z, w : S`. -/
class Medial (S : Type*) [Shelf S] : Prop where
  /-- Medial (entropic) identity `(x ◃ y) ◃ (z ◃ w) = (x ◃ z) ◃ (y ◃ w)`. -/
  medial : ∀ x y z w : S, (x ◃ y) ◃ z ◃ w = (x ◃ z) ◃ y ◃ w

/-- Characterization of `Shelf.Medial S` via the entropic identity. -/
@[simp, grind =] theorem medial_iff {S : Type*} [Shelf S] :
    Medial S ↔ ∀ x y z w : S, (x ◃ y) ◃ z ◃ w = (x ◃ z) ◃ y ◃ w :=
  ⟨fun h ↦ h.medial, fun h ↦ ⟨h⟩⟩

/-- Every `Rack.IsAbelian R` proof promotes to `Shelf.Medial R`. -/
theorem Medial.of_isAbelian {R : Type*} [Rack R] (h : Rack.IsAbelian R) : Medial R := ⟨h⟩

/-- Mediality is equivalent to preservation of `◃` by the binary action map
`p ↦ p.1 ◃ p.2` on `S × S`. -/
theorem medial_iff_act_map_act (S : Type*) [Shelf S] :
    Medial S ↔ ∀ p q : S × S, (p ◃ q).1 ◃ (p ◃ q).2 = (p.1 ◃ p.2) ◃ (q.1 ◃ q.2) := by
  rw [medial_iff]
  refine ⟨fun h p q ↦ h p.1 q.1 p.2 q.2, fun h x y z w ↦ h (x, z) (y, w)⟩

/-- On a medial shelf `S`, the binary shelf operation `S × S → S` is itself a shelf
homomorphism `S × S →◃ S`. -/
def actShelfHom (S : Type*) [Shelf S] [Medial S] : S × S →◃ S where
  toFun p := p.1 ◃ p.2
  map_act' {p q} := Medial.medial p.1 q.1 p.2 q.2

/-- Definitional unfolding of `Shelf.actShelfHom`. -/
theorem actShelfHom_def (S : Type*) [Shelf S] [Medial S] :
    ⇑(actShelfHom S) = fun p : S × S ↦ p.1 ◃ p.2 := rfl

/-- Evaluation of `Shelf.actShelfHom S` on a pair `p : S × S`. -/
@[simp, grind =] theorem actShelfHom_apply (S : Type*) [Shelf S] [Medial S] (p : S × S) :
    actShelfHom S p = p.1 ◃ p.2 := rfl

/-- `Shelf.Trivial X` is always medial. -/
instance Medial.instTrivial (X : Type*) : Medial (Trivial X) :=
  ⟨fun _ _ _ _ ↦ rfl⟩

/-- Binary Cartesian product of medial shelves is medial. -/
instance Medial.instProd {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] [Medial S₁] [Medial S₂] :
    Medial (S₁ × S₂) :=
  ⟨fun x y z w ↦ Prod.ext (Medial.medial x.1 y.1 z.1 w.1) (Medial.medial x.2 y.2 z.2 w.2)⟩

/-- Indexed direct product of medial shelves is medial. -/
instance Medial.instPi {ι : Type*} {S : ι → Type*} [∀ i, Shelf (S i)] [∀ i, Medial (S i)] :
    Medial (∀ i, S i) :=
  ⟨fun x y z w ↦ funext fun i ↦ Medial.medial (x i) (y i) (z i) (w i)⟩

/-- Mediality transfers along surjective shelf homomorphisms. -/
theorem Medial.of_surjective {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] [Medial S₁]
    (f : S₁ →◃ S₂) (hf : Function.Surjective f) : Medial S₂ := by
  refine ⟨fun a b c d ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf a; obtain ⟨y, rfl⟩ := hf b
  obtain ⟨z, rfl⟩ := hf c; obtain ⟨w, rfl⟩ := hf d
  simp only [← f.map_act, Medial.medial]

/-- Mediality is invariant under shelf equivalence. -/
theorem medial_congr {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] (e : S₁ ≃◃ S₂) :
    Medial S₁ ↔ Medial S₂ :=
  ⟨fun _ ↦ Medial.of_surjective e.toShelfHom e.surjective,
    fun _ ↦ Medial.of_surjective e.symm.toShelfHom e.symm.surjective⟩

end Shelf

namespace Rack

/-- A medial rack satisfies `Rack.IsAbelian R`. -/
theorem IsAbelian.of_medial {R : Type*} [Rack R] [Shelf.Medial R] : IsAbelian R :=
  Shelf.Medial.medial

/-- On any rack `R`, `Shelf.Medial R` coincides with `Rack.IsAbelian R`. -/
theorem medial_iff_isAbelian {R : Type*} [Rack R] :
    Shelf.Medial R ↔ IsAbelian R :=
  ⟨fun h ↦ @IsAbelian.of_medial R _ h, fun h ↦ Shelf.Medial.of_isAbelian h⟩

end Rack

namespace Quandle

/-- Every dihedral quandle `Quandle.Dihedral n` is medial. -/
instance Medial.instDihedral (n : ℕ) : Shelf.Medial (Dihedral n) :=
  Shelf.Medial.of_isAbelian (isAbelian_dihedral n)

/-- Every additive core quandle `Quandle.AddCore A` over an abelian group is medial. -/
instance Medial.instAddCore {A : Type*} [AddCommGroup A] : Shelf.Medial (AddCore A) :=
  Shelf.Medial.of_isAbelian Rack.isAbelian_addCore

/-- Every module Alexander quandle `Quandle.Alexander R M t` is medial. -/
instance Medial.instAlexander {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (t : Rˣ) :
    Shelf.Medial (Alexander R M t) :=
  Shelf.Medial.of_isAbelian (Rack.isAbelian_alexander t)

/-- Every additive Alexander quandle `Quandle.AddAlexander M φ` is medial. -/
instance Medial.instAddAlexander {M : Type*} [AddCommGroup M] (φ : AddAut M) :
    Shelf.Medial (AddAlexander M φ) :=
  Shelf.Medial.of_isAbelian (Rack.isAbelian_addAlexander φ)

end Quandle

namespace Subshelf

/-- Every subshelf `U : Subshelf S` of a medial shelf `S` is medial. -/
instance Medial.instSubshelf {S : Type*} [Shelf S] [Shelf.Medial S] (U : Subshelf S) :
    Shelf.Medial U :=
  ⟨fun x y z w ↦ Subtype.ext (Shelf.Medial.medial x.val y.val z.val w.val)⟩

end Subshelf

namespace Subrack

/-- Every subrack `U : Subrack R` of a medial rack `R` is medial. -/
instance Medial.instSubrack {R : Type*} [Rack R] [Shelf.Medial R] (U : Subrack R) :
    Shelf.Medial U :=
  ⟨fun x y z w ↦ Subtype.ext (Shelf.Medial.medial x.val y.val z.val w.val)⟩

end Subrack

/-! ### Crans--Nelson Homomorphism Shelf, Rack, and Quandle Structures -/

namespace ShelfHom

section Shelf

variable {S T : Type*} [Shelf S] [Shelf T] [Shelf.Medial T]

/-- Pointwise shelf structure on `S →◃ T` when the codomain `T` is medial (Crans--Nelson). -/
instance instShelf : Shelf (S →◃ T) where
  act f g :=
    { toFun := fun x ↦ f x ◃ g x
      map_act' := fun {x y} ↦ by rw [f.map_act, g.map_act, Shelf.Medial.medial] }
  self_distrib := DFunLike.ext _ _ fun _ ↦ Shelf.self_distrib

/-- Pointwise evaluation of `f ◃ g` in `S →◃ T`. -/
@[simp, grind =] theorem act_apply (f g : S →◃ T) (x : S) : (f ◃ g) x = f x ◃ g x := rfl

/-- The Crans--Nelson hom shelf `S →◃ T` is itself medial whenever `T` is medial. -/
instance instMedial : Shelf.Medial (S →◃ T) :=
  ⟨fun _ _ _ _ ↦ DFunLike.ext _ _ fun _ ↦ Shelf.Medial.medial _ _ _ _⟩

end Shelf

section Rack

variable {S T : Type*} [Shelf S] [Rack T] [Shelf.Medial T]

/-- Pointwise rack structure on `S →◃ T` when `T` is a medial rack. -/
instance instRack : Rack (S →◃ T) where
  invAct f g :=
    { toFun := fun x ↦ f x ◃⁻¹ g x
      map_act' := fun {x y} ↦ by
        refine (Rack.left_cancel (f (x ◃ y))).mp ?_
        rw [Rack.act_invAct_eq, f.map_act, g.map_act]
        calc g x ◃ g y = (f x ◃ (f x ◃⁻¹ g x)) ◃ (f y ◃ (f y ◃⁻¹ g y)) := by
              rw [Rack.act_invAct_eq, Rack.act_invAct_eq]
          _ = (f x ◃ f y) ◃ ((f x ◃⁻¹ g x) ◃ (f y ◃⁻¹ g y)) :=
              (Shelf.Medial.medial (f x) (f y) (f x ◃⁻¹ g x) (f y ◃⁻¹ g y)).symm }
  left_inv f g := DFunLike.ext _ _ fun x ↦ Rack.left_inv (f x) (g x)
  right_inv f g := DFunLike.ext _ _ fun x ↦ Rack.right_inv (f x) (g x)

/-- Pointwise evaluation of `f ◃⁻¹ g` in `S →◃ T`. -/
@[simp, grind =] theorem invAct_apply (f g : S →◃ T) (x : S) : (f ◃⁻¹ g) x = f x ◃⁻¹ g x := rfl

/-- The Crans--Nelson hom rack `S →◃ T` is always medial (`Rack.IsAbelian`). -/
theorem isAbelian : Rack.IsAbelian (S →◃ T) := Rack.IsAbelian.of_medial

end Rack

section Quandle

variable {S Q : Type*} [Shelf S] [Quandle Q] [Shelf.Medial Q]

/-- Pointwise quandle structure on `S →◃ Q` when `Q` is a medial quandle. -/
instance instQuandle : Quandle (S →◃ Q) where
  fix := DFunLike.ext _ _ fun _ ↦ Quandle.fix

end Quandle

end ShelfHom

namespace Shelf

/-- If `T` is a trivial medial shelf, then `S →◃ T` is a trivial shelf. -/
theorem isTrivial_shelfHom_of_isTrivial {S T : Type*} [Shelf S] [Shelf T] [Medial T]
    (hT : IsTrivial T) : IsTrivial (S →◃ T) :=
  fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ hT _ _

end Shelf

namespace Rack

/-- If `T` is an involutory medial rack, then `S →◃ T` is an involutory rack. -/
theorem isInvolutory_shelfHom_of_isInvolutory {S T : Type*} [Shelf S] [Rack T] [Shelf.Medial T]
    (hT : IsInvolutory T) : IsInvolutory (S →◃ T) :=
  fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ hT _ _

end Rack

/-! ### Constant Homomorphism Embedding and Bifunctoriality -/

namespace Quandle

section ConstHom

variable (S Q : Type*) [Shelf S] [Quandle Q]

/-- Constant map `x ↦ q` viewed as a shelf homomorphism `S →◃ Q` into a quandle `Q`. -/
def constHom (q : Q) : S →◃ Q where
  toFun _ := q
  map_act' := Quandle.fix.symm

/-- Definitional unfolding of `Quandle.constHom`. -/
theorem constHom_def (q : Q) : ⇑(constHom S Q q) = fun _ ↦ q := rfl

/-- Evaluation of `Quandle.constHom S Q q` at `x : S`. -/
@[simp, grind =] theorem constHom_apply (q : Q) (x : S) : constHom S Q q x = q := rfl

/-- `Quandle.constHom S Q` is injective whenever `S` is nonempty. -/
theorem constHom_injective [Nonempty S] : Function.Injective (constHom S Q) := by
  intro q₁ q₂ h
  obtain ⟨x⟩ := ‹Nonempty S›
  exact DFunLike.congr_fun h x

/-- For a medial quandle `Q`, `q ↦ constHom S Q q` is an injective quandle homomorphism
`Q →◃ (S →◃ Q)` whenever `[Nonempty S]`. -/
def constShelfHom [Shelf.Medial Q] : Q →◃ (S →◃ Q) where
  toFun := constHom S Q
  map_act' := DFunLike.ext _ _ fun _ ↦ rfl

/-- Definitional unfolding of `Quandle.constShelfHom`. -/
theorem constShelfHom_def [Shelf.Medial Q] :
    ⇑(constShelfHom S Q) = constHom S Q := rfl

/-- Evaluation of `Quandle.constShelfHom S Q` at `q : Q`. -/
@[simp, grind =] theorem constShelfHom_apply [Shelf.Medial Q] (q : Q) :
    constShelfHom S Q q = constHom S Q q := rfl

/-- `Quandle.constShelfHom S Q` is injective whenever `S` is nonempty. -/
theorem constShelfHom_injective [Shelf.Medial Q] [Nonempty S] :
    Function.Injective (constShelfHom S Q) :=
  constHom_injective S Q

end ConstHom

end Quandle

namespace ShelfHom

section Functoriality

variable {S₁ S₂ S₃ T T₁ T₂ T₃ : Type*}
  [Shelf S₁] [Shelf S₂] [Shelf S₃]
  [Shelf T] [Shelf.Medial T]
  [Shelf T₁] [Shelf.Medial T₁]
  [Shelf T₂] [Shelf.Medial T₂]
  [Shelf T₃] [Shelf.Medial T₃]

/-- Precomposition along `φ : S₁ →◃ S₂` as a shelf homomorphism `(S₂ →◃ T) →◃ (S₁ →◃ T)`. -/
def precomp (φ : S₁ →◃ S₂) : (S₂ →◃ T) →◃ (S₁ →◃ T) where
  toFun f := f.comp φ
  map_act' := DFunLike.ext _ _ fun _ ↦ rfl

/-- Definitional unfolding of `ShelfHom.precomp`. -/
theorem precomp_def (φ : S₁ →◃ S₂) : ⇑(precomp (T := T) φ) = fun f ↦ f.comp φ := rfl

/-- Evaluation of `ShelfHom.precomp φ f`. -/
@[simp, grind =] theorem precomp_apply (φ : S₁ →◃ S₂) (f : S₂ →◃ T) :
    precomp φ f = f.comp φ := rfl

/-- `ShelfHom.precomp` sends `ShelfHom.id S₁` to `ShelfHom.id (S₁ →◃ T)`. -/
@[simp] theorem precomp_id :
    precomp (T := T) (ShelfHom.id S₁) = ShelfHom.id (S₁ →◃ T) := by
  ext f x; rfl

/-- Contravariant composition law for `ShelfHom.precomp`. -/
theorem precomp_comp (ψ : S₂ →◃ S₃) (φ : S₁ →◃ S₂) :
    precomp (T := T) (ψ.comp φ) = (precomp φ).comp (precomp ψ) := by
  ext f x; rfl

/-- Postcomposition along `ψ : T₁ →◃ T₂` as a shelf homomorphism `(S →◃ T₁) →◃ (S →◃ T₂)`. -/
def postcomp (S : Type*) [Shelf S] (ψ : T₁ →◃ T₂) : (S →◃ T₁) →◃ (S →◃ T₂) where
  toFun f := ψ.comp f
  map_act' := DFunLike.ext _ _ fun _ ↦ ψ.map_act

/-- Definitional unfolding of `ShelfHom.postcomp`. -/
theorem postcomp_def (S : Type*) [Shelf S] (ψ : T₁ →◃ T₂) :
    ⇑(postcomp S ψ) = fun f ↦ ψ.comp f := rfl

/-- Evaluation of `ShelfHom.postcomp S ψ f`. -/
@[simp, grind =] theorem postcomp_apply (S : Type*) [Shelf S] (ψ : T₁ →◃ T₂) (f : S →◃ T₁) :
    postcomp S ψ f = ψ.comp f := rfl

/-- `ShelfHom.postcomp` sends `ShelfHom.id T₁` to `ShelfHom.id (S →◃ T₁)`. -/
@[simp] theorem postcomp_id (S : Type*) [Shelf S] :
    postcomp S (ShelfHom.id T₁) = ShelfHom.id (S →◃ T₁) := by
  ext f x; rfl

/-- Covariant composition law for `ShelfHom.postcomp`. -/
theorem postcomp_comp (S : Type*) [Shelf S] (χ : T₂ →◃ T₃) (ψ : T₁ →◃ T₂) :
    postcomp S (χ.comp ψ) = (postcomp S χ).comp (postcomp S ψ) := by
  ext f x; rfl

/-- Precomposition and postcomposition commute as endomorphisms on hom-shelves. -/
theorem postcomp_comp_precomp (φ : S₁ →◃ S₂) (ψ : T₁ →◃ T₂) :
    (postcomp S₁ ψ).comp (precomp φ) = (precomp φ).comp (postcomp S₂ ψ) := by
  ext f x; rfl

end Functoriality

end ShelfHom

namespace ShelfEquiv

variable {S₁ S₂ S₃ T₁ T₂ T₃ : Type*}
  [Shelf S₁] [Shelf S₂] [Shelf S₃]
  [Shelf T₁] [Shelf.Medial T₁]
  [Shelf T₂] [Shelf.Medial T₂]
  [Shelf T₃] [Shelf.Medial T₃]

/-- Bifunctorial shelf equivalence `(S₁ →◃ T₁) ≃◃ (S₂ →◃ T₂)` induced by
`e₁ : S₁ ≃◃ S₂` and `e₂ : T₁ ≃◃ T₂`. -/
def congrShelfHom (e₁ : S₁ ≃◃ S₂) (e₂ : T₁ ≃◃ T₂) : (S₁ →◃ T₁) ≃◃ (S₂ →◃ T₂) where
  toFun f := e₂.toShelfHom.comp (f.comp e₁.symm.toShelfHom)
  invFun g := e₂.symm.toShelfHom.comp (g.comp e₁.toShelfHom)
  left_inv f := DFunLike.ext _ _ fun x ↦ by simp
  right_inv g := DFunLike.ext _ _ fun y ↦ by simp
  map_act' {f g} := DFunLike.ext _ _ fun y ↦ by simp

/-- Evaluation of `ShelfEquiv.congrShelfHom e₁ e₂ f` at `y : S₂`. -/
@[simp, grind =] theorem congrShelfHom_apply (e₁ : S₁ ≃◃ S₂) (e₂ : T₁ ≃◃ T₂)
    (f : S₁ →◃ T₁) (y : S₂) : congrShelfHom e₁ e₂ f y = e₂ (f (e₁.symm y)) := rfl

/-- Evaluation of `(ShelfEquiv.congrShelfHom e₁ e₂).symm g` at `x : S₁`. -/
@[simp, grind =] theorem congrShelfHom_symm_apply (e₁ : S₁ ≃◃ S₂) (e₂ : T₁ ≃◃ T₂)
    (g : S₂ →◃ T₂) (x : S₁) : (congrShelfHom e₁ e₂).symm g x = e₂.symm (g (e₁ x)) := rfl

/-- `ShelfEquiv.congrShelfHom` preserves identity equivalences. -/
@[simp] theorem congrShelfHom_refl :
    congrShelfHom (ShelfEquiv.refl S₁) (ShelfEquiv.refl T₁) =
      ShelfEquiv.refl (S₁ →◃ T₁) := by
  ext f x; rfl

/-- `ShelfEquiv.congrShelfHom` commutes with `ShelfEquiv.symm`. -/
@[simp] theorem congrShelfHom_symm (e₁ : S₁ ≃◃ S₂) (e₂ : T₁ ≃◃ T₂) :
    (congrShelfHom e₁ e₂).symm = congrShelfHom e₁.symm e₂.symm := rfl

/-- Composition law for `ShelfEquiv.congrShelfHom`. -/
theorem congrShelfHom_trans (e₁ : S₁ ≃◃ S₂) (e₁' : S₂ ≃◃ S₃)
    (e₂ : T₁ ≃◃ T₂) (e₂' : T₂ ≃◃ T₃) :
    congrShelfHom (e₁.trans e₁') (e₂.trans e₂') =
      (congrShelfHom e₁ e₂).trans (congrShelfHom e₁' e₂') := by
  ext f x; rfl

end ShelfEquiv

/-! ### Nontrivial Witnesses and Sharpness Counterexample for Mediality -/

namespace Quandle

/-- On the non-medial conjugation quandle `Quandle.Conj (Equiv.Perm (Fin 3))`, the pointwise
action `x ↦ f x ◃ g x` of `f = ShelfHom.id _` and the constant homomorphism at `swap 1 2` fails
to preserve `◃`, witnessing that `Shelf.Medial` is sharp for `ShelfHom.instShelf`. -/
theorem not_act_preserved_conj_perm_fin3 :
    let Q := Conj (Equiv.Perm (Fin 3))
    let f : Q →◃ Q := ShelfHom.id Q
    let g : Q →◃ Q := constHom Q Q (Equiv.swap (1 : Fin 3) 2)
    let x : Q := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
    let y : Q := Equiv.swap (0 : Fin 3) 1
    (f (x ◃ y) ◃ g (x ◃ y)) ≠ (f x ◃ g x) ◃ (f y ◃ g y) := by
  intro Q f g x y h
  simp only [f, g, ShelfHom.id_apply, constHom_apply, conj_act_eq_conj] at h
  exact absurd h (by decide)

end Quandle

namespace ShelfHom

/-- `Quandle.Dihedral 3 →◃ Quandle.Dihedral 3` is a nontrivial medial quandle (containing
distinct constant homomorphisms). -/
instance instNontrivialDihedralThreeHom :
    Nontrivial (Quandle.Dihedral 3 →◃ Quandle.Dihedral 3) :=
  ⟨⟨Quandle.constHom _ _ (Quandle.Dihedral.ofZMod 0),
    Quandle.constHom _ _ (Quandle.Dihedral.ofZMod 1),
    fun h ↦ absurd (congrArg Quandle.Dihedral.toZMod
      (DFunLike.congr_fun h (Quandle.Dihedral.ofZMod 0))) (by decide)⟩⟩

/-- Nontrivial positive and negative witnesses for Crans--Nelson hom quandles and mediality:
`Dihedral 3 →◃ Dihedral 3` is a nontrivial medial quandle, whereas on the non-medial
conjugation quandle `Conj (Equiv.Perm (Fin 3))` the pointwise product of two homomorphisms fails
to preserve `◃`. -/
theorem exists_nontrivial_homQuandle_and_counterexample :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q),
      Shelf.Medial Q ∧ Rack.IsAbelian Q) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q) (f g : Q →◃ Q) (x y : Q),
      f (x ◃ y) ◃ g (x ◃ y) ≠ (f x ◃ g x) ◃ (f y ◃ g y)) :=
  ⟨⟨Quandle.Dihedral 3 →◃ Quandle.Dihedral 3, inferInstance, inferInstance,
      inferInstance, ShelfHom.isAbelian⟩,
   ⟨Quandle.Conj (Equiv.Perm (Fin 3)), inferInstance, inferInstance,
      ShelfHom.id _, Quandle.constHom _ _ (Equiv.swap (1 : Fin 3) 2),
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 1,
      Quandle.not_act_preserved_conj_perm_fin3⟩⟩

end ShelfHom

end
