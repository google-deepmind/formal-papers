module

public import PaperLib.Algebra.Quandle.QuandleRing.Basic

import Mathlib.GroupTheory.Perm.Fin

/-!
# Right-Action Shelves, Racks, and Quandles

Right-action shelves, racks, and quandles $(x, y) \mapsto x \triangleright y$ per Bardakov--Singh
and quandle-ring conventions.

## Main definitions
- `PaperLib.Quandle.RightShelf`, `PaperLib.Quandle.RightRack`, `PaperLib.Quandle.RightQuandle`,
  `PaperLib.Quandle.RightShelfHom` (`→▹`), `PaperLib.Quandle.RightShelfEquiv` (`≃▹`),
  `PaperLib.Quandle.RightRack.actEquiv`, `PaperLib.Quandle.RightShelfEquiv.stabilizer`,
  `PaperLib.Quandle.RightShelfHom.fst`, `PaperLib.Quandle.RightShelfHom.snd`,
  `PaperLib.Quandle.RightShelfHom.prod`, `PaperLib.Quandle.RightShelfHom.piEval`,
  `PaperLib.Quandle.RightShelfHom.pi`, `PaperLib.Quandle.RightRack.innerAut`,
  `PaperLib.Quandle.RightRack.innerAutSubgroup`, `PaperLib.Quandle.RightShelf.IsTrivial`,
  `PaperLib.Quandle.RightShelf.IsLatin`, `PaperLib.Quandle.RightRack.IsInvolutory`,
  `PaperLib.Quandle.RightRack.IsAbelian`, `PaperLib.Quandle.RightRack.IsFaithful`,
  `PaperLib.Quandle.RightRack.IsConnected`, `PaperLib.Quandle.RightRack.IsHomogeneous`.
- `PaperLib.Quandle.RightShelf.Left`, `PaperLib.ShelfHom.toRightShelfHom`,
  `PaperLib.ShelfEquiv.toRightShelfEquiv`, `PaperLib.ShelfEquiv.toRightShelfMulEquiv`,
  `PaperLib.Quandle.RightShelfHom.toLeft`, `PaperLib.Quandle.RightShelfEquiv.toLeft`,
  `PaperLib.Quandle.RightShelfEquiv.toLeftMulEquiv`,
  `PaperLib.Quandle.RightShelf.rightMagmaLeftEquiv`, `PaperLib.Shelf.leftRightMagmaEquiv`,
  `PaperLib.Quandle.RightQuandle.Trivial`, `PaperLib.Quandle.RightQuandle.ConjN`,
  `PaperLib.Quandle.RightQuandle.Conj`, `PaperLib.Quandle.RightQuandle.Core`,
  `PaperLib.Quandle.RightQuandle.AddCore`, `PaperLib.Quandle.RightQuandle.GenAlex`,
  `PaperLib.Quandle.RightQuandle.Dihedral`.

## Main results
- `PaperLib.Quandle.RightRack.self_distrib_right_inv`,
  `PaperLib.Quandle.RightQuandle.fix_right_inv`, `PaperLib.Quandle.RightShelfEquiv.instGroup`,
  `PaperLib.Quandle.RightShelfEquiv.toPermHom`, `PaperLib.Quandle.RightShelfEquiv.instMulAction`,
  `PaperLib.Quandle.RightShelfEquiv.instFaithfulSMul`,
  `PaperLib.Quandle.RightRack.instNormalInnerAutSubgroup`,
  `PaperLib.Shelf.RightMagma.instRightShelf`, `PaperLib.Shelf.RightMagma.instRightRack`,
  `PaperLib.Shelf.RightMagma.instRightQuandle`, `PaperLib.Rack.isConnected_rightMagma_iff`,
  `PaperLib.Rack.isConnected_left_iff`, `PaperLib.Quandle.RightQuandle.isInvolutory_core`,
  `PaperLib.Quandle.RightQuandle.isInvolutory_dihedral`,
  `PaperLib.Quandle.RightQuandle.isAbelian_dihedral`,
  `PaperLib.Quandle.RightQuandle.isConnected_dihedral_of_odd`,
  `PaperLib.Quandle.RightQuandle.not_isConnected_dihedral_four`, and
  `PaperLib.Quandle.RightQuandle.not_isInvolutory_conj_perm_fin3`.

## References
- V. G. Bardakov, I. B. S. Passi, and M. Singh, *Quandle rings*, Journal of Algebra and Its
  Applications **18** (2019), no. 8, 1950157, DOI `10.1142/S0219498819501573`.
- P. Dehornoy, *Braids and Self-Distributivity*, Birkhäuser, Basel, 2000,
  DOI `10.1007/978-3-0348-8442-6`.
- M. Elhamdadi and S. Nelson, *Quandles*, Student Mathematical Library **74**, American
  Mathematical Society, Providence, RI, 2015, DOI `10.1090/stml/074`.
- R. Fenn and C. Rourke, *Racks and links in codimension two*, Journal of Knot Theory and Its
  Ramifications **1** (1992), 343--406, DOI `10.1142/S0218216592000203`.
- D. Joyce, *A classifying invariant of knots, the knot quandle*, Journal of Pure and Applied
  Algebra **23** (1982), 37--65, DOI `10.1016/0022-4049(82)90077-9`.
* Valeriy Bardakov, Mahender Singh, *Quandle cohomology, extensions and automorphisms*,
  arXiv:2005.08564 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped Quandles

universe u

namespace PaperLib

namespace Quandle

/-! ### Core Classes, Notations, and Morphisms -/

/-- A right-action shelf: a type with `(x ▹ y) ▹ z = (x ▹ z) ▹ (y ▹ z)`. -/
class RightShelf (α : Type u) where
  /-- Right-action shelf operation. -/ actRight : α → α → α
  /-- Right self-distributivity `(x ▹ y) ▹ z = (x ▹ z) ▹ (y ▹ z)`. -/
  self_distrib_right : ∀ {x y z : α},
    actRight (actRight x y) z = actRight (actRight x z) (actRight y z)

/-- A right-action rack: a right-shelf whose right translations `· ▹ y` are bijective. -/
class RightRack (α : Type u) extends RightShelf α where
  /-- Inverse right-action operation. -/ invActRight : α → α → α
  /-- Left inverse `(x ▹ y) ▹⁻¹ y = x`. -/
  left_inv_right : ∀ y, Function.LeftInverse (invActRight · y) (actRight · y)
  /-- Right inverse `(x ▹⁻¹ y) ▹ y = x`. -/
  right_inv_right : ∀ y, Function.RightInverse (invActRight · y) (actRight · y)

/-- A right-action quandle: an idempotent right-rack (`x ▹ x = x`). -/
class RightQuandle (α : Type u) extends RightRack α where
  /-- Idempotence law `x ▹ x = x`. -/ fix_right : ∀ {x : α}, actRight x x = x

/-- Homomorphism between right-action shelves (`S₁ →▹ S₂`). -/
structure RightShelfHom (S₁ : Type*) (S₂ : Type*) [RightShelf S₁] [RightShelf S₂] where
  /-- Underlying function. -/ toFun : S₁ → S₂
  /-- Preservation of `▹`. -/
  map_act' : ∀ {x y : S₁}, toFun (RightShelf.actRight x y) = RightShelf.actRight (toFun x) (toFun y)

/-- Bundled isomorphism between right-action shelves (`S₁ ≃▹ S₂`). -/
structure RightShelfEquiv (S₁ : Type*) (S₂ : Type*) [RightShelf S₁] [RightShelf S₂]
    extends S₁ ≃ S₂, RightShelfHom S₁ S₂
/-- Underlying bijection of a `RightShelfEquiv`. -/ add_decl_doc RightShelfEquiv.toEquiv
/-- Underlying `RightShelfHom` of a `RightShelfEquiv`. -/
add_decl_doc RightShelfEquiv.toRightShelfHom

end Quandle

/-- Right-action shelf operation `x ▹ y`. -/
scoped[PaperLib.RightQuandles] infixl:65 " ▹ " => PaperLib.Quandle.RightShelf.actRight
/-- Inverse right-action rack operation `x ▹⁻¹ y`. -/
scoped[PaperLib.RightQuandles] infixl:65 " ▹⁻¹ " => PaperLib.Quandle.RightRack.invActRight
/-- Right-shelf homomorphism type `S₁ →▹ S₂`. -/
scoped[PaperLib.RightQuandles] infixr:25 " →▹ " => PaperLib.Quandle.RightShelfHom
/-- Right-shelf isomorphism type `S₁ ≃▹ S₂`. -/
scoped[PaperLib.RightQuandles] infixl:25 " ≃▹ " => PaperLib.Quandle.RightShelfEquiv

open scoped PaperLib.RightQuandles

namespace Quandle

/-! ### RightRack and RightQuandle API -/

namespace RightRack
variable {R : Type*} [RightRack R]
export RightShelf (self_distrib_right)
/-- Right-translation equivalence `x ↦ x ▹ y` on a right-rack `R`. -/
def actEquiv (y : R) : R ≃ R := ⟨(· ▹ y), (· ▹⁻¹ y), left_inv_right y, right_inv_right y⟩

@[simp, grind =] theorem actEquiv_apply (y x : R) : actEquiv y x = x ▹ y := by rfl

@[simp, grind =] theorem actEquiv_symm_apply (y x : R) : (actEquiv y).symm x = x ▹⁻¹ y := by rfl

@[simp] theorem invActRight_actRight_eq (x y : R) : (x ▹ y) ▹⁻¹ y = x := left_inv_right y x

@[simp] theorem actRight_invActRight_eq (x y : R) : (x ▹⁻¹ y) ▹ y = x := right_inv_right y x

/-- Right cancellation for `▹` in a right-rack. -/
theorem right_cancel (y : R) {x x' : R} : x ▹ y = x' ▹ y ↔ x = x' := (actEquiv y).apply_eq_iff_eq

/-- Right cancellation for `▹⁻¹` in a right-rack. -/
theorem right_cancel_inv (y : R) {x x' : R} : x ▹⁻¹ y = x' ▹⁻¹ y ↔ x = x' :=
  (actEquiv y).symm.apply_eq_iff_eq

/-- Right self-distributivity of the inverse operation `▹⁻¹`. -/
theorem self_distrib_right_inv {x y z : R} : (x ▹⁻¹ y) ▹⁻¹ z = (x ▹⁻¹ z) ▹⁻¹ (y ▹⁻¹ z) := by
  rw [← right_cancel z, actRight_invActRight_eq, ← right_cancel y, actRight_invActRight_eq]
  nth_rw 2 [← actRight_invActRight_eq y z]; rw [← self_distrib_right, actRight_invActRight_eq,
    actRight_invActRight_eq]

/-- Absorption law `x ▹ (y ▹ y) = x ▹ y` in a right-rack. -/
@[simp] theorem self_actRight_actRight_eq {x y : R} : x ▹ (y ▹ y) = x ▹ y := by
  nth_rw 1 [← actRight_invActRight_eq x y]; rw [← self_distrib_right, actRight_invActRight_eq]
end RightRack
namespace RightQuandle
attribute [simp] fix_right
/-- Idempotence for the inverse operation `x ▹⁻¹ x = x` in a right-quandle. -/
@[simp] theorem fix_right_inv {Q : Type*} [RightQuandle Q] {x : Q} : x ▹⁻¹ x = x := by
  rw [← RightRack.right_cancel x, RightRack.actRight_invActRight_eq, fix_right]
end RightQuandle

/-! ### Homomorphisms, Equivalences, Automorphism Groups, and Products -/

namespace RightShelfHom
section Shelf
variable {S₁ S₂ S₃ S₄ : Type*} [RightShelf S₁] [RightShelf S₂] [RightShelf S₃] [RightShelf S₄]
/-- `FunLike` instance for `RightShelfHom`. -/
@[macro_inline] instance instFunLike : FunLike (S₁ →▹ S₂) S₁ S₂ where
  coe := toFun; coe_injective | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

@[ext] theorem ext {f g : S₁ →▹ S₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem map_act (f : S₁ →▹ S₂) {x y : S₁} : f (x ▹ y) = f x ▹ f y := f.map_act'

/-- Identity right-shelf homomorphism on `S`. -/
def id (S : Type*) [RightShelf S] : S →▹ S := ⟨fun x ↦ x, rfl⟩

/-- Inhabited instance (`RightShelfHom.id S`). -/
instance instInhabited (S : Type*) [RightShelf S] : Inhabited (S →▹ S) := ⟨id S⟩

@[simp, grind =] theorem id_apply (x : S₁) : RightShelfHom.id S₁ x = x := by rfl

/-- Composition of right-shelf homomorphisms. -/
def comp (g : S₂ →▹ S₃) (f : S₁ →▹ S₂) : S₁ →▹ S₃ :=
  ⟨g.toFun ∘ f.toFun, fun {x y} ↦ by dsimp; rw [f.map_act', g.map_act']⟩

@[simp, grind =] theorem comp_apply (g : S₂ →▹ S₃) (f : S₁ →▹ S₂) (x : S₁) :
    (g.comp f) x = g (f x) := by rfl

@[simp] theorem comp_id (f : S₁ →▹ S₂) : f.comp (RightShelfHom.id S₁) = f := by rfl

@[simp] theorem id_comp (f : S₁ →▹ S₂) : (RightShelfHom.id S₂).comp f = f := by rfl

/-- Associativity of right-shelf homomorphism composition. -/
theorem comp_assoc (h : S₃ →▹ S₄) (g : S₂ →▹ S₃) (f : S₁ →▹ S₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by rfl
end Shelf
/-- Every right-shelf homomorphism between right-racks preserves `▹⁻¹`. -/
@[simp, grind =] theorem map_invAct {R₁ R₂ : Type*} [RightRack R₁] [RightRack R₂]
    (f : R₁ →▹ R₂) (x y : R₁) : f (x ▹⁻¹ y) = f x ▹⁻¹ f y := by
  rw [← RightRack.right_cancel (f y), ← f.map_act]; simp
end RightShelfHom

namespace RightShelfEquiv
section Shelf
variable {S₁ S₂ S₃ : Type*} [RightShelf S₁] [RightShelf S₂] [RightShelf S₃]
/-- `EquivLike` instance for `RightShelfEquiv`. -/
instance instEquivLike : EquivLike (S₁ ≃▹ S₂) S₁ S₂ where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

@[ext] theorem ext {e₁ e₂ : S₁ ≃▹ S₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem map_act (e : S₁ ≃▹ S₂) (x y : S₁) : e (x ▹ y) = e x ▹ e y := e.map_act'

protected theorem bijective (e : S₁ ≃▹ S₂) : Function.Bijective e := EquivLike.bijective e

protected theorem injective (e : S₁ ≃▹ S₂) : Function.Injective e := EquivLike.injective e

protected theorem surjective (e : S₁ ≃▹ S₂) : Function.Surjective e := EquivLike.surjective e

/-- Identity right-shelf equivalence on `S`. -/
@[refl] def refl (S : Type*) [RightShelf S] : S ≃▹ S := { Equiv.refl S with map_act' := rfl }

/-- Inhabited instance (`RightShelfEquiv.refl S`). -/
instance instInhabited (S : Type*) [RightShelf S] : Inhabited (S ≃▹ S) := ⟨refl S⟩

@[simp, grind =] theorem refl_apply (x : S₁) : refl S₁ x = x := by rfl

/-- Inverse of a right-shelf equivalence. -/
@[symm] def symm (e : S₁ ≃▹ S₂) : S₂ ≃▹ S₁ :=
  ⟨e.toEquiv.symm, fun {u v} ↦ e.injective <| by
    change e (e.invFun (u ▹ v)) = e (e.invFun u ▹ e.invFun v); rw [e.map_act]
    exact (e.right_inv (u ▹ v)).trans
      (congrArg₂ RightShelf.actRight (e.right_inv u).symm (e.right_inv v).symm)⟩

@[simp, grind =] theorem symm_apply_apply (e : S₁ ≃▹ S₂) (x : S₁) : e.symm (e x) = x := e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : S₁ ≃▹ S₂) (y : S₂) :
    e (e.symm y) = y := e.right_inv y

/-- Composition of right-shelf equivalences in diagram order (`(e₁.trans e₂) x = e₂ (e₁ x)`). -/
@[trans] def trans (e₁ : S₁ ≃▹ S₂) (e₂ : S₂ ≃▹ S₃) : S₁ ≃▹ S₃ :=
  ⟨⟨fun x ↦ e₂ (e₁ x), fun z ↦ e₁.symm (e₂.symm z), fun _ ↦ by simp, fun _ ↦ by simp⟩, by simp⟩

@[simp, grind =] theorem trans_apply (e₁ : S₁ ≃▹ S₂) (e₂ : S₂ ≃▹ S₃) (x : S₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

@[simp, grind =] theorem trans_refl (e : S₁ ≃▹ S₂) : e.trans (refl S₂) = e := by ext x; rfl

@[simp, grind =] theorem refl_trans (e : S₁ ≃▹ S₂) : (refl S₁).trans e = e := by ext x; rfl

@[simp, grind =] theorem symm_trans_self (e : S₁ ≃▹ S₂) : e.symm.trans e = refl S₂ := by ext x; simp

@[simp, grind =] theorem self_trans_symm (e : S₁ ≃▹ S₂) : e.trans e.symm = refl S₁ := by ext x; simp

/-- Every bijective right-shelf homomorphism upgrades to a `RightShelfEquiv`. -/
noncomputable def ofBijective (f : S₁ →▹ S₂) (hf : Function.Bijective f) : S₁ ≃▹ S₂ :=
  { Equiv.ofBijective f hf with map_act' := f.map_act }

@[simp, grind =] theorem ofBijective_apply (f : S₁ →▹ S₂) (hf : Function.Bijective f) (x : S₁) :
    ofBijective f hf x = f x := by rfl
end Shelf
/-- Every right-shelf equivalence between right-racks preserves `▹⁻¹`. -/
@[simp, grind =] theorem map_invAct {R₁ R₂ : Type*} [RightRack R₁] [RightRack R₂]
    (e : R₁ ≃▹ R₂) (x y : R₁) : e (x ▹⁻¹ y) = e x ▹⁻¹ e y := e.toRightShelfHom.map_invAct x y
section AutGroup
variable {S : Type*} [RightShelf S]
/-- Automorphism group structure on `S ≃▹ S` under composition (`(e₁ * e₂) x = e₁ (e₂ x)`). -/
instance instGroup : Group (S ≃▹ S) where
  mul e₁ e₂ := e₂.trans e₁; one := refl S; inv := symm
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  inv_mul_cancel := self_trans_symm

@[simp, grind =] theorem one_apply (x : S) : (1 : S ≃▹ S) x = x := by rfl

@[simp, grind =] theorem mul_apply (e₁ e₂ : S ≃▹ S) (x : S) : (e₁ * e₂) x = e₁ (e₂ x) := by rfl

@[simp] theorem inv_apply (e : S ≃▹ S) (x : S) : e⁻¹ x = e.symm x := by rfl

@[grind =] theorem inv_apply_self (e : S ≃▹ S) (x : S) : e⁻¹ (e x) = x := by
  rw [inv_apply, symm_apply_apply]

@[grind =] theorem apply_inv_self (e : S ≃▹ S) (x : S) : e (e⁻¹ x) = x := by
  rw [inv_apply, apply_symm_apply]

variable (S) in
/-- Faithful group homomorphism embedding `S ≃▹ S` into `Equiv.Perm S`. -/
def toPermHom : (S ≃▹ S) →* Equiv.Perm S where
  toFun e := e.toEquiv
  map_one' := by ext x; change (1 : S ≃▹ S) x = x; rw [one_apply]
  map_mul' e₁ e₂ := by ext x; change (e₁ * e₂) x = e₁ (e₂ x); rw [mul_apply]

@[simp, grind =] theorem toPermHom_apply (e : S ≃▹ S) (x : S) : toPermHom S e x = e x := by rfl

variable (S) in
/-- `RightShelfEquiv.toPermHom S` is injective. -/
theorem toPermHom_injective : Function.Injective (toPermHom S) :=
  fun _ _ h ↦ ext fun x ↦ by simpa [toPermHom_apply] using Equiv.congr_fun h x

/-- Canonical evaluation action of `S ≃▹ S` on `S`. -/
instance instMulAction : MulAction (S ≃▹ S) S where
  smul e x := e x
  one_smul x := one_apply x
  mul_smul e₁ e₂ x := mul_apply e₁ e₂ x

@[grind =] theorem smul_def (e : S ≃▹ S) (x : S) : e • x = e x := by rfl

/-- The action of `S ≃▹ S` on `S` is faithful. -/
instance instFaithfulSMul : FaithfulSMul (S ≃▹ S) S :=
  ⟨fun h ↦ ext fun x ↦ by simpa [smul_def] using h x⟩

/-- Basepoint stabilizer subgroup `{α : S ≃▹ S | α x₀ = x₀}` inside `S ≃▹ S`. -/
def stabilizer (x₀ : S) : Subgroup (S ≃▹ S) := MulAction.stabilizer (S ≃▹ S) x₀

@[simp, grind =] theorem mem_stabilizer_iff (x₀ : S) (α : S ≃▹ S) :
    α ∈ stabilizer x₀ ↔ α x₀ = x₀ := by
  rw [stabilizer, MulAction.mem_stabilizer_iff, smul_def]
end AutGroup
end RightShelfEquiv

/-! ### Direct Products and Projections -/

namespace RightShelf
/-- Coordinatewise right-shelf structure on `S₁ × S₂`. -/
instance instProd {S₁ S₂ : Type*} [RightShelf S₁] [RightShelf S₂] : RightShelf (S₁ × S₂) :=
  ⟨fun p q ↦ (p.1 ▹ q.1, p.2 ▹ q.2), Prod.ext self_distrib_right self_distrib_right⟩

@[simp, grind =] theorem fst_actRight {S₁ S₂ : Type*} [RightShelf S₁] [RightShelf S₂]
    (p q : S₁ × S₂) : (p ▹ q).1 = p.1 ▹ q.1 := rfl

@[simp, grind =] theorem snd_actRight {S₁ S₂ : Type*} [RightShelf S₁] [RightShelf S₂]
    (p q : S₁ × S₂) : (p ▹ q).2 = p.2 ▹ q.2 := rfl

/-- Coordinatewise right-shelf structure on `∀ i, S i`. -/
instance instPi {ι : Type*} {S : ι → Type*} [∀ i, RightShelf (S i)] : RightShelf (∀ i, S i) :=
  ⟨fun f g i ↦ f i ▹ g i, funext fun _ ↦ self_distrib_right⟩

@[simp, grind =] theorem pi_actRight_apply {ι : Type*} {S : ι → Type*}
    [∀ i, RightShelf (S i)] (f g : ∀ i, S i) (i : ι) : (f ▹ g) i = f i ▹ g i := rfl
end RightShelf
namespace RightRack
/-- Coordinatewise right-rack structure on `R₁ × R₂`. -/
instance instProd {R₁ R₂ : Type*} [RightRack R₁] [RightRack R₂] : RightRack (R₁ × R₂) where
  invActRight p q := (p.1 ▹⁻¹ q.1, p.2 ▹⁻¹ q.2)
  left_inv_right q p := Prod.ext (left_inv_right q.1 p.1) (left_inv_right q.2 p.2)
  right_inv_right q p := Prod.ext (right_inv_right q.1 p.1) (right_inv_right q.2 p.2)

@[simp, grind =] theorem fst_invActRight {R₁ R₂ : Type*} [RightRack R₁] [RightRack R₂]
    (p q : R₁ × R₂) : (p ▹⁻¹ q).1 = p.1 ▹⁻¹ q.1 := rfl

@[simp, grind =] theorem snd_invActRight {R₁ R₂ : Type*} [RightRack R₁] [RightRack R₂]
    (p q : R₁ × R₂) : (p ▹⁻¹ q).2 = p.2 ▹⁻¹ q.2 := rfl

/-- Coordinatewise right-rack structure on `∀ i, R i`. -/
instance instPi {ι : Type*} {R : ι → Type*} [∀ i, RightRack (R i)] : RightRack (∀ i, R i) where
  invActRight f g i := f i ▹⁻¹ g i
  left_inv_right g f := funext fun i ↦ left_inv_right (g i) (f i)
  right_inv_right g f := funext fun i ↦ right_inv_right (g i) (f i)

@[simp, grind =] theorem pi_invActRight_apply {ι : Type*} {R : ι → Type*}
    [∀ i, RightRack (R i)] (f g : ∀ i, R i) (i : ι) : (f ▹⁻¹ g) i = f i ▹⁻¹ g i := rfl
end RightRack
namespace RightQuandle
/-- Coordinatewise right-quandle structure on `Q₁ × Q₂`. -/
instance instProd {Q₁ Q₂ : Type*} [RightQuandle Q₁] [RightQuandle Q₂] :
    RightQuandle (Q₁ × Q₂) := ⟨Prod.ext fix_right fix_right⟩

/-- Coordinatewise right-quandle structure on `∀ i, Q i`. -/
instance instPi {ι : Type*} {Q : ι → Type*} [∀ i, RightQuandle (Q i)] :
    RightQuandle (∀ i, Q i) := ⟨funext fun _ ↦ fix_right⟩
end RightQuandle
namespace RightShelfHom
/-- First projection `S₁ × S₂ →▹ S₁`. -/
def fst (S₁ S₂ : Type*) [RightShelf S₁] [RightShelf S₂] : S₁ × S₂ →▹ S₁ := ⟨Prod.fst, rfl⟩

/-- Second projection `S₁ × S₂ →▹ S₂`. -/
def snd (S₁ S₂ : Type*) [RightShelf S₁] [RightShelf S₂] : S₁ × S₂ →▹ S₂ := ⟨Prod.snd, rfl⟩
section
variable {T S₁ S₂ : Type*} [RightShelf T] [RightShelf S₁] [RightShelf S₂]
@[simp, grind =] theorem fst_apply (p : S₁ × S₂) : fst S₁ S₂ p = p.1 := by rfl

@[simp, grind =] theorem snd_apply (p : S₁ × S₂) : snd S₁ S₂ p = p.2 := by rfl

/-- Product of two right-shelf homomorphisms `T →▹ S₁ × S₂`. -/
def prod (f : T →▹ S₁) (g : T →▹ S₂) : T →▹ S₁ × S₂ :=
  ⟨fun x ↦ (f x, g x), Prod.ext f.map_act g.map_act⟩

@[simp, grind =] theorem prod_apply (f : T →▹ S₁) (g : T →▹ S₂) (x : T) :
    f.prod g x = (f x, g x) := by rfl

@[simp] theorem fst_comp_prod (f : T →▹ S₁) (g : T →▹ S₂) :
    (fst S₁ S₂).comp (f.prod g) = f := by rfl

@[simp] theorem snd_comp_prod (f : T →▹ S₁) (g : T →▹ S₂) :
    (snd S₁ S₂).comp (f.prod g) = g := by rfl
end
/-- Coordinate evaluation `(∀ j, S j) →▹ S i`. -/
def piEval {ι : Type*} (S : ι → Type*) [∀ j, RightShelf (S j)] (i : ι) :
    (∀ j, S j) →▹ S i := ⟨fun f ↦ f i, rfl⟩
section
variable {ι T : Type*} {S : ι → Type*} [RightShelf T] [∀ i, RightShelf (S i)]
@[simp, grind =] theorem piEval_apply (i : ι) (f : ∀ j, S j) : piEval S i f = f i := by rfl

/-- Universal product homomorphism `T →▹ ∀ i, S i`. -/
def pi (f : ∀ i, T →▹ S i) : T →▹ ∀ i, S i := ⟨fun x i ↦ f i x, funext fun i ↦ (f i).map_act⟩

@[simp, grind =] theorem pi_apply (f : ∀ i, T →▹ S i) (x : T) (i : ι) : pi f x i = f i x := by rfl

@[simp] theorem piEval_comp_pi (f : ∀ i, T →▹ S i) (i : ι) :
    (piEval S i).comp (pi f) = f i := by rfl
end
end RightShelfHom

/-! ### Inner Automorphisms and Special Classes -/

namespace RightShelf
variable {S₁ S₂ : Type*} [RightShelf S₁] [RightShelf S₂]
/-- A right-shelf `S` is trivial if `x ▹ y = x` for all `x, y : S`. -/
def IsTrivial (S : Type*) [RightShelf S] : Prop := ∀ x y : S, x ▹ y = x

@[grind =] theorem isTrivial_iff {S : Type*} [RightShelf S] :
    IsTrivial S ↔ ∀ x y : S, x ▹ y = x := Iff.rfl

/-- Triviality descends along surjective right-shelf homomorphisms. -/
theorem IsTrivial.of_surjective (h : IsTrivial S₁) (f : S₁ →▹ S₂) (hf : Function.Surjective f) :
    IsTrivial S₂ := fun u v ↦ by
  obtain ⟨x, rfl⟩ := hf u; obtain ⟨y, rfl⟩ := hf v; rw [← f.map_act, h x y]

/-- Triviality is invariant under right-shelf equivalence. -/
theorem isTrivial_congr (e : S₁ ≃▹ S₂) : IsTrivial S₁ ↔ IsTrivial S₂ :=
  ⟨(·.of_surjective e.toRightShelfHom e.surjective),
    (·.of_surjective e.symm.toRightShelfHom e.symm.surjective)⟩

/-- A right-shelf `S` is Latin if every left translation `y ↦ x ▹ y` is bijective. -/
def IsLatin (S : Type*) [RightShelf S] : Prop := ∀ x : S, Function.Bijective (fun y : S ↦ x ▹ y)

@[grind =] theorem isLatin_iff {S : Type*} [RightShelf S] :
    IsLatin S ↔ ∀ x : S, Function.Bijective (x ▹ ·) := Iff.rfl

/-- Being Latin transfers along a right-shelf equivalence. -/
theorem IsLatin.of_equiv (h : IsLatin S₁) (e : S₁ ≃▹ S₂) : IsLatin S₂ := fun u ↦ by
  have hcomp : (u ▹ ·) = e ∘ (e.symm u ▹ ·) ∘ e.symm := by ext v; simp
  rw [hcomp]; exact e.bijective.comp ((h (e.symm u)).comp e.symm.bijective)

/-- Being Latin is invariant under right-shelf equivalence. -/
theorem isLatin_congr (e : S₁ ≃▹ S₂) : IsLatin S₁ ↔ IsLatin S₂ :=
  ⟨(·.of_equiv e), (·.of_equiv e.symm)⟩
end RightShelf

namespace RightRack
/-- A right-rack `R` is involutory if every right translation `x ↦ x ▹ y` is an involution. -/
def IsInvolutory (R : Type*) [RightRack R] : Prop :=
  ∀ y : R, Function.Involutive (fun x : R ↦ x ▹ y)

/-- A right-rack `R` is medial (abelian) if `(x ▹ y) ▹ (z ▹ w) = (x ▹ z) ▹ (y ▹ w)`. -/
def IsAbelian (R : Type*) [RightRack R] : Prop :=
  ∀ x y z w : R, (x ▹ y) ▹ (z ▹ w) = (x ▹ z) ▹ (y ▹ w)

/-- A right-rack `R` is faithful if `x ↦ (· ▹ x)` is injective. -/
def IsFaithful (R : Type*) [RightRack R] : Prop := Function.Injective (fun x y : R ↦ y ▹ x)

/-- Elementary inner automorphism `S_x : R ≃▹ R` sending `y ↦ y ▹ x`, inverse `y ↦ y ▹⁻¹ x`. -/
def innerAut {R : Type*} [RightRack R] (x : R) : R ≃▹ R := ⟨actEquiv x, self_distrib_right⟩

/-- Inner automorphism subgroup `Inn(R) ≤ R ≃▹ R` generated by `{innerAut x | x : R}`. -/
def innerAutSubgroup (R : Type*) [RightRack R] : Subgroup (R ≃▹ R) :=
  Subgroup.closure (Set.range innerAut)

/-- A right-rack `R` is connected if `R` is nonempty and `Inn(R)` acts pretransitively. -/
def IsConnected (R : Type*) [RightRack R] : Prop :=
  Nonempty R ∧ MulAction.IsPretransitive (innerAutSubgroup R) R

/-- A right-rack `R` is homogeneous if `R` is nonempty and `R ≃▹ R` acts pretransitively. -/
def IsHomogeneous (R : Type*) [RightRack R] : Prop :=
  Nonempty R ∧ MulAction.IsPretransitive (R ≃▹ R) R
section
variable {R R₁ R₂ : Type*} [RightRack R] [RightRack R₁] [RightRack R₂]
/-- Characterization of trivial right-racks via `▹⁻¹`. -/
theorem isTrivial_iff_invActRight : RightShelf.IsTrivial R ↔ ∀ x y : R, x ▹⁻¹ y = x :=
  ⟨fun h x y ↦ by rw [← right_cancel y, actRight_invActRight_eq, h x y],
    fun h x y ↦ by rw [← right_cancel_inv y, invActRight_actRight_eq, h x y]⟩

@[grind =] theorem isInvolutory_iff : IsInvolutory R ↔ ∀ x y : R, (x ▹ y) ▹ y = x :=
  ⟨fun h x y ↦ h y x, fun h y x ↦ h x y⟩

/-- A right-rack is involutory iff `x ▹⁻¹ y = x ▹ y` for all `x, y : R`. -/
theorem isInvolutory_iff_invActRight_eq_actRight : IsInvolutory R ↔ ∀ x y : R, x ▹⁻¹ y = x ▹ y :=
  ⟨fun h x y ↦ by rw [← right_cancel y, actRight_invActRight_eq, isInvolutory_iff.mp h x y],
    fun h ↦ isInvolutory_iff.mpr fun x y ↦ by rw [← h (x ▹ y) y, invActRight_actRight_eq]⟩

/-- Involutivity descends along surjective right-shelf homomorphisms between right-racks. -/
theorem IsInvolutory.of_surjective (h : IsInvolutory R₁) (f : R₁ →▹ R₂)
    (hf : Function.Surjective f) : IsInvolutory R₂ := isInvolutory_iff.mpr fun u v ↦ by
  obtain ⟨x, rfl⟩ := hf u; obtain ⟨y, rfl⟩ := hf v
  rw [← f.map_act, ← f.map_act, isInvolutory_iff.mp h x y]

/-- Involutivity is invariant under right-rack equivalence. -/
theorem isInvolutory_congr (e : R₁ ≃▹ R₂) : IsInvolutory R₁ ↔ IsInvolutory R₂ :=
  ⟨(·.of_surjective e.toRightShelfHom e.surjective),
    (·.of_surjective e.symm.toRightShelfHom e.symm.surjective)⟩

@[grind =] theorem isAbelian_iff :
    IsAbelian R ↔ ∀ x y z w : R, (x ▹ y) ▹ (z ▹ w) = (x ▹ z) ▹ (y ▹ w) := Iff.rfl

/-- Mediality descends along surjective right-shelf homomorphisms between right-racks. -/
theorem IsAbelian.of_surjective (h : IsAbelian R₁) (f : R₁ →▹ R₂)
    (hf : Function.Surjective f) : IsAbelian R₂ := fun a b c d ↦ by
  obtain ⟨x, rfl⟩ := hf a; obtain ⟨y, rfl⟩ := hf b; obtain ⟨z, rfl⟩ := hf c; obtain ⟨w, rfl⟩ := hf d
  simp only [← f.map_act, h x y z w]

/-- Mediality is invariant under right-rack equivalence. -/
theorem isAbelian_congr (e : R₁ ≃▹ R₂) : IsAbelian R₁ ↔ IsAbelian R₂ :=
  ⟨(·.of_surjective e.toRightShelfHom e.surjective),
    (·.of_surjective e.symm.toRightShelfHom e.symm.surjective)⟩

@[grind =] theorem isFaithful_iff :
    IsFaithful R ↔ ∀ x y : R, (∀ z : R, z ▹ x = z ▹ y) → x = y := by
  simp only [IsFaithful, Function.Injective, funext_iff]

/-- Faithfulness is invariant under right-rack equivalence. -/
theorem isFaithful_congr (e : R₁ ≃▹ R₂) : IsFaithful R₁ ↔ IsFaithful R₂ := by
  simp only [isFaithful_iff]
  refine ⟨fun h u v huv ↦ e.symm.injective (h _ _ fun z ↦ e.injective ?_),
    fun h x y hxy ↦ e.injective (h _ _ fun w ↦ ?_)⟩
  · simpa [e.map_act] using huv (e z)
  · simpa [e.map_act] using congrArg e (hxy (e.symm w))

@[simp, grind =] theorem innerAut_apply (x y : R) : innerAut x y = y ▹ x := by rfl

@[simp, grind =] theorem innerAut_symm_apply (x y : R) : (innerAut x).symm y = y ▹⁻¹ x := by rfl

/-- Conjugating `innerAut x` by `α : R ≃▹ R` yields `innerAut (α x)`. -/
theorem conj_innerAut (α : R ≃▹ R) (x : R) : α * innerAut x * α⁻¹ = innerAut (α x) := by ext z; simp

/-- Right self-distributivity: `innerAut (x ▹ y) = innerAut y * innerAut x * (innerAut y)⁻¹`. -/
theorem innerAut_act (x y : R) : innerAut (x ▹ y) = innerAut y * innerAut x * (innerAut y)⁻¹ :=
  (conj_innerAut (innerAut y) x).symm

/-- A right-rack is involutory iff `(innerAut x) ^ 2 = 1` for all `x : R`. -/
theorem isInvolutory_iff_innerAut_sq_eq_one : IsInvolutory R ↔ ∀ x : R, innerAut x ^ 2 = 1 := by
  simp only [isInvolutory_iff, sq, RightShelfEquiv.ext_iff, RightShelfEquiv.mul_apply,
    innerAut_apply, RightShelfEquiv.one_apply]
  exact ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- A right-rack is faithful iff `RightRack.innerAut` is injective. -/
theorem isFaithful_iff_injective_innerAut :
    IsFaithful R ↔ Function.Injective (innerAut : R → R ≃▹ R) := by
  simp only [isFaithful_iff, Function.Injective, RightShelfEquiv.ext_iff, innerAut_apply]

theorem innerAutSubgroup_def : innerAutSubgroup R = Subgroup.closure (Set.range innerAut) := by rfl

theorem innerAut_mem_innerAutSubgroup (x : R) : innerAut x ∈ innerAutSubgroup R :=
  Subgroup.subset_closure ⟨x, rfl⟩

/-- `RightRack.innerAutSubgroup R` is a normal subgroup of `R ≃▹ R`. -/
instance instNormalInnerAutSubgroup : (innerAutSubgroup R).Normal where
  conj_mem g hg α := by induction hg using Subgroup.closure_induction with
    | mem _ hu => obtain ⟨x, rfl⟩ := hu; rw [conj_innerAut]; exact innerAut_mem_innerAutSubgroup _
    | one => simp
    | mul u v _ _ ihu ihv => exact (show α * (u * v) * α⁻¹ =
        (α * u * α⁻¹) * (α * v * α⁻¹) by group) ▸ Subgroup.mul_mem _ ihu ihv
    | inv u _ ihu => exact (show α * u⁻¹ * α⁻¹ = (α * u * α⁻¹)⁻¹ by group) ▸ Subgroup.inv_mem _ ihu

/-- Every homomorphism `f : R₁ →▹ R₂` intertwines `innerAutSubgroup R₁` into
`innerAutSubgroup R₂`. -/
theorem exists_innerAutSubgroup_map (f : R₁ →▹ R₂) {g : R₁ ≃▹ R₁} (hg : g ∈ innerAutSubgroup R₁) :
    ∃ g' ∈ innerAutSubgroup R₂, ∀ z : R₁, f (g z) = g' (f z) := by
  induction hg using Subgroup.closure_induction with
  | mem _ hu =>
    obtain ⟨x, rfl⟩ := hu
    exact ⟨innerAut (f x), innerAut_mem_innerAutSubgroup _, fun _ ↦ f.map_act⟩
  | one => exact ⟨1, Subgroup.one_mem _, fun _ ↦ by simp⟩
  | mul _ _ _ _ ihu ihv =>
    obtain ⟨u', hm1, h1⟩ := ihu; obtain ⟨v', hm2, h2⟩ := ihv
    exact ⟨u' * v', Subgroup.mul_mem _ hm1 hm2, fun z ↦ by simp [h1, h2]⟩
  | inv u _ ihu =>
    obtain ⟨u', hm, h1⟩ := ihu; refine ⟨u'⁻¹, Subgroup.inv_mem _ hm, fun z ↦ u'.injective ?_⟩
    rw [RightShelfEquiv.apply_inv_self, ← h1 (u⁻¹ z), RightShelfEquiv.apply_inv_self]

@[grind =] theorem isConnected_iff :
    IsConnected R ↔ Nonempty R ∧ ∀ x y : R, ∃ g : innerAutSubgroup R, g • x = y :=
  and_congr_right fun _ ↦ ⟨fun h ↦ h.exists_smul_eq, fun h ↦ ⟨h⟩⟩

@[grind =] theorem isHomogeneous_iff :
    IsHomogeneous R ↔ Nonempty R ∧ ∀ x y : R, ∃ α : R ≃▹ R, α x = y :=
  and_congr_right fun _ ↦
    ⟨fun h x y ↦ by simpa [RightShelfEquiv.smul_def] using h.exists_smul_eq x y,
      fun h ↦ ⟨fun x y ↦ by simpa [RightShelfEquiv.smul_def] using h x y⟩⟩

/-- Every connected right-rack is homogeneous. -/
theorem IsConnected.isHomogeneous (h : IsConnected R) : IsHomogeneous R :=
  ⟨h.1, ⟨fun x y ↦ let ⟨g, hg⟩ := (isConnected_iff.mp h).2 x y; ⟨g.val, hg⟩⟩⟩

/-- Connectedness descends along surjective right-shelf homomorphisms. -/
theorem IsConnected.of_surjective (h : IsConnected R₁) (f : R₁ →▹ R₂)
    (hf : Function.Surjective f) : IsConnected R₂ := by
  rw [isConnected_iff] at h ⊢; refine ⟨h.1.map f, fun u v ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf u; obtain ⟨y, rfl⟩ := hf v; obtain ⟨⟨g, hg⟩, hxy⟩ := h.2 x y
  rw [Subgroup.smul_def, RightShelfEquiv.smul_def] at hxy
  obtain ⟨g', hm, hg'⟩ := exists_innerAutSubgroup_map f hg
  exact ⟨⟨g', hm⟩, by rw [Subgroup.smul_def, RightShelfEquiv.smul_def, ← hg' x, hxy]⟩

/-- Connectedness is invariant under right-rack equivalence. -/
theorem isConnected_congr (e : R₁ ≃▹ R₂) : IsConnected R₁ ↔ IsConnected R₂ :=
  ⟨(·.of_surjective e.toRightShelfHom e.surjective),
    (·.of_surjective e.symm.toRightShelfHom e.symm.surjective)⟩

/-- Homogeneity is invariant under right-rack equivalence. -/
theorem isHomogeneous_congr (e : R₁ ≃▹ R₂) : IsHomogeneous R₁ ↔ IsHomogeneous R₂ := by
  simp only [isHomogeneous_iff]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne.map e, fun u v ↦ let ⟨α, hα⟩ := h (e.symm u) (e.symm v);
      ⟨e.symm.trans (α.trans e), by simp [hα]⟩⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne.map e.symm, fun x y ↦ let ⟨β, hβ⟩ := h (e x) (e y);
      ⟨e.trans (β.trans e.symm), by simp [hβ]⟩⟩⟩
end
end RightRack

namespace RightShelf
variable {R : Type*} [RightRack R]
/-- Every trivial right-rack is involutory. -/
theorem IsTrivial.isInvolutory (h : IsTrivial R) : RightRack.IsInvolutory R :=
  RightRack.isInvolutory_iff.mpr fun x y ↦ by rw [h, h]

/-- Every trivial right-rack is medial. -/
theorem IsTrivial.isAbelian (h : IsTrivial R) : RightRack.IsAbelian R :=
  fun _ _ _ _ ↦ by simp only [isTrivial_iff.mp h]

/-- Every Latin right-rack is faithful. -/
theorem IsLatin.isFaithful (h : IsLatin R) : RightRack.IsFaithful R :=
  RightRack.isFaithful_iff.mpr fun x _ hxy ↦ (h x).injective (hxy x)

/-- Every nonempty Latin right-rack is connected. -/
theorem IsLatin.isConnected [Nonempty R] (h : IsLatin R) : RightRack.IsConnected R :=
  ⟨inferInstance, ⟨fun x y ↦
    let ⟨z, hz⟩ := (h x).surjective y
    ⟨⟨RightRack.innerAut z, RightRack.innerAut_mem_innerAutSubgroup z⟩,
      by simp [Subgroup.smul_def, RightShelfEquiv.smul_def, hz]⟩⟩⟩
end RightShelf

end Quandle

/-! ### Bidirectional Bridges with Left-Action Shelves and `Shelf.RightMagma` -/

section Bridges
open _root_.PaperLib.Quandle

namespace Shelf.RightMagma
/-- Right-shelf structure on `Shelf.RightMagma S` with `x ▹ y = ofVal (y.val ◃ x.val) = x * y`. -/
instance instRightShelf {S : Type*} [_root_.Shelf S] : RightShelf (RightMagma S) :=
  ⟨fun x y ↦ ofVal (y.val ◃ x.val), RightMagma.ext _root_.Shelf.self_distrib⟩

@[simp, grind =] theorem actRight_eq_mul {S : Type*} [_root_.Shelf S] (x y : RightMagma S) :
    x ▹ y = x * y := by rfl

/-- Right-rack structure on `Shelf.RightMagma R` with `x ▹⁻¹ y = ofVal (y.val ◃⁻¹ x.val)`. -/
instance instRightRack {R : Type*} [_root_.Rack R] : RightRack (RightMagma R) where
  invActRight x y := ofVal (y.val ◃⁻¹ x.val)
  left_inv_right y x := RightMagma.ext (_root_.Rack.invAct_act_eq y.val x.val)
  right_inv_right y x := RightMagma.ext (_root_.Rack.act_invAct_eq y.val x.val)

@[simp, grind =] theorem val_invActRight {R : Type*} [_root_.Rack R] (x y : RightMagma R) :
    (x ▹⁻¹ y).val = y.val ◃⁻¹ x.val := by rfl

@[simp, grind =] theorem ofVal_invActRight_ofVal {R : Type*} [_root_.Rack R] (x y : R) :
    ofVal x ▹⁻¹ ofVal y = ofVal (y ◃⁻¹ x) := by rfl

/-- Right-quandle structure on `Shelf.RightMagma Q`. -/
instance instRightQuandle {Q : Type*} [_root_.Quandle Q] : RightQuandle (RightMagma Q) :=
  ⟨RightMagma.ext _root_.Quandle.fix⟩
end Shelf.RightMagma
namespace ShelfHom
variable {S₁ S₂ S₃ : Type*} [_root_.Shelf S₁] [_root_.Shelf S₂] [_root_.Shelf S₃]
/-- Converts a left-shelf homomorphism `f : S₁ →◃ S₂` into `RightMagma S₁ →▹ RightMagma S₂`. -/
def toRightShelfHom (f : S₁ →◃ S₂) : Shelf.RightMagma S₁ →▹ Shelf.RightMagma S₂ :=
  ⟨fun x ↦ Shelf.RightMagma.ofVal (f x.val), fun {x y} ↦ by simp [f.map_act]⟩

@[simp, grind =] theorem toRightShelfHom_apply (f : S₁ →◃ S₂) (x : Shelf.RightMagma S₁) :
    toRightShelfHom f x = Shelf.RightMagma.ofVal (f x.val) := by rfl

@[simp] theorem toRightShelfHom_id :
    toRightShelfHom (_root_.ShelfHom.id S₁) = RightShelfHom.id (Shelf.RightMagma S₁) := by rfl

theorem toRightShelfHom_comp (g : S₂ →◃ S₃) (f : S₁ →◃ S₂) :
    toRightShelfHom (g.comp f) = (toRightShelfHom g).comp (toRightShelfHom f) := by rfl
end ShelfHom
namespace ShelfEquiv
section Shelf
variable {S₁ S₂ S₃ : Type*} [_root_.Shelf S₁] [_root_.Shelf S₂] [_root_.Shelf S₃]
/-- Converts a left-shelf equivalence `e : S₁ ≃◃ S₂` into `RightMagma S₁ ≃▹ RightMagma S₂`. -/
def toRightShelfEquiv (e : S₁ ≃◃ S₂) : Shelf.RightMagma S₁ ≃▹ Shelf.RightMagma S₂ :=
  ⟨⟨fun x ↦ .ofVal (e x.val), fun y ↦ .ofVal (e.symm y.val),
    fun x ↦ Shelf.RightMagma.ext (e.symm_apply_apply x.val),
    fun y ↦ Shelf.RightMagma.ext (e.apply_symm_apply y.val)⟩, by intro _ _; simp⟩

@[simp, grind =] theorem toRightShelfEquiv_apply (e : S₁ ≃◃ S₂) (x : Shelf.RightMagma S₁) :
    toRightShelfEquiv e x = Shelf.RightMagma.ofVal (e x.val) := by rfl

@[simp, grind =] theorem toRightShelfEquiv_symm_apply (e : S₁ ≃◃ S₂) (y : Shelf.RightMagma S₂) :
    (toRightShelfEquiv e).symm y = Shelf.RightMagma.ofVal (e.symm y.val) := by rfl

@[simp] theorem toRightShelfEquiv_refl :
    toRightShelfEquiv (_root_.ShelfEquiv.refl S₁) =
      RightShelfEquiv.refl (Shelf.RightMagma S₁) := by rfl

theorem toRightShelfEquiv_trans (e₁ : S₁ ≃◃ S₂) (e₂ : S₂ ≃◃ S₃) :
    toRightShelfEquiv (e₁.trans e₂) =
      (toRightShelfEquiv e₁).trans (toRightShelfEquiv e₂) := by rfl

variable (S : Type*) [_root_.Shelf S] in
/-- Group isomorphism `(S ≃◃ S) ≃* (Shelf.RightMagma S ≃▹ Shelf.RightMagma S)`. -/
def toRightShelfMulEquiv : (S ≃◃ S) ≃* (Shelf.RightMagma S ≃▹ Shelf.RightMagma S) where
  toFun := toRightShelfEquiv
  invFun e := ⟨⟨fun x ↦ (e (.ofVal x)).val, fun y ↦ (e.symm (.ofVal y)).val,
    fun _ ↦ by simp, fun _ ↦ by simp⟩,
    fun {x y} ↦ by simpa using congrArg Shelf.RightMagma.val (e.map_act (.ofVal y) (.ofVal x))⟩
  left_inv _ := by ext x; rfl
  right_inv _ := by ext x; rfl
  map_mul' _ _ := by ext x; simp

@[simp, grind =] theorem toRightShelfMulEquiv_apply {S : Type*} [_root_.Shelf S] (e : S ≃◃ S) :
    toRightShelfMulEquiv S e = toRightShelfEquiv e := by rfl

@[simp, grind =] theorem toRightShelfMulEquiv_symm_apply {S : Type*} [_root_.Shelf S]
    (e : Shelf.RightMagma S ≃▹ Shelf.RightMagma S) (x : S) :
    (toRightShelfMulEquiv S).symm e x = (e (Shelf.RightMagma.ofVal x)).val := by rfl
end Shelf
@[simp] theorem toRightShelfEquiv_innerAut {R : Type*} [_root_.Rack R] (x : R) :
    toRightShelfEquiv (_root_.Rack.innerAut x) =
      RightRack.innerAut (Shelf.RightMagma.ofVal x) := by
  ext y; simp
end ShelfEquiv

namespace Quandle
namespace RightShelf
/-- Type wrapper equipping a right-shelf `S` with `ofVal x ◃ ofVal y = ofVal (y ▹ x)`. -/
@[ext] structure Left (S : Type*) where
  /-- Wraps an element of `S` into `Quandle.RightShelf.Left S`. -/ ofVal ::
  /-- Extracts the underlying element of `S`. -/ val : S
namespace Left
@[simp] theorem val_ofVal {S : Type*} (x : S) : (ofVal x).val = x := rfl

@[simp] theorem ofVal_val {S : Type*} (x : Left S) : ofVal x.val = x := rfl

/-- Canonical bijection between `Quandle.RightShelf.Left S` and `S`. -/
def equiv (S : Type*) : Left S ≃ S := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Nonempty. -/ instance instNonempty {S : Type*} [h : Nonempty S] :
    Nonempty (Left S) := h.map ofVal

/-- Inhabited. -/ instance instInhabited {S : Type*} [Inhabited S] :
    Inhabited (Left S) := ⟨ofVal default⟩

/-- Left-shelf structure on `Quandle.RightShelf.Left S` given by `x ◃ y = ofVal (y.val ▹ x.val)`.
-/
instance instShelf {S : Type*} [RightShelf S] : _root_.Shelf (Left S) :=
  ⟨fun x y ↦ ofVal (y.val ▹ x.val), Left.ext RightShelf.self_distrib_right⟩

@[simp, grind =] theorem val_act {S : Type*} [RightShelf S] (x y : Left S) :
    (x ◃ y).val = y.val ▹ x.val := by rfl

@[simp, grind =] theorem ofVal_act_ofVal {S : Type*} [RightShelf S] (x y : S) :
    ofVal x ◃ ofVal y = ofVal (y ▹ x) := by rfl

/-- Left-rack structure on `Quandle.RightShelf.Left R`. -/
instance instRack {R : Type*} [RightRack R] : _root_.Rack (Left R) where
  invAct x y := ofVal (y.val ▹⁻¹ x.val)
  left_inv x y := Left.ext (RightRack.invActRight_actRight_eq y.val x.val)
  right_inv x y := Left.ext (RightRack.actRight_invActRight_eq y.val x.val)

@[simp, grind =] theorem val_invAct {R : Type*} [RightRack R] (x y : Left R) :
    (x ◃⁻¹ y).val = y.val ▹⁻¹ x.val := by rfl

@[simp, grind =] theorem ofVal_invAct_ofVal {R : Type*} [RightRack R] (x y : R) :
    ofVal x ◃⁻¹ ofVal y = ofVal (y ▹⁻¹ x) := by rfl

/-- Left-quandle structure on `Quandle.RightShelf.Left Q`. -/
instance instQuandle {Q : Type*} [RightQuandle Q] : _root_.Quandle (Left Q) :=
  ⟨Left.ext RightQuandle.fix_right⟩
end Left
end RightShelf
namespace RightShelfHom
variable {S₁ S₂ S₃ : Type*} [RightShelf S₁] [RightShelf S₂] [RightShelf S₃]
/-- Converts `f : S₁ →▹ S₂` into `RightShelf.Left S₁ →◃ RightShelf.Left S₂`. -/
def toLeft (f : S₁ →▹ S₂) : RightShelf.Left S₁ →◃ RightShelf.Left S₂ :=
  ⟨fun x ↦ RightShelf.Left.ofVal (f x.val), RightShelf.Left.ext f.map_act⟩

@[simp, grind =] theorem toLeft_apply (f : S₁ →▹ S₂) (x : RightShelf.Left S₁) :
    f.toLeft x = RightShelf.Left.ofVal (f x.val) := by rfl

@[simp] theorem toLeft_id :
    (RightShelfHom.id S₁).toLeft = _root_.ShelfHom.id (RightShelf.Left S₁) := by rfl

theorem toLeft_comp (g : S₂ →▹ S₃) (f : S₁ →▹ S₂) :
    (g.comp f).toLeft = g.toLeft.comp f.toLeft := by rfl
end RightShelfHom

namespace RightShelfEquiv
variable {S₁ S₂ S₃ : Type*} [RightShelf S₁] [RightShelf S₂] [RightShelf S₃]
/-- Converts `e : S₁ ≃▹ S₂` into `RightShelf.Left S₁ ≃◃ RightShelf.Left S₂`. -/
def toLeft (e : S₁ ≃▹ S₂) : RightShelf.Left S₁ ≃◃ RightShelf.Left S₂ :=
  ⟨⟨fun x ↦ .ofVal (e x.val), fun y ↦ .ofVal (e.symm y.val),
    fun x ↦ RightShelf.Left.ext (e.symm_apply_apply x.val),
    fun y ↦ RightShelf.Left.ext (e.apply_symm_apply y.val)⟩,
    fun {x y} ↦ RightShelf.Left.ext (e.map_act y.val x.val)⟩

@[simp, grind =] theorem toLeft_apply (e : S₁ ≃▹ S₂) (x : RightShelf.Left S₁) :
    e.toLeft x = RightShelf.Left.ofVal (e x.val) := by rfl

@[simp, grind =] theorem toLeft_symm_apply (e : S₁ ≃▹ S₂) (y : RightShelf.Left S₂) :
    e.toLeft.symm y = RightShelf.Left.ofVal (e.symm y.val) := by rfl

@[simp] theorem toLeft_refl :
    (RightShelfEquiv.refl S₁).toLeft = _root_.ShelfEquiv.refl (RightShelf.Left S₁) := by rfl

theorem toLeft_trans (e₁ : S₁ ≃▹ S₂) (e₂ : S₂ ≃▹ S₃) :
    (e₁.trans e₂).toLeft = e₁.toLeft.trans e₂.toLeft := by rfl

variable (S : Type*) [RightShelf S] in
/-- Group isomorphism `(S ≃▹ S) ≃* (RightShelf.Left S ≃◃ RightShelf.Left S)`. -/
def toLeftMulEquiv : (S ≃▹ S) ≃* (RightShelf.Left S ≃◃ RightShelf.Left S) where
  toFun := toLeft
  invFun e := ⟨⟨fun x ↦ (e (.ofVal x)).val, fun y ↦ (e.symm (.ofVal y)).val,
    fun _ ↦ by simp, fun _ ↦ by simp⟩,
    fun {x y} ↦ by simpa using congrArg RightShelf.Left.val (e.map_act (.ofVal y) (.ofVal x))⟩
  left_inv _ := by ext x; rfl
  right_inv _ := by ext x; rfl
  map_mul' _ _ := by ext x; simp

@[simp, grind =] theorem toLeftMulEquiv_apply {S : Type*} [RightShelf S] (e : S ≃▹ S) :
    toLeftMulEquiv S e = e.toLeft := by rfl

@[simp, grind =] theorem toLeftMulEquiv_symm_apply {S : Type*} [RightShelf S]
    (e : RightShelf.Left S ≃◃ RightShelf.Left S) (x : S) :
    (toLeftMulEquiv S).symm e x = (e (RightShelf.Left.ofVal x)).val := by rfl
end RightShelfEquiv
namespace RightShelf
/-- Round-trip right-shelf isomorphism `Shelf.RightMagma (RightShelf.Left S) ≃▹ S`. -/
def rightMagmaLeftEquiv (S : Type*) [RightShelf S] : Shelf.RightMagma (Left S) ≃▹ S :=
  ⟨⟨fun x ↦ x.val.val, fun x ↦ .ofVal (Left.ofVal x), fun _ ↦ rfl, fun _ ↦ rfl⟩, rfl⟩

@[simp, grind =] theorem rightMagmaLeftEquiv_apply {S : Type*} [RightShelf S]
    (x : Shelf.RightMagma (Left S)) : rightMagmaLeftEquiv S x = x.val.val := by rfl

@[simp, grind =] theorem rightMagmaLeftEquiv_symm_apply {S : Type*} [RightShelf S] (x : S) :
    (rightMagmaLeftEquiv S).symm x = Shelf.RightMagma.ofVal (Left.ofVal x) := by rfl
end RightShelf
end Quandle

namespace Shelf
/-- Round-trip left-shelf isomorphism `RightShelf.Left (Shelf.RightMagma S) ≃◃ S`. -/
def leftRightMagmaEquiv (S : Type*) [_root_.Shelf S] : RightShelf.Left (RightMagma S) ≃◃ S :=
  ⟨⟨fun x ↦ x.val.val, fun x ↦ .ofVal (RightMagma.ofVal x), fun _ ↦ rfl, fun _ ↦ rfl⟩, rfl⟩

@[simp, grind =] theorem leftRightMagmaEquiv_apply {S : Type*} [_root_.Shelf S]
    (x : RightShelf.Left (RightMagma S)) : leftRightMagmaEquiv S x = x.val.val := by rfl

@[simp, grind =] theorem leftRightMagmaEquiv_symm_apply {S : Type*} [_root_.Shelf S] (x : S) :
    (leftRightMagmaEquiv S).symm x = RightShelf.Left.ofVal (RightMagma.ofVal x) := by rfl

/-- `Shelf.RightMagma S` is trivial as a right-shelf iff `S` is trivial. -/
theorem isTrivial_rightMagma_iff (S : Type*) [_root_.Shelf S] :
    RightShelf.IsTrivial (RightMagma S) ↔ _root_.Shelf.IsTrivial S :=
  ⟨fun h x y ↦ congrArg RightMagma.val (h (.ofVal y) (.ofVal x)),
    fun h x y ↦ RightMagma.ext (h y.val x.val)⟩

/-- `Shelf.RightMagma S` is Latin as a right-shelf iff `S` is Latin. -/
theorem isLatin_rightMagma_iff (S : Type*) [_root_.Shelf S] :
    RightShelf.IsLatin (RightMagma S) ↔ _root_.Shelf.IsLatin S := by
  let e := RightMagma.equiv S; refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · have hfn : (· ◃ y) = e ∘ (RightMagma.ofVal y ▹ ·) ∘ e.symm := by ext x; simp [e]
    rw [hfn]; exact e.bijective.comp ((h (.ofVal y)).comp e.symm.bijective)
  · have hfn : (x ▹ ·) = e.symm ∘ (· ◃ x.val) ∘ e := by ext y; simp [e]
    rw [hfn]; exact e.symm.bijective.comp ((h x.val).comp e.bijective)

theorem isTrivial_left_iff (S : Type*) [RightShelf S] :
    _root_.Shelf.IsTrivial (RightShelf.Left S) ↔ RightShelf.IsTrivial S :=
  (isTrivial_rightMagma_iff _).symm.trans
    (RightShelf.isTrivial_congr (RightShelf.rightMagmaLeftEquiv S))

theorem isLatin_left_iff (S : Type*) [RightShelf S] :
    _root_.Shelf.IsLatin (RightShelf.Left S) ↔ RightShelf.IsLatin S :=
  (isLatin_rightMagma_iff _).symm.trans
    (RightShelf.isLatin_congr (RightShelf.rightMagmaLeftEquiv S))
end Shelf
namespace Rack
section
variable (R : Type*) [_root_.Rack R]
/-- `Shelf.RightMagma R` is involutory iff `R` is involutory. -/
theorem isInvolutory_rightMagma_iff :
    RightRack.IsInvolutory (Shelf.RightMagma R) ↔ _root_.Rack.IsInvolutory R :=
  ⟨fun h x y ↦ congrArg Shelf.RightMagma.val
      (RightRack.isInvolutory_iff.mp h (.ofVal y) (.ofVal x)),
    fun h ↦ RightRack.isInvolutory_iff.mpr fun x y ↦ Shelf.RightMagma.ext (h y.val x.val)⟩

/-- `Shelf.RightMagma R` is medial iff `R` is medial. -/
theorem isAbelian_rightMagma_iff :
    RightRack.IsAbelian (Shelf.RightMagma R) ↔ _root_.Rack.IsAbelian R :=
  ⟨fun h x y z w ↦ congrArg Shelf.RightMagma.val (h (.ofVal w) (.ofVal z) (.ofVal y) (.ofVal x)),
    fun h x y z w ↦ Shelf.RightMagma.ext (h w.val z.val y.val x.val)⟩

/-- `Shelf.RightMagma R` is faithful iff `R` is faithful. -/
theorem isFaithful_rightMagma_iff :
    RightRack.IsFaithful (Shelf.RightMagma R) ↔ _root_.Rack.IsFaithful R := by
  simp only [RightRack.isFaithful_iff, _root_.Rack.isFaithful_iff]
  exact ⟨fun h x y hxy ↦ congrArg Shelf.RightMagma.val
      (h (.ofVal x) (.ofVal y) fun z ↦ Shelf.RightMagma.ext (hxy z.val)),
    fun h x y hxy ↦ Shelf.RightMagma.ext
      (h x.val y.val fun z ↦ congrArg Shelf.RightMagma.val (hxy (.ofVal z)))⟩

/-- `Shelf.RightMagma R` is homogeneous iff `R` is homogeneous. -/
theorem isHomogeneous_rightMagma_iff :
    RightRack.IsHomogeneous (Shelf.RightMagma R) ↔ _root_.Rack.IsHomogeneous R := by
  simp only [RightRack.isHomogeneous_iff, _root_.Rack.isHomogeneous_iff]
  refine ⟨fun ⟨hne, htr⟩ ↦ ⟨hne.map Shelf.RightMagma.val, fun x y ↦ ?_⟩,
    fun ⟨hne, htr⟩ ↦ ⟨hne.map Shelf.RightMagma.ofVal, fun x y ↦ ?_⟩⟩
  · obtain ⟨α, hα⟩ := htr (.ofVal x) (.ofVal y)
    refine ⟨(ShelfEquiv.toRightShelfMulEquiv R).symm α, ?_⟩
    simpa [ShelfEquiv.toRightShelfMulEquiv_symm_apply] using congrArg Shelf.RightMagma.val hα
  · obtain ⟨α, hα⟩ := htr x.val y.val
    exact ⟨ShelfEquiv.toRightShelfEquiv α, Shelf.RightMagma.ext (by simpa using hα)⟩

/-- `Shelf.RightMagma R` is connected iff `R` is connected. -/
theorem isConnected_rightMagma_iff :
    RightRack.IsConnected (Shelf.RightMagma R) ↔ _root_.Rack.IsConnected R := by
  have hmap : Subgroup.map (ShelfEquiv.toRightShelfMulEquiv R).toMonoidHom
      (_root_.Rack.innerAutSubgroup R) =
      RightRack.innerAutSubgroup (Shelf.RightMagma R) := by
    rw [_root_.Rack.innerAutSubgroup_def, RightRack.innerAutSubgroup_def, MonoidHom.map_closure,
      ← Set.range_comp]
    congr 1; ext g; simp only [Set.mem_range, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      ShelfEquiv.toRightShelfMulEquiv_apply, ShelfEquiv.toRightShelfEquiv_innerAut]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨.ofVal x, hx⟩, fun ⟨y, hy⟩ ↦ ⟨y.val, hy⟩⟩
  simp only [RightRack.isConnected_iff, _root_.Rack.isConnected_iff]
  refine ⟨fun ⟨hne, htr⟩ ↦ ⟨hne.map Shelf.RightMagma.val, fun x y ↦ ?_⟩,
    fun ⟨hne, htr⟩ ↦ ⟨hne.map Shelf.RightMagma.ofVal, fun x y ↦ ?_⟩⟩
  · obtain ⟨⟨g', hg'⟩, hxy⟩ := htr (.ofVal x) (.ofVal y); rw [← hmap] at hg'
    obtain ⟨g, hg, rfl⟩ := hg'
    exact ⟨⟨g, hg⟩, by
      simpa [Subgroup.smul_def, RightShelfEquiv.smul_def] using
        congrArg Shelf.RightMagma.val hxy⟩
  · obtain ⟨⟨g, hg⟩, hxy⟩ := htr x.val y.val
    refine ⟨⟨ShelfEquiv.toRightShelfEquiv g, ?_⟩, Shelf.RightMagma.ext ?_⟩
    · rw [← hmap]; exact ⟨g, hg, rfl⟩
    · simpa [Subgroup.smul_def, RightShelfEquiv.smul_def] using hxy
end
private abbrev rml (R : Type*) [RightRack R] := RightShelf.rightMagmaLeftEquiv R
section
variable (R : Type*) [RightRack R]
theorem isInvolutory_left_iff :
    _root_.Rack.IsInvolutory (RightShelf.Left R) ↔ RightRack.IsInvolutory R :=
  (isInvolutory_rightMagma_iff _).symm.trans (RightRack.isInvolutory_congr (rml R))

theorem isAbelian_left_iff :
    _root_.Rack.IsAbelian (RightShelf.Left R) ↔ RightRack.IsAbelian R :=
  (isAbelian_rightMagma_iff _).symm.trans (RightRack.isAbelian_congr (rml R))

theorem isFaithful_left_iff :
    _root_.Rack.IsFaithful (RightShelf.Left R) ↔ RightRack.IsFaithful R :=
  (isFaithful_rightMagma_iff _).symm.trans (RightRack.isFaithful_congr (rml R))

theorem isHomogeneous_left_iff :
    _root_.Rack.IsHomogeneous (RightShelf.Left R) ↔ RightRack.IsHomogeneous R :=
  (isHomogeneous_rightMagma_iff _).symm.trans (RightRack.isHomogeneous_congr (rml R))

theorem isConnected_left_iff :
    _root_.Rack.IsConnected (RightShelf.Left R) ↔ RightRack.IsConnected R :=
  (isConnected_rightMagma_iff _).symm.trans (RightRack.isConnected_congr (rml R))
end
end Rack

end Bridges

/-! ### Canonical Right-Quandle Families and Concrete Witnesses -/

namespace Quandle
namespace RightQuandle
/-- Type wrapper equipping `X` with the trivial right-quandle `x ▹ y = x`. -/
@[ext] structure Trivial (X : Type*) where
  /-- Wraps `x : X` into `RightQuandle.Trivial X`. -/ ofVal ::
  /-- Extracts the underlying element of `X`. -/ val : X
namespace Trivial
variable {X Y : Type*}
@[simp] theorem val_ofVal (x : X) : (ofVal x).val = x := rfl

@[simp] theorem ofVal_val (x : Trivial X) : ofVal x.val = x := rfl

/-- Canonical bijection between `RightQuandle.Trivial X` and `X`. -/
def equiv (X : Type*) : Trivial X ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Nonempty. -/ instance instNonempty [h : Nonempty X] : Nonempty (Trivial X) := h.map ofVal

/-- Inhabited. -/ instance instInhabited [Inhabited X] : Inhabited (Trivial X) := ⟨ofVal default⟩

/-- Subsingleton. -/ instance instSubsingleton [Subsingleton X] :
    Subsingleton (Trivial X) := (equiv X).injective.subsingleton

/-- Nontrivial. -/ instance instNontrivial [Nontrivial X] :
    Nontrivial (Trivial X) := (equiv X).symm.injective.nontrivial

/-- Finite. -/ instance instFinite [Finite X] : Finite (Trivial X) :=
  Finite.of_equiv X (equiv X).symm

/-- Fintype. -/ instance instFintype [Fintype X] : Fintype (Trivial X) :=
  Fintype.ofEquiv X (equiv X).symm

/-- Decidable equality. -/ instance instDecidableEq [DecidableEq X] :
    DecidableEq (Trivial X) := (equiv X).decidableEq

/-- Trivial right-quandle structure (`x ▹ y = x`, `x ▹⁻¹ y = x`). -/
instance instRightQuandle : RightQuandle (Trivial X) where
  actRight x _ := x; self_distrib_right := rfl
  invActRight x _ := x; left_inv_right _ _ := rfl; right_inv_right _ _ := rfl; fix_right := rfl

@[simp, grind =] theorem actRight_eq (x y : Trivial X) : x ▹ y = x := by rfl

@[simp, grind =] theorem invActRight_eq (x y : Trivial X) : x ▹⁻¹ y = x := by rfl

/-- Functorial action of `RightQuandle.Trivial` on maps. -/
def map (f : X → Y) : Trivial X →▹ Trivial Y := ⟨fun x ↦ ofVal (f x.val), rfl⟩

@[simp, grind =] theorem map_apply (f : X → Y) (x : Trivial X) :
    map f x = ofVal (f x.val) := by rfl

/-- Functorial action of `RightQuandle.Trivial` on equivalences. -/
def mapEquiv (e : X ≃ Y) : Trivial X ≃▹ Trivial Y :=
  { (equiv X).trans (e.trans (equiv Y).symm) with map_act' := rfl }

@[simp, grind =] theorem mapEquiv_apply (e : X ≃ Y) (x : Trivial X) :
    mapEquiv e x = ofVal (e x.val) := by rfl

@[simp, grind =] theorem mapEquiv_symm_apply (e : X ≃ Y) (y : Trivial Y) :
    (mapEquiv e).symm y = ofVal (e.symm y.val) := by rfl

/-- Canonical isomorphism `RightShelf.Left (RightQuandle.Trivial X) ≃◃ Shelf.Trivial X`. -/
def toLeftEquiv (X : Type*) : RightShelf.Left (Trivial X) ≃◃ _root_.Shelf.Trivial X :=
  ⟨⟨fun x ↦ .ofVal x.val.val, fun y ↦ .ofVal (ofVal y.val), fun _ ↦ rfl, fun _ ↦ rfl⟩, rfl⟩

@[simp, grind =] theorem toLeftEquiv_apply (x : RightShelf.Left (Trivial X)) :
    toLeftEquiv X x = _root_.Shelf.Trivial.ofVal x.val.val := by rfl

@[simp, grind =] theorem toLeftEquiv_symm_apply (y : _root_.Shelf.Trivial X) :
    (toLeftEquiv X).symm y = RightShelf.Left.ofVal (ofVal y.val) := by rfl
end Trivial
/-- `RightQuandle.Trivial X` is faithful iff `Subsingleton X`. -/
theorem isFaithful_trivial_iff_subsingleton {X : Type*} :
    RightRack.IsFaithful (Trivial X) ↔ Subsingleton X := by
  simpa only [← Rack.isFaithful_left_iff,
    _root_.Rack.isFaithful_congr (Trivial.toLeftEquiv X)] using
    _root_.Rack.isFaithful_trivial_iff_subsingleton (X := X)

/-- `RightQuandle.Trivial X` is connected iff `Nonempty X ∧ Subsingleton X`. -/
theorem isConnected_trivial_iff {X : Type*} :
    RightRack.IsConnected (Trivial X) ↔ Nonempty X ∧ Subsingleton X := by
  simpa only [← Rack.isConnected_left_iff,
    _root_.Rack.isConnected_congr (Trivial.toLeftEquiv X)] using
    _root_.Rack.isConnected_trivial_iff (X := X)

/-- Type wrapper for the $n$-fold right conjugation quandle `x ▹ y = y^(-n) * x * y^n`. -/
@[ext] structure ConjN (n : ℤ) (G : Type*) where
  /-- Wraps `g : G` into `RightQuandle.ConjN n G`. -/ ofVal ::
  /-- Extracts the underlying element of `G`. -/ val : G
namespace ConjN
@[simp] theorem val_ofVal {n : ℤ} {G : Type*} (g : G) : (ofVal g : ConjN n G).val = g := rfl

@[simp] theorem ofVal_val {n : ℤ} {G : Type*} (x : ConjN n G) : ofVal x.val = x := rfl

/-- Nonempty. -/ instance instNonempty {n : ℤ} {G : Type*} [h : Nonempty G] :
    Nonempty (ConjN n G) := h.map ofVal

/-- Inhabited. -/ instance instInhabited {n : ℤ} {G : Type*} [One G] :
    Inhabited (ConjN n G) := ⟨ofVal 1⟩

/-- Right $n$-fold conjugation quandle on `ConjN n G`. -/
instance instRightQuandle (n : ℤ) {G : Type*} [Group G] : RightQuandle (ConjN n G) where
  actRight x y := ofVal (y.val ^ (-n) * x.val * y.val ^ n)
  invActRight x y := ofVal (y.val ^ n * x.val * y.val ^ (-n))
  self_distrib_right {x y z} := ConjN.ext <| by
    dsimp; rw [show z.val ^ n = (z.val ^ (-n))⁻¹ by group, conj_zpow, conj_zpow]; group
  left_inv_right _ _ := ConjN.ext (by dsimp; group)
  right_inv_right _ _ := ConjN.ext (by dsimp; group); fix_right := ConjN.ext (by dsimp; group)

@[simp, grind =] theorem actRight_eq {n : ℤ} {G : Type*} [Group G] (x y : ConjN n G) :
    x ▹ y = ofVal (y.val ^ (-n) * x.val * y.val ^ n) := rfl

@[simp, grind =] theorem invActRight_eq {n : ℤ} {G : Type*} [Group G] (x y : ConjN n G) :
    x ▹⁻¹ y = ofVal (y.val ^ n * x.val * y.val ^ (-n)) := rfl
end ConjN
/-- Type wrapper equipping `G` with the right conjugation quandle `x ▹ y = y⁻¹ * x * y`. -/
@[ext] structure Conj (G : Type*) where
  /-- Wraps `g : G` into `RightQuandle.Conj G`. -/ ofVal ::
  /-- Extracts the underlying element of `G`. -/ val : G
namespace Conj
@[simp] theorem val_ofVal {G : Type*} (g : G) : (ofVal g : Conj G).val = g := rfl

@[simp] theorem ofVal_val {G : Type*} (x : Conj G) : ofVal x.val = x := rfl

/-- Nonempty. -/ instance instNonempty {G : Type*} [h : Nonempty G] :
    Nonempty (Conj G) := h.map ofVal

/-- Inhabited. -/ instance instInhabited {G : Type*} [One G] : Inhabited (Conj G) := ⟨ofVal 1⟩

/-- Right conjugation quandle on `RightQuandle.Conj G` (`x ▹ y = y⁻¹ * x * y`). -/
instance instRightQuandle {G : Type*} [Group G] : RightQuandle (Conj G) where
  actRight x y := ofVal (y.val⁻¹ * x.val * y.val)
  invActRight x y := ofVal (y.val * x.val * y.val⁻¹)
  self_distrib_right := Conj.ext (by dsimp; group); left_inv_right _ _ := Conj.ext (by dsimp; group)
  right_inv_right _ _ := Conj.ext (by dsimp; group); fix_right := Conj.ext (by dsimp; group)

@[simp, grind =] theorem actRight_eq {G : Type*} [Group G] (x y : Conj G) :
    x ▹ y = ofVal (y.val⁻¹ * x.val * y.val) := rfl

@[simp, grind =] theorem invActRight_eq {G : Type*} [Group G] (x y : Conj G) :
    x ▹⁻¹ y = ofVal (y.val * x.val * y.val⁻¹) := rfl
end Conj
/-- Canonical isomorphism `RightQuandle.ConjN 1 G ≃▹ RightQuandle.Conj G`. -/
def conjNOneEquivConj (G : Type*) [Group G] : ConjN 1 G ≃▹ Conj G :=
  ⟨⟨fun x ↦ .ofVal x.val, fun y ↦ .ofVal y.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun {x y} ↦ by ext; simp⟩

/-- Canonical isomorphism `RightQuandle.ConjN 0 G ≃▹ RightQuandle.Trivial G`. -/
def conjNZeroEquivTrivial (G : Type*) [Group G] : ConjN 0 G ≃▹ Trivial G :=
  ⟨⟨fun x ↦ .ofVal x.val, fun y ↦ .ofVal y.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun {x y} ↦ by ext; simp⟩

/-- Inversion isomorphism `RightQuandle.Conj G ≃▹ Shelf.RightMagma (Quandle.Conj G)`. -/
def conjEquivRightMagma (G : Type*) [Group G] :
    Conj G ≃▹ Shelf.RightMagma (_root_.Quandle.Conj G) :=
  ⟨⟨fun x ↦ .ofVal (x.val⁻¹ : _root_.Quandle.Conj G), fun y ↦ .ofVal ((y.val : G)⁻¹),
    fun x ↦ Conj.ext (inv_inv x.val), fun y ↦ Shelf.RightMagma.ext (inv_inv (y.val : G))⟩,
    fun {x y} ↦ Shelf.RightMagma.ext (by simp [_root_.Quandle.conj_act_eq_conj]; group)⟩

/-- Type wrapper equipping `G` with the right core quandle `x ▹ y = y * x⁻¹ * y`. -/
@[ext] structure Core (G : Type*) where
  /-- Wraps `g : G` into `RightQuandle.Core G`. -/ ofVal ::
  /-- Extracts the underlying element of `G`. -/ val : G
namespace Core
@[simp] theorem val_ofVal {G : Type*} (g : G) : (ofVal g : Core G).val = g := rfl

@[simp] theorem ofVal_val {G : Type*} (x : Core G) : ofVal x.val = x := rfl

/-- Nonempty. -/ instance instNonempty {G : Type*} [h : Nonempty G] :
    Nonempty (Core G) := h.map ofVal

/-- Inhabited. -/ instance instInhabited {G : Type*} [One G] : Inhabited (Core G) := ⟨ofVal 1⟩

/-- Right Takasaki--Joyce core quandle on `RightQuandle.Core G` (`x ▹ y = y * x⁻¹ * y`). -/
instance instRightQuandle {G : Type*} [Group G] : RightQuandle (Core G) where
  actRight x y := ofVal (y.val * x.val⁻¹ * y.val)
  invActRight x y := ofVal (y.val * x.val⁻¹ * y.val)
  self_distrib_right := Core.ext (by dsimp; group); left_inv_right _ _ := Core.ext (by dsimp; group)
  right_inv_right _ _ := Core.ext (by dsimp; group); fix_right := Core.ext (by dsimp; group)

@[simp, grind =] theorem actRight_eq {G : Type*} [Group G] (x y : Core G) :
    x ▹ y = ofVal (y.val * x.val⁻¹ * y.val) := rfl

@[simp, grind =] theorem invActRight_eq {G : Type*} [Group G] (x y : Core G) :
    x ▹⁻¹ y = ofVal (y.val * x.val⁻¹ * y.val) := rfl
end Core
/-- Canonical isomorphism `RightQuandle.Core G ≃▹ Shelf.RightMagma (Quandle.Core G)`. -/
def coreEquivRightMagma (G : Type*) [Group G] :
    Core G ≃▹ Shelf.RightMagma (_root_.Quandle.Core G) :=
  ⟨⟨fun x ↦ .ofVal (_root_.Quandle.Core.ofVal x.val), fun y ↦ .ofVal y.val.val,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, rfl⟩

/-- For every group `G`, `RightQuandle.Core G` is involutory. -/
theorem isInvolutory_core {G : Type*} [Group G] : RightRack.IsInvolutory (Core G) :=
  RightRack.isInvolutory_iff.mpr fun _ _ ↦ Core.ext (by dsimp; group)

/-- Type wrapper equipping `A` with the additive right core quandle `x ▹ y = y - x + y`. -/
@[ext] structure AddCore (A : Type*) where
  /-- Wraps `a : A` into `RightQuandle.AddCore A`. -/ ofVal ::
  /-- Extracts the underlying element of `A`. -/ val : A
namespace AddCore
@[simp] theorem val_ofVal {A : Type*} (a : A) : (ofVal a : AddCore A).val = a := rfl

@[simp] theorem ofVal_val {A : Type*} (x : AddCore A) : ofVal x.val = x := rfl

/-- Nonempty. -/ instance instNonempty {A : Type*} [h : Nonempty A] :
    Nonempty (AddCore A) := h.map ofVal

/-- Inhabited. -/ instance instInhabited {A : Type*} [Zero A] : Inhabited (AddCore A) := ⟨ofVal 0⟩

/-- Additive right core quandle on `RightQuandle.AddCore A` (`x ▹ y = y - x + y`). -/
instance instRightQuandle {A : Type*} [AddGroup A] : RightQuandle (AddCore A) where
  actRight x y := ofVal (y.val - x.val + y.val); invActRight x y := ofVal (y.val - x.val + y.val)
  self_distrib_right := AddCore.ext (by dsimp; simp [sub_eq_add_neg, add_assoc])
  left_inv_right _ _ := AddCore.ext (by dsimp; simp [sub_eq_add_neg, add_assoc])
  right_inv_right _ _ := AddCore.ext (by dsimp; simp [sub_eq_add_neg, add_assoc])
  fix_right := AddCore.ext (by simp [sub_self])

@[simp, grind =] theorem actRight_eq {A : Type*} [AddGroup A] (x y : AddCore A) :
    x ▹ y = ofVal (y.val - x.val + y.val) := rfl

@[simp, grind =] theorem invActRight_eq {A : Type*} [AddGroup A] (x y : AddCore A) :
    x ▹⁻¹ y = ofVal (y.val - x.val + y.val) := rfl
end AddCore
/-- Type wrapper for the right generalized Alexander quandle `x ▹ y = φ (x * y⁻¹) * y`. -/
@[ext] structure GenAlex (G : Type*) [Group G] (φ : MulAut G) where
  /-- Wraps `g : G` into `RightQuandle.GenAlex G φ`. -/ ofVal ::
  /-- Extracts the underlying element of `G`. -/ val : G
namespace GenAlex
variable {G : Type*} [Group G]
@[simp] theorem val_ofVal {φ : MulAut G} (g : G) : (ofVal g : GenAlex G φ).val = g := rfl

@[simp] theorem ofVal_val {φ : MulAut G} (x : GenAlex G φ) : ofVal x.val = x := rfl

/-- Nonempty. -/ instance instNonempty (φ : MulAut G) : Nonempty (GenAlex G φ) := ⟨ofVal 1⟩

/-- Inhabited. -/ instance instInhabited (φ : MulAut G) : Inhabited (GenAlex G φ) := ⟨ofVal 1⟩

/-- Right generalized Alexander quandle on `RightQuandle.GenAlex G φ`. -/
instance instRightQuandle (φ : MulAut G) : RightQuandle (GenAlex G φ) where
  actRight x y := ofVal (φ (x.val * y.val⁻¹) * y.val)
  invActRight x y := ofVal (φ.symm (x.val * y.val⁻¹) * y.val)
  self_distrib_right {x y z} := GenAlex.ext <| by
    have h : φ (x.val * z.val⁻¹) * z.val * (φ (y.val * z.val⁻¹) * z.val)⁻¹ =
        φ (x.val * y.val⁻¹) := by
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, ← map_inv, ← map_mul]; congr 1; group
    dsimp; rw [h, mul_assoc (φ (x.val * y.val⁻¹)) y.val z.val⁻¹, map_mul, mul_assoc]
  left_inv_right y x := GenAlex.ext (by dsimp; simp)
  right_inv_right y x := GenAlex.ext (by dsimp; simp)
  fix_right {x} := GenAlex.ext <| by dsimp; rw [mul_inv_cancel, map_one, one_mul]

@[simp, grind =] theorem actRight_eq {φ : MulAut G} (x y : GenAlex G φ) :
    x ▹ y = ofVal (φ (x.val * y.val⁻¹) * y.val) := rfl

@[simp, grind =] theorem invActRight_eq {φ : MulAut G} (x y : GenAlex G φ) :
    x ▹⁻¹ y = ofVal (φ.symm (x.val * y.val⁻¹) * y.val) := rfl
end GenAlex
/-- Canonical isomorphism `RightQuandle.GenAlex G φ ≃▹ Shelf.RightMagma (Quandle.GenAlexander G φ)`.
-/
def genAlexEquivRightMagma (G : Type*) [Group G] (φ : MulAut G) :
    GenAlex G φ ≃▹ Shelf.RightMagma (_root_.Quandle.GenAlexander G φ) :=
  ⟨⟨fun x ↦ .ofVal (.ofVal x.val), fun y ↦ .ofVal y.val.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, rfl⟩

/-- Type wrapper equipping `ZMod n` with the right dihedral quandle `x ▹ y = 2 * y - x`. -/
@[ext] structure Dihedral (n : ℕ) where
  /-- Wraps a residue class in `ZMod n` into `RightQuandle.Dihedral n`. -/ ofZMod ::
  /-- Underlying residue class in `ZMod n`. -/ toZMod : ZMod n
namespace Dihedral
@[simp] theorem toZMod_ofZMod {n : ℕ} (x : ZMod n) : toZMod (ofZMod x) = x := rfl

@[simp] theorem ofZMod_toZMod {n : ℕ} (x : Dihedral n) : ofZMod (toZMod x) = x := rfl

/-- Canonical bijection between `RightQuandle.Dihedral n` and `ZMod n`. -/
def equivZMod (n : ℕ) : Dihedral n ≃ ZMod n := ⟨toZMod, ofZMod, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Nonempty. -/ instance instNonempty (n : ℕ) : Nonempty (Dihedral n) := ⟨ofZMod 0⟩

/-- Inhabited. -/ instance instInhabited (n : ℕ) : Inhabited (Dihedral n) := ⟨ofZMod 0⟩

/-- Nontrivial. -/ instance instNontrivial {n : ℕ} [Fact (1 < n)] :
    Nontrivial (Dihedral n) := (equivZMod n).symm.injective.nontrivial

/-- Fintype. -/ instance instFintype (n : ℕ) [NeZero n] : Fintype (Dihedral n) :=
  Fintype.ofEquiv (ZMod n) (equivZMod n).symm

/-- Decidable equality. -/ instance instDecidableEq (n : ℕ) : DecidableEq (Dihedral n) :=
  (equivZMod n).decidableEq

/-- Right dihedral quandle structure on `RightQuandle.Dihedral n` (`x ▹ y = 2 * y - x`). -/
instance instRightQuandle (n : ℕ) : RightQuandle (Dihedral n) where
  actRight x y := ofZMod (2 * y.toZMod - x.toZMod)
  invActRight x y := ofZMod (2 * y.toZMod - x.toZMod)
  self_distrib_right := Dihedral.ext (by dsimp; ring)
  left_inv_right _ _ := Dihedral.ext (by dsimp; ring)
  right_inv_right _ _ := Dihedral.ext (by dsimp; ring); fix_right := Dihedral.ext (by dsimp; ring)

@[simp, grind =] theorem toZMod_actRight {n : ℕ} (x y : Dihedral n) :
    toZMod (x ▹ y) = 2 * toZMod y - toZMod x := rfl

@[simp, grind =] theorem toZMod_invActRight {n : ℕ} (x y : Dihedral n) :
    toZMod (x ▹⁻¹ y) = 2 * toZMod y - toZMod x := rfl

@[simp, grind =] theorem ofZMod_actRight {n : ℕ} (x y : ZMod n) :
    ofZMod x ▹ ofZMod y = ofZMod (2 * y - x) := rfl

@[simp, grind =] theorem ofZMod_invActRight {n : ℕ} (x y : ZMod n) :
    ofZMod x ▹⁻¹ ofZMod y = ofZMod (2 * y - x) := rfl
end Dihedral
/-- Canonical isomorphism `RightQuandle.Dihedral n ≃▹ Shelf.RightMagma (Quandle.Dihedral n)`. -/
def dihedralEquivRightMagma (n : ℕ) :
    Dihedral n ≃▹ Shelf.RightMagma (_root_.Quandle.Dihedral n) :=
  ⟨⟨fun x ↦ .ofVal (.ofZMod x.toZMod), fun y ↦ .ofZMod y.val.toZMod,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun {x y} ↦ by ext; simp⟩

/-- Canonical isomorphism `RightQuandle.AddCore (ZMod n) ≃▹ RightQuandle.Dihedral n`. -/
def addCoreZModEquivDihedral (n : ℕ) : AddCore (ZMod n) ≃▹ Dihedral n :=
  ⟨⟨fun x ↦ .ofZMod x.val, fun y ↦ .ofVal y.toZMod, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun {x y} ↦ Dihedral.ext (by dsimp; ring)⟩

/-- Every `RightQuandle.Dihedral n` is involutory. -/
theorem isInvolutory_dihedral (n : ℕ) : RightRack.IsInvolutory (Dihedral n) :=
  RightRack.isInvolutory_iff.mpr fun _ _ ↦ Dihedral.ext <| by simp

/-- Every `RightQuandle.Dihedral n` is medial. -/
theorem isAbelian_dihedral (n : ℕ) : RightRack.IsAbelian (Dihedral n) :=
  RightRack.isAbelian_iff.mpr fun _ _ _ _ ↦ Dihedral.ext <| by simp; ring

/-- For every odd `n : ℕ`, `RightQuandle.Dihedral n` is connected. -/
theorem isConnected_dihedral_of_odd {n : ℕ} (hn : Odd n) : RightRack.IsConnected (Dihedral n) := by
  simpa only [← Rack.isConnected_rightMagma_iff,
    ← RightRack.isConnected_congr (dihedralEquivRightMagma n)] using
    _root_.Quandle.isConnected_dihedral_of_odd hn

/-- The three-element dihedral right-quandle `RightQuandle.Dihedral 3` is connected. -/
theorem isConnected_dihedral_three :
    RightRack.IsConnected (Dihedral 3) := isConnected_dihedral_of_odd ⟨1, rfl⟩

/-- Parity homomorphism `RightQuandle.Dihedral 4 →▹ RightQuandle.Trivial (ZMod 2)`. -/
def dihedralFourParityHom : Dihedral 4 →▹ Trivial (ZMod 2) :=
  ⟨fun x ↦ .ofVal ((Dihedral.toZMod x).val : ZMod 2), fun {x y} ↦ by
    ext; simp only [Trivial.actRight_eq, Dihedral.toZMod_actRight]
    generalize Dihedral.toZMod x = a, Dihedral.toZMod y = b; revert a b; decide⟩

/-- `RightQuandle.dihedralFourParityHom` is surjective onto `RightQuandle.Trivial (ZMod 2)`. -/
theorem surjective_dihedralFourParityHom : Function.Surjective dihedralFourParityHom := fun u ↦ by
  rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) u.val with hu | hu
  · exact ⟨.ofZMod 0, Trivial.ext ((by decide : (((0 : ZMod 4).val : ZMod 2) = 0)).trans hu.symm)⟩
  · exact ⟨.ofZMod 1, Trivial.ext ((by decide : (((1 : ZMod 4).val : ZMod 2) = 1)).trans hu.symm)⟩

/-- `RightQuandle.Dihedral 4` is not connected (`x ▹ y` preserves parity modulo `2`). -/
theorem not_isConnected_dihedral_four : ¬ RightRack.IsConnected (Dihedral 4) := fun h ↦
  not_subsingleton (ZMod 2)
    (isConnected_trivial_iff.mp (h.of_surjective _ surjective_dihedralFourParityHom)).2

/-- `RightQuandle.Conj (Equiv.Perm (Fin 3))` is not involutory. -/
theorem not_isInvolutory_conj_perm_fin3 : ¬ RightRack.IsInvolutory (Conj (Equiv.Perm (Fin 3))) := by
  rw [RightRack.isInvolutory_iff]; intro h; have hct := congrArg Conj.val
    (h (.ofVal (Equiv.swap (0 : Fin 3) 1)) (.ofVal (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)))
  simp only [Conj.actRight_eq, Conj.val_ofVal] at hct; exact absurd hct (by decide)
end RightQuandle
end Quandle

end PaperLib

end
