module

public import PaperLib.Algebra.Quandle.Basic

/-!
# Good Involutions, Symmetric Racks, Symmetric Quandles, and Morphisms

This module develops the algebraic foundations of Kamada--Oshiro symmetric racks and symmetric
quandles in Mathlib's left-acting convention `y ◃ x` (matching the right-acting convention
`x * y` via `(y, x) ↦ y ◃ x`): the good involution predicate `Rack.IsGoodInvolution`, the bundled
typeclasses `Quandle.SymmetricRack` and `Quandle.SymmetricQuandle`, constructions on opposites,
binary and indexed Cartesian products, and `PUnit`, bundled homomorphisms `Quandle.SymRackHom` and
equivalences `Quandle.SymRackEquiv` (including automorphism groups and evaluation actions), and
homogeneity and trivial involutions.

## Main declarations

- `Rack.IsGoodInvolution`, `Rack.isGoodInvolution_def`, `Rack.isGoodInvolution_iff`,
  `Rack.IsGoodInvolution.involution`, `Rack.IsGoodInvolution.symm_invAct`,
  `Rack.IsGoodInvolution.symm_invAct_eq_act`, `Rack.IsGoodInvolution.symm_act_symm`,
  `Rack.isGoodInvolution_id_iff_isInvolutory`: good involution predicate and derived identities.
- `Quandle.SymmetricRack`, `Quandle.SymmetricQuandle`, `Quandle.SymmetricRack.ofGoodInvolution`,
  `Quandle.SymmetricQuandle.ofGoodInvolution`, `Quandle.SymmetricRack.symmEquiv`: symmetric rack
  and symmetric quandle typeclasses and API.
- `Quandle.SymmetricRack.instOpposite`, `Quandle.SymmetricQuandle.instOppositeQuandle`,
  `Quandle.SymmetricRack.instProd`, `Quandle.SymmetricQuandle.instProdQuandle`,
  `Quandle.SymmetricRack.instPi`, `Quandle.SymmetricQuandle.instPiQuandle`,
  `Quandle.SymmetricQuandle.instPUnit`: opposite, product, and singleton instances.
- `Quandle.SymRackHom`, `Quandle.SymRackHom.fst`, `Quandle.SymRackHom.snd`,
  `Quandle.SymRackHom.prod`, `Quandle.SymRackHom.piEval`, `Quandle.SymRackHom.pi`,
  `Quandle.SymRackEquiv`, `Quandle.SymRackEquiv.ofBijective`, `Quandle.SymRackEquiv.instGroup`,
  `Quandle.SymRackEquiv.toPermHom`, `Quandle.SymRackEquiv.instMulAction`: symmetric rack
  morphisms, equivalences, product universal properties, and automorphism groups.
- `Quandle.SymmetricRack.IsHomogeneous`, `Quandle.SymmetricRack.IsHomogeneous.rack`,
  `Quandle.SymmetricRack.isHomogeneous_congr`, `Quandle.SymmetricRack.IsTrivialSymm`,
  `Quandle.SymmetricRack.IsTrivialSymm.isInvolutory`: homogeneity and trivial good involutions.

## References

* Biswadeep Karmakar, Deepanshi Saraf, Mahender Singh, *Generalized (co)homology of symmetric
  quandles over homogeneous Beck modules*, arXiv:2401.14143 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped Quandles

/-! ### Good Involutions on Racks -/

namespace Rack

/-- A map `symm : R → R` on a rack `R` is a **good involution** if for all `x y : R`:
(S1) `symm (symm x) = x`, (S2) `symm (y ◃ x) = y ◃ symm x`, and (S3) `symm y ◃ x = y ◃⁻¹ x`. -/
@[expose] def IsGoodInvolution {R : Type*} [Rack R] (symm : R → R) : Prop :=
  (∀ x : R, symm (symm x) = x) ∧
    (∀ x y : R, symm (y ◃ x) = y ◃ symm x) ∧
    (∀ x y : R, symm y ◃ x = y ◃⁻¹ x)

/-- Definitional unfolding of `Rack.IsGoodInvolution`. -/
theorem isGoodInvolution_def {R : Type*} [Rack R] (symm : R → R) :
    IsGoodInvolution symm =
      ((∀ x : R, symm (symm x) = x) ∧
        (∀ x y : R, symm (y ◃ x) = y ◃ symm x) ∧
        (∀ x y : R, symm y ◃ x = y ◃⁻¹ x)) := rfl

/-- Characterization of `Rack.IsGoodInvolution` via axioms (S1), (S2), and (S3). -/
@[simp, grind =]
theorem isGoodInvolution_iff {R : Type*} [Rack R] (symm : R → R) :
    IsGoodInvolution symm ↔
      (∀ x : R, symm (symm x) = x) ∧
        (∀ x y : R, symm (y ◃ x) = y ◃ symm x) ∧
        (∀ x y : R, symm y ◃ x = y ◃⁻¹ x) := Iff.rfl

namespace IsGoodInvolution
variable {R : Type*} [Rack R] {symm : R → R}
/-- Axiom (S1): a good involution satisfies `symm (symm x) = x`. -/
theorem involution (h : IsGoodInvolution symm) (x : R) : symm (symm x) = x := h.1 x

/-- A good involution is an involution in the sense of `Function.Involutive`. -/
theorem involutive (h : IsGoodInvolution symm) : Function.Involutive symm := h.1

/-- Axiom (S2): a good involution commutes with left rack actions `symm (y ◃ x) = y ◃ symm x`. -/
theorem symm_act (h : IsGoodInvolution symm) (x y : R) : symm (y ◃ x) = y ◃ symm x := h.2.1 x y

/-- Axiom (S3): acting by `symm y` equals inverse left action `y ◃⁻¹ x`. -/
theorem symm_act_eq_invAct (h : IsGoodInvolution symm) (x y : R) : symm y ◃ x = y ◃⁻¹ x :=
  h.2.2 x y

/-- A good involution commutes with inverse left rack actions `symm (y ◃⁻¹ x) = y ◃⁻¹ symm x`. -/
theorem symm_invAct (h : IsGoodInvolution symm) (x y : R) :
    symm (y ◃⁻¹ x) = y ◃⁻¹ symm x := by
  rw [← left_cancel y, ← h.symm_act, act_invAct_eq, act_invAct_eq]

/-- Inverse action by `symm y` recovers the forward left action `y ◃ x`. -/
theorem symm_invAct_eq_act (h : IsGoodInvolution symm) (x y : R) : symm y ◃⁻¹ x = y ◃ x := by
  rw [← h.symm_act_eq_invAct x (symm y), h.involution y]

/-- Every good involution is bijective. -/
protected theorem bijective (h : IsGoodInvolution symm) : Function.Bijective symm :=
  h.involutive.bijective

/-- Every good involution is injective. -/
protected theorem injective (h : IsGoodInvolution symm) : Function.Injective symm :=
  h.involutive.injective

/-- Every good involution is surjective. -/
protected theorem surjective (h : IsGoodInvolution symm) : Function.Surjective symm :=
  h.involutive.surjective

/-- Conjugating the action by `symm` yields `symm y ◃ symm x = symm (y ◃⁻¹ x)`. -/
theorem symm_act_symm (h : IsGoodInvolution symm) (x y : R) :
    symm y ◃ symm x = symm (y ◃⁻¹ x) := by
  rw [h.symm_act_eq_invAct, h.symm_invAct]
end IsGoodInvolution

/-- The identity map on a rack `R` is a good involution if and only if `R` is involutory. -/
theorem isGoodInvolution_id_iff_isInvolutory {R : Type*} [Rack R] :
    IsGoodInvolution (_root_.id : R → R) ↔ IsInvolutory R := by
  rw [isGoodInvolution_iff, isInvolutory_iff_invAct_eq_act]
  exact ⟨fun ⟨_, _, h3⟩ x y ↦ (h3 y x).symm,
    fun h ↦ ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun x y ↦ (h y x).symm⟩⟩

end Rack

namespace Quandle

/-! ### `Quandle.SymmetricRack` and `Quandle.SymmetricQuandle` Typeclasses -/

/-- A **symmetric rack** is a rack `R` equipped with a good involution `symm : R → R` satisfying
(S1) `symm (symm x) = x`, (S2) `symm (y ◃ x) = y ◃ symm x`, and (S3) `symm y ◃ x = y ◃⁻¹ x`. -/
class SymmetricRack (R : Type*) extends Rack R where
  /-- Good involution on `R`. -/
  symm : R → R
  /-- Axiom (S1): `symm (symm x) = x`. -/
  symm_symm' : ∀ x : R, symm (symm x) = x
  /-- Axiom (S2): `symm (y ◃ x) = y ◃ symm x`. -/
  symm_act' : ∀ x y : R, symm (y ◃ x) = y ◃ symm x
  /-- Axiom (S3): `symm y ◃ x = y ◃⁻¹ x`. -/
  symm_act_eq_invAct' : ∀ x y : R, symm y ◃ x = y ◃⁻¹ x

/-- A **symmetric quandle** is a quandle equipped with a good involution (simultaneously a
`Quandle` and a `Quandle.SymmetricRack` over the same underlying `Rack`). -/
class SymmetricQuandle (Q : Type*) extends _root_.Quandle Q, SymmetricRack Q

namespace SymmetricRack

/-- Constructs a `Quandle.SymmetricRack R` instance from an existing `[Rack R]` and a map
`symm : R → R` satisfying `Rack.IsGoodInvolution symm`. -/
@[expose, instance_reducible]
def ofGoodInvolution {R : Type*} [Rack R] (symm : R → R) (h : Rack.IsGoodInvolution symm) :
    SymmetricRack R where
  symm := symm
  symm_symm' := h.involution
  symm_act' := h.symm_act
  symm_act_eq_invAct' := h.symm_act_eq_invAct

/-- Extracting `SymmetricRack.symm` from `SymmetricRack.ofGoodInvolution symm h` returns `symm`. -/
@[simp] theorem ofGoodInvolution_symm {R : Type*} [Rack R] (symm : R → R)
    (h : Rack.IsGoodInvolution symm) :
    @SymmetricRack.symm R (ofGoodInvolution symm h) = symm := rfl

/-- The good involution `SymmetricRack.symm` on `R` satisfies `Rack.IsGoodInvolution`. -/
theorem isGoodInvolution (R : Type*) [SymmetricRack R] :
    Rack.IsGoodInvolution (symm : R → R) :=
  ⟨symm_symm', symm_act', symm_act_eq_invAct'⟩

section API

variable {R : Type*} [SymmetricRack R]

/-- Double application of `symm` is the identity. -/
@[simp, grind =] theorem symm_symm (x : R) : symm (symm x) = x := symm_symm' x

/-- `symm` commutes with forward left rack actions. -/
@[simp, grind =] theorem symm_act (x y : R) : symm (y ◃ x) = y ◃ symm x := symm_act' x y

/-- Left action by `symm y` equals inverse left action by `y`. -/
@[simp, grind =] theorem symm_act_eq_invAct (x y : R) : symm y ◃ x = y ◃⁻¹ x :=
  symm_act_eq_invAct' x y

/-- `symm` commutes with inverse left rack actions. -/
@[simp, grind =] theorem symm_invAct (x y : R) : symm (y ◃⁻¹ x) = y ◃⁻¹ symm x :=
  (isGoodInvolution R).symm_invAct x y

/-- Inverse left action by `symm y` equals forward left action by `y`. -/
@[simp, grind =] theorem symm_invAct_eq_act (x y : R) : symm y ◃⁻¹ x = y ◃ x :=
  (isGoodInvolution R).symm_invAct_eq_act x y

/-- Conjugating the action by `symm` satisfies `symm y ◃ symm x = symm (y ◃⁻¹ x)`. -/
theorem symm_act_symm (x y : R) : symm y ◃ symm x = symm (y ◃⁻¹ x) :=
  (isGoodInvolution R).symm_act_symm x y

/-- `SymmetricRack.symm` is involutive. -/
theorem symm_involutive : Function.Involutive (symm : R → R) := symm_symm

/-- `SymmetricRack.symm` is bijective. -/
theorem symm_bijective : Function.Bijective (symm : R → R) := (isGoodInvolution R).bijective

/-- `SymmetricRack.symm` is injective. -/
theorem symm_injective : Function.Injective (symm : R → R) := (isGoodInvolution R).injective

/-- `SymmetricRack.symm` is surjective. -/
theorem symm_surjective : Function.Surjective (symm : R → R) := (isGoodInvolution R).surjective

/-- Equivalence `symm x = y ↔ x = symm y` for a good involution. -/
theorem symm_eq_iff_eq_symm {x y : R} : symm x = y ↔ x = symm y :=
  ⟨fun h ↦ by rw [← h, symm_symm], fun h ↦ by rw [h, symm_symm]⟩

/-- Injectivity equivalence `symm x = symm y ↔ x = y` for a good involution. -/
theorem symm_eq_symm_iff {x y : R} : symm x = symm y ↔ x = y := symm_injective.eq_iff

variable (R) in
/-- Bundles `SymmetricRack.symm : R → R` as a self-inverse bijection `R ≃ R`. -/
@[expose] def symmEquiv : R ≃ R := ⟨symm, symm, symm_symm, symm_symm⟩

/-- Evaluation of `SymmetricRack.symmEquiv R` at `x : R`. -/
@[simp, grind =] theorem symmEquiv_apply (x : R) : symmEquiv R x = symm x := rfl

/-- The inverse equivalence of `SymmetricRack.symmEquiv R` is itself. -/
@[simp, grind =] theorem symmEquiv_symm_eq : (symmEquiv R).symm = symmEquiv R := rfl
end API

/-! ### Opposite, Product, and Singleton Constructions -/

/-- Opposite symmetric rack `Rᵐᵒᵖ` with swapped operations `op x ◃ op y = op (x ◃⁻¹ y)` and
induced good involution `symm (op x) = op (symm x)`. -/
instance instOpposite {R : Type*} [SymmetricRack R] : SymmetricRack Rᵐᵒᵖ where
  symm x := MulOpposite.op (symm (MulOpposite.unop x))
  symm_symm' x := MulOpposite.rec' (fun a ↦ congrArg MulOpposite.op (symm_symm a)) x
  symm_act' x y :=
    MulOpposite.rec' (fun a ↦ MulOpposite.rec' (fun b ↦
      congrArg MulOpposite.op (symm_invAct a b)) y) x
  symm_act_eq_invAct' x y :=
    MulOpposite.rec' (fun a ↦ MulOpposite.rec' (fun b ↦
      congrArg MulOpposite.op (symm_invAct_eq_act a b)) y) x

/-- Evaluation of `symm` on `MulOpposite.op x` in `Rᵐᵒᵖ`. -/
@[simp, grind =] theorem symm_op {R : Type*} [SymmetricRack R] (x : R) :
    symm (MulOpposite.op x) = MulOpposite.op (symm x) := rfl

/-- Coordinatewise symmetric rack structure on a binary Cartesian product `R₁ × R₂`. -/
instance instProd {R₁ R₂ : Type*} [SymmetricRack R₁] [SymmetricRack R₂] :
    SymmetricRack (R₁ × R₂) where
  symm p := (symm p.1, symm p.2)
  symm_symm' p := Prod.ext (symm_symm p.1) (symm_symm p.2)
  symm_act' p q := Prod.ext (symm_act p.1 q.1) (symm_act p.2 q.2)
  symm_act_eq_invAct' p q := Prod.ext (symm_act_eq_invAct p.1 q.1) (symm_act_eq_invAct p.2 q.2)

/-- First coordinate of `symm p` in a product symmetric rack. -/
@[simp, grind =] theorem fst_symm {R₁ R₂ : Type*} [SymmetricRack R₁] [SymmetricRack R₂]
    (p : R₁ × R₂) : (symm p).1 = symm p.1 := rfl

/-- Second coordinate of `symm p` in a product symmetric rack. -/
@[simp, grind =] theorem snd_symm {R₁ R₂ : Type*} [SymmetricRack R₁] [SymmetricRack R₂]
    (p : R₁ × R₂) : (symm p).2 = symm p.2 := rfl

/-- Coordinatewise formula for `symm (x, y)` in a product symmetric rack. -/
@[simp, grind =] theorem mk_symm {R₁ R₂ : Type*} [SymmetricRack R₁] [SymmetricRack R₂]
    (x : R₁) (y : R₂) : symm (x, y) = (symm x, symm y) := rfl

/-- Coordinatewise symmetric rack structure on an indexed direct product `∀ i, R i`. -/
instance instPi {ι : Type*} {R : ι → Type*} [∀ i, SymmetricRack (R i)] :
    SymmetricRack (∀ i, R i) where
  symm f i := symm (f i)
  symm_symm' f := funext fun i ↦ symm_symm (f i)
  symm_act' f g := funext fun i ↦ symm_act (f i) (g i)
  symm_act_eq_invAct' f g := funext fun i ↦ symm_act_eq_invAct (f i) (g i)

/-- Coordinate evaluation of `symm f` in an indexed product symmetric rack. -/
@[simp, grind =] theorem pi_symm_apply {ι : Type*} {R : ι → Type*} [∀ i, SymmetricRack (R i)]
    (f : ∀ i, R i) (i : ι) : symm f i = symm (f i) := rfl

end SymmetricRack

namespace SymmetricQuandle

/-- Constructs a `Quandle.SymmetricQuandle Q` instance from an existing `[Quandle Q]` and a map
`symm : Q → Q` satisfying `Rack.IsGoodInvolution symm`. -/
@[expose, instance_reducible]
def ofGoodInvolution {Q : Type*} [_root_.Quandle Q] (symm : Q → Q)
    (h : Rack.IsGoodInvolution symm) : SymmetricQuandle Q where
  symm := symm
  symm_symm' := h.involution
  symm_act' := h.symm_act
  symm_act_eq_invAct' := h.symm_act_eq_invAct

/-- Extracting `SymmetricRack.symm` from `SymmetricQuandle.ofGoodInvolution symm h` returns
`symm`. -/
@[simp] theorem ofGoodInvolution_symm {Q : Type*} [_root_.Quandle Q] (symm : Q → Q)
    (h : Rack.IsGoodInvolution symm) :
    @SymmetricRack.symm Q (ofGoodInvolution symm h).toSymmetricRack = symm := rfl

/-- Opposite symmetric quandle `Qᵐᵒᵖ`. -/
instance instOppositeQuandle {Q : Type*} [SymmetricQuandle Q] : SymmetricQuandle Qᵐᵒᵖ where
  toQuandle := _root_.Quandle.oppositeQuandle
  symm := (SymmetricRack.instOpposite (R := Q)).symm
  symm_symm' := (SymmetricRack.instOpposite (R := Q)).symm_symm'
  symm_act' := (SymmetricRack.instOpposite (R := Q)).symm_act'
  symm_act_eq_invAct' := (SymmetricRack.instOpposite (R := Q)).symm_act_eq_invAct'

/-- Coordinatewise symmetric quandle structure on a binary Cartesian product `Q₁ × Q₂`. -/
instance instProdQuandle {Q₁ Q₂ : Type*} [SymmetricQuandle Q₁] [SymmetricQuandle Q₂] :
    SymmetricQuandle (Q₁ × Q₂) where
  toQuandle := _root_.Quandle.instProd
  symm := (SymmetricRack.instProd (R₁ := Q₁) (R₂ := Q₂)).symm
  symm_symm' := (SymmetricRack.instProd (R₁ := Q₁) (R₂ := Q₂)).symm_symm'
  symm_act' := (SymmetricRack.instProd (R₁ := Q₁) (R₂ := Q₂)).symm_act'
  symm_act_eq_invAct' := (SymmetricRack.instProd (R₁ := Q₁) (R₂ := Q₂)).symm_act_eq_invAct'

/-- Coordinatewise symmetric quandle structure on an indexed direct product `∀ i, Q i`. -/
instance instPiQuandle {ι : Type*} {Q : ι → Type*} [∀ i, SymmetricQuandle (Q i)] :
    SymmetricQuandle (∀ i, Q i) where
  toQuandle := _root_.Quandle.instPi
  symm := (SymmetricRack.instPi (R := Q)).symm
  symm_symm' := (SymmetricRack.instPi (R := Q)).symm_symm'
  symm_act' := (SymmetricRack.instPi (R := Q)).symm_act'
  symm_act_eq_invAct' := (SymmetricRack.instPi (R := Q)).symm_act_eq_invAct'

/-- Canonical one-element symmetric quandle structure on `PUnit`. -/
instance instPUnit : SymmetricQuandle PUnit where
  act _ _ := PUnit.unit
  self_distrib := rfl
  invAct _ _ := PUnit.unit
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  fix := rfl
  symm _ := PUnit.unit
  symm_symm' _ := rfl
  symm_act' _ _ := rfl
  symm_act_eq_invAct' _ _ := rfl

end SymmetricQuandle

/-! ### Symmetric Rack Homomorphisms and Equivalences -/

/-- Bundled homomorphism between symmetric racks (and symmetric quandles): a shelf homomorphism
`X →◃ Y` that commutes with the good involution `Quandle.SymmetricRack.symm`. -/
structure SymRackHom (X Y : Type*) [SymmetricRack X] [SymmetricRack Y] extends X →◃ Y where
  /-- Commutation with `Quandle.SymmetricRack.symm`. -/
  map_symm' : ∀ x : X, toFun (SymmetricRack.symm x) = SymmetricRack.symm (toFun x)

/-- Underlying shelf homomorphism of a `Quandle.SymRackHom`. -/
add_decl_doc SymRackHom.toShelfHom

namespace SymRackHom

section Basic

variable {X Y Z W : Type*} [SymmetricRack X] [SymmetricRack Y] [SymmetricRack Z] [SymmetricRack W]

/-- `FunLike` instance for `Quandle.SymRackHom`. -/
instance instFunLike : FunLike (SymRackHom X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- The `toFun` field of `f : SymRackHom X Y` agrees with its function coercion. -/
@[simp] theorem toFun_eq_coe (f : SymRackHom X Y) : f.toFun = f := rfl

/-- Coercion of `f.toShelfHom` to a function agrees with `f`. -/
@[simp] theorem coe_toShelfHom (f : SymRackHom X Y) : ⇑f.toShelfHom = f := rfl

/-- Two symmetric rack homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : SymRackHom X Y} (h : ∀ x : X, f x = g x) : f = g := DFunLike.ext f g h

/-- Every symmetric rack homomorphism preserves the forward left action `◃`. -/
@[simp, grind =] theorem map_act (f : SymRackHom X Y) (x y : X) : f (x ◃ y) = f x ◃ f y :=
  f.map_act'

/-- Every symmetric rack homomorphism preserves the inverse left action `◃⁻¹`. -/
@[simp, grind =] theorem map_invAct (f : SymRackHom X Y) (x y : X) :
    f (x ◃⁻¹ y) = f x ◃⁻¹ f y := f.toShelfHom.map_invAct x y

/-- Every symmetric rack homomorphism preserves the good involution `SymmetricRack.symm`. -/
@[simp, grind =] theorem map_symm (f : SymRackHom X Y) (x : X) :
    f (SymmetricRack.symm x) = SymmetricRack.symm (f x) := f.map_symm' x

variable (X) in
/-- Identity symmetric rack homomorphism on `X`. -/
@[expose] def id : SymRackHom X X := { ShelfHom.id X with map_symm' := fun _ ↦ rfl }

variable (X) in
/-- `SymRackHom X X` is inhabited by `SymRackHom.id X`. -/
instance instInhabited : Inhabited (SymRackHom X X) := ⟨id X⟩

@[simp, grind =] theorem id_apply (x : X) : id X x = x := rfl

@[simp] theorem coe_id : ⇑(id X) = _root_.id := rfl

@[simp] theorem toShelfHom_id : (id X).toShelfHom = ShelfHom.id X := rfl

/-- Composition of symmetric rack homomorphisms. -/
@[expose] def comp (g : SymRackHom Y Z) (f : SymRackHom X Y) : SymRackHom X Z :=
  { g.toShelfHom.comp f.toShelfHom with map_symm' := fun x ↦ by simp }

@[simp, grind =] theorem comp_apply (g : SymRackHom Y Z) (f : SymRackHom X Y) (x : X) :
    g.comp f x = g (f x) := rfl

@[simp] theorem coe_comp (g : SymRackHom Y Z) (f : SymRackHom X Y) : ⇑(g.comp f) = g ∘ f := rfl

@[simp] theorem toShelfHom_comp (g : SymRackHom Y Z) (f : SymRackHom X Y) :
    (g.comp f).toShelfHom = g.toShelfHom.comp f.toShelfHom := rfl

@[simp] theorem comp_id (f : SymRackHom X Y) : f.comp (id X) = f := by ext x; rfl

@[simp] theorem id_comp (f : SymRackHom X Y) : (id Y).comp f = f := by ext x; rfl

/-- Associativity of `SymRackHom.comp`. -/
theorem comp_assoc (h : SymRackHom Z W) (g : SymRackHom Y Z) (f : SymRackHom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext x; rfl
end Basic

section Products

variable {T X Y : Type*} [SymmetricRack T] [SymmetricRack X] [SymmetricRack Y]

variable (X Y) in
/-- First projection `SymRackHom (X × Y) X` from a product of symmetric racks. -/
@[expose] def fst : SymRackHom (X × Y) X := { ShelfHom.fst X Y with map_symm' := fun _ ↦ rfl }

variable (X Y) in
/-- Second projection `SymRackHom (X × Y) Y` from a product of symmetric racks. -/
@[expose] def snd : SymRackHom (X × Y) Y := { ShelfHom.snd X Y with map_symm' := fun _ ↦ rfl }

@[simp, grind =] theorem fst_apply (p : X × Y) : fst X Y p = p.1 := rfl

@[simp, grind =] theorem snd_apply (p : X × Y) : snd X Y p = p.2 := rfl

/-- Universal product morphism `SymRackHom T (X × Y)` of two symmetric rack homomorphisms. -/
@[expose] def prod (f : SymRackHom T X) (g : SymRackHom T Y) : SymRackHom T (X × Y) :=
  { f.toShelfHom.prod g.toShelfHom with
    map_symm' := fun x ↦ Prod.ext (f.map_symm x) (g.map_symm x) }

@[simp, grind =] theorem prod_apply (f : SymRackHom T X) (g : SymRackHom T Y) (x : T) :
    f.prod g x = (f x, g x) := rfl

@[simp] theorem fst_comp_prod (f : SymRackHom T X) (g : SymRackHom T Y) :
    (fst X Y).comp (f.prod g) = f := by ext x; rfl

@[simp] theorem snd_comp_prod (f : SymRackHom T X) (g : SymRackHom T Y) :
    (snd X Y).comp (f.prod g) = g := by ext x; rfl

@[simp] theorem prod_eta (h : SymRackHom T (X × Y)) :
    ((fst X Y).comp h).prod ((snd X Y).comp h) = h := by ext x <;> rfl

/-- Coordinate projection `SymRackHom (∀ j, R j) (R i)` from an indexed product. -/
@[expose] def piEval {ι : Type*} (R : ι → Type*) [∀ j, SymmetricRack (R j)] (i : ι) :
    SymRackHom (∀ j, R j) (R i) :=
  { ShelfHom.piEval R i with map_symm' := fun _ ↦ rfl }

@[simp, grind =] theorem piEval_apply {ι : Type*} (R : ι → Type*) [∀ j, SymmetricRack (R j)]
    (i : ι) (f : ∀ j, R j) : piEval R i f = f i := rfl

/-- Universal morphism `SymRackHom T (∀ i, R i)` into an indexed direct product. -/
@[expose] def pi {ι : Type*} {R : ι → Type*} [∀ i, SymmetricRack (R i)]
    (f : ∀ i, SymRackHom T (R i)) : SymRackHom T (∀ i, R i) :=
  { ShelfHom.pi (fun i ↦ (f i).toShelfHom) with
    map_symm' := fun x ↦ funext fun i ↦ (f i).map_symm x }

@[simp, grind =] theorem pi_apply {ι : Type*} {R : ι → Type*} [∀ i, SymmetricRack (R i)]
    (f : ∀ i, SymRackHom T (R i)) (x : T) (i : ι) : pi f x i = f i x := rfl

@[simp] theorem piEval_comp_pi {ι : Type*} {R : ι → Type*} [∀ i, SymmetricRack (R i)]
    (f : ∀ i, SymRackHom T (R i)) (i : ι) : (piEval R i).comp (pi f) = f i := by ext x; rfl
end Products

end SymRackHom

/-- Bundled isomorphism between symmetric racks (and symmetric quandles): a bijection `X ≃ Y`
preserving `◃` and commuting with `Quandle.SymmetricRack.symm`. -/
structure SymRackEquiv (X Y : Type*) [SymmetricRack X] [SymmetricRack Y]
    extends X ≃◃ Y, SymRackHom X Y

/-- Underlying shelf equivalence of a `Quandle.SymRackEquiv`. -/
add_decl_doc SymRackEquiv.toShelfEquiv

/-- Underlying symmetric rack homomorphism of a `Quandle.SymRackEquiv`. -/
add_decl_doc SymRackEquiv.toSymRackHom

namespace SymRackEquiv

section Basic

variable {X Y Z W : Type*} [SymmetricRack X] [SymmetricRack Y] [SymmetricRack Z] [SymmetricRack W]

/-- `EquivLike` instance for `Quandle.SymRackEquiv`. -/
instance instEquivLike : EquivLike (SymRackEquiv X Y) X Y where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

/-- Equivalence `e.toEquiv = (e : X ≃ Y)` for a symmetric rack equivalence. -/
theorem toEquiv_eq_coe (e : SymRackEquiv X Y) : e.toEquiv = e := rfl

@[simp] theorem coe_toEquiv (e : SymRackEquiv X Y) : ⇑(e : X ≃ Y) = e := rfl

@[simp] theorem coe_toShelfEquiv (e : SymRackEquiv X Y) : ⇑e.toShelfEquiv = e := rfl

@[simp] theorem coe_toSymRackHom (e : SymRackEquiv X Y) : ⇑e.toSymRackHom = e := rfl

@[simp] theorem toFun_eq_coe (e : SymRackEquiv X Y) : e.toFun = e := rfl

/-- Two symmetric rack equivalences are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : SymRackEquiv X Y} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem map_act (e : SymRackEquiv X Y) (x y : X) : e (x ◃ y) = e x ◃ e y :=
  e.map_act'

@[simp, grind =] theorem map_invAct (e : SymRackEquiv X Y) (x y : X) :
    e (x ◃⁻¹ y) = e x ◃⁻¹ e y := e.toSymRackHom.map_invAct x y

@[simp, grind =] theorem map_symm (e : SymRackEquiv X Y) (x : X) :
    e (SymmetricRack.symm x) = SymmetricRack.symm (e x) := e.map_symm' x

/-- Bijectivity of a symmetric rack equivalence. -/
protected theorem bijective (e : SymRackEquiv X Y) : Function.Bijective e := EquivLike.bijective e

/-- Injectivity of a symmetric rack equivalence. -/
protected theorem injective (e : SymRackEquiv X Y) : Function.Injective e := EquivLike.injective e

/-- Surjectivity of a symmetric rack equivalence. -/
protected theorem surjective (e : SymRackEquiv X Y) : Function.Surjective e :=
  EquivLike.surjective e

variable (X) in
/-- Identity symmetric rack equivalence on `X`. -/
@[expose, refl] def refl : SymRackEquiv X X :=
  { ShelfEquiv.refl X with map_symm' := fun _ ↦ rfl }

variable (X) in
/-- `SymRackEquiv X X` is inhabited by `SymRackEquiv.refl X`. -/
instance instInhabited : Inhabited (SymRackEquiv X X) := ⟨refl X⟩

@[simp, grind =] theorem refl_apply (x : X) : refl X x = x := rfl

@[simp] theorem coe_refl : ⇑(refl X) = _root_.id := rfl

@[simp] theorem toShelfEquiv_refl : (refl X).toShelfEquiv = ShelfEquiv.refl X := rfl

@[simp] theorem toSymRackHom_refl : (refl X).toSymRackHom = SymRackHom.id X := rfl

/-- Inverse symmetric rack equivalence: the inverse bijection preserves `◃` and `symm`. -/
@[expose, symm] def symm (e : SymRackEquiv X Y) : SymRackEquiv Y X :=
  { e.toShelfEquiv.symm with
    map_symm' := fun u ↦ e.injective <| by
      change e (e.toShelfEquiv.symm (SymmetricRack.symm u)) =
        e (SymmetricRack.symm (e.toShelfEquiv.symm u))
      rw [e.map_symm]
      exact (e.right_inv (SymmetricRack.symm u)).trans
        (congrArg SymmetricRack.symm (e.right_inv u).symm) }

@[simp] theorem coe_toEquiv_symm (e : SymRackEquiv X Y) : ⇑(e : X ≃ Y).symm = e.symm := rfl

/-- The `invFun` field of `e : SymRackEquiv X Y` agrees with `e.symm`. -/
theorem invFun_eq_symm (e : SymRackEquiv X Y) : e.invFun = e.symm := rfl

@[simp, grind =] theorem symm_symm (e : SymRackEquiv X Y) : e.symm.symm = e := rfl

@[simp, grind =] theorem symm_apply_apply (e : SymRackEquiv X Y) (x : X) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : SymRackEquiv X Y) (y : Y) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

@[simp] theorem refl_symm : (refl X).symm = refl X := rfl

/-- Equivalence `e.symm x = y ↔ x = e y`. -/
theorem symm_apply_eq (e : SymRackEquiv X Y) {x : Y} {y : X} : e.symm x = y ↔ x = e y :=
  e.toEquiv.symm_apply_eq

/-- Equivalence `y = e.symm x ↔ e y = x`. -/
theorem eq_symm_apply (e : SymRackEquiv X Y) {x : Y} {y : X} : y = e.symm x ↔ e y = x :=
  e.toEquiv.eq_symm_apply

/-- Composition of symmetric rack equivalences in diagram order (`(e₁.trans e₂) x = e₂ (e₁ x)`). -/
@[expose, trans] def trans (e₁ : SymRackEquiv X Y) (e₂ : SymRackEquiv Y Z) : SymRackEquiv X Z :=
  { e₁.toShelfEquiv.trans e₂.toShelfEquiv with map_symm' := fun x ↦ by simp }

@[simp, grind =] theorem trans_apply (e₁ : SymRackEquiv X Y) (e₂ : SymRackEquiv Y Z) (x : X) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp] theorem coe_trans (e₁ : SymRackEquiv X Y) (e₂ : SymRackEquiv Y Z) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

@[simp] theorem toShelfEquiv_trans (e₁ : SymRackEquiv X Y) (e₂ : SymRackEquiv Y Z) :
    (e₁.trans e₂).toShelfEquiv = e₁.toShelfEquiv.trans e₂.toShelfEquiv := rfl

@[simp] theorem toSymRackHom_trans (e₁ : SymRackEquiv X Y) (e₂ : SymRackEquiv Y Z) :
    (e₁.trans e₂).toSymRackHom = e₂.toSymRackHom.comp e₁.toSymRackHom := rfl

@[simp] theorem symm_trans_apply (e₁ : SymRackEquiv X Y) (e₂ : SymRackEquiv Y Z) (z : Z) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

@[simp, grind =] theorem trans_refl (e : SymRackEquiv X Y) : e.trans (refl Y) = e := by ext x; rfl

@[simp, grind =] theorem refl_trans (e : SymRackEquiv X Y) : (refl X).trans e = e := by ext x; rfl

/-- Associativity of `SymRackEquiv.trans`. -/
theorem trans_assoc (e₁ : SymRackEquiv X Y) (e₂ : SymRackEquiv Y Z) (e₃ : SymRackEquiv Z W) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext x; rfl

@[simp, grind =] theorem symm_trans_self (e : SymRackEquiv X Y) : e.symm.trans e = refl Y := by
  ext x; simp

@[simp, grind =] theorem self_trans_symm (e : SymRackEquiv X Y) : e.trans e.symm = refl X := by
  ext x; simp

/-- Upgrades a bijective `SymRackHom` to a `SymRackEquiv`. -/
@[expose] noncomputable def ofBijective (f : SymRackHom X Y) (hf : Function.Bijective f) :
    SymRackEquiv X Y :=
  { ShelfEquiv.ofBijective f.toShelfHom hf with map_symm' := f.map_symm }

@[simp, grind =] theorem ofBijective_apply (f : SymRackHom X Y) (hf : Function.Bijective f)
    (x : X) : ofBijective f hf x = f x := rfl

@[simp] theorem coe_ofBijective (f : SymRackHom X Y) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl

@[simp] theorem toSymRackHom_ofBijective (f : SymRackHom X Y) (hf : Function.Bijective f) :
    (ofBijective f hf).toSymRackHom = f := by ext x; rfl
end Basic

section AutGroup
variable {X : Type*} [SymmetricRack X]
/-- Automorphism group structure on `SymRackEquiv X X` under composition
(`(e₁ * e₂) x = e₁ (e₂ x)`). -/
instance instGroup : Group (SymRackEquiv X X) where
  mul e₁ e₂ := e₂.trans e₁
  one := refl X
  inv := symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := self_trans_symm

@[simp, grind =] theorem one_apply (x : X) : (1 : SymRackEquiv X X) x = x := rfl

@[simp, grind =] theorem mul_apply (e₁ e₂ : SymRackEquiv X X) (x : X) :
    (e₁ * e₂) x = e₁ (e₂ x) := rfl

/-- Definitional identity `1 = SymRackEquiv.refl X`. -/
theorem one_def : (1 : SymRackEquiv X X) = refl X := rfl

/-- Definitional multiplication formula `e₁ * e₂ = e₂.trans e₁`. -/
theorem mul_def (e₁ e₂ : SymRackEquiv X X) : e₁ * e₂ = e₂.trans e₁ := rfl

/-- Group inversion in `SymRackEquiv X X` coincides with `SymRackEquiv.symm`. -/
theorem inv_eq_symm (e : SymRackEquiv X X) : e⁻¹ = e.symm := rfl

@[simp] theorem inv_apply (e : SymRackEquiv X X) (x : X) : e⁻¹ x = e.symm x := rfl

@[grind =] theorem inv_apply_self (e : SymRackEquiv X X) (x : X) : e⁻¹ (e x) = x :=
  e.symm_apply_apply x

@[grind =] theorem apply_inv_self (e : SymRackEquiv X X) (x : X) : e (e⁻¹ x) = x :=
  e.apply_symm_apply x

variable (X) in
/-- Faithful group homomorphism embedding `SymRackEquiv X X` into `Equiv.Perm X`. -/
@[expose] def toPermHom : SymRackEquiv X X →* Equiv.Perm X where
  toFun e := e.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem toPermHom_apply (e : SymRackEquiv X X) (x : X) :
    toPermHom X e x = e x := rfl

variable (X) in
/-- `SymRackEquiv.toPermHom X` is injective. -/
theorem toPermHom_injective : Function.Injective (toPermHom X) :=
  fun _ _ h ↦ ext fun x ↦ Equiv.congr_fun h x

/-- Canonical action of `SymRackEquiv X X` on `X` by evaluation. -/
instance instMulAction : MulAction (SymRackEquiv X X) X where
  smul e x := e x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Definitional unfolding of the evaluation action `e • x = e x`. -/
@[grind =] theorem smul_def (e : SymRackEquiv X X) (x : X) : e • x = e x := rfl

/-- The evaluation action of `SymRackEquiv X X` on `X` is faithful. -/
instance instFaithfulSMul : FaithfulSMul (SymRackEquiv X X) X := ⟨fun h ↦ ext h⟩
end AutGroup
end SymRackEquiv

/-! ### Homogeneity and Trivial Good Involutions -/

namespace SymmetricRack

/-- A symmetric rack `R` is **homogeneous** if `R` is nonempty and its symmetric rack
automorphism group `SymRackEquiv R R` acts pretransitively on `R`. -/
@[expose] def IsHomogeneous (R : Type*) [SymmetricRack R] : Prop :=
  Nonempty R ∧ MulAction.IsPretransitive (SymRackEquiv R R) R

/-- Definitional unfolding of `SymmetricRack.IsHomogeneous`. -/
theorem isHomogeneous_def (R : Type*) [SymmetricRack R] :
    IsHomogeneous R = (Nonempty R ∧ MulAction.IsPretransitive (SymRackEquiv R R) R) := rfl

/-- Characterization of `SymmetricRack.IsHomogeneous R` via nonemptiness and `SymRackEquiv R R`
transitivity. -/
@[simp, grind =]
theorem isHomogeneous_iff {R : Type*} [SymmetricRack R] :
    IsHomogeneous R ↔ Nonempty R ∧ ∀ x y : R, ∃ α : SymRackEquiv R R, α x = y :=
  and_congr_right fun _ ↦ ⟨fun h x y ↦ h.exists_smul_eq x y, fun h ↦ ⟨h⟩⟩

/-- Every homogeneous symmetric rack is homogeneous as a rack. -/
theorem IsHomogeneous.rack {R : Type*} [SymmetricRack R] (h : IsHomogeneous R) :
    Rack.IsHomogeneous R := by
  rw [isHomogeneous_iff] at h; rw [Rack.isHomogeneous_iff]
  exact ⟨h.1, fun x y ↦ let ⟨α, hα⟩ := h.2 x y; ⟨α.toShelfEquiv, hα⟩⟩

/-- Homogeneity of symmetric racks is invariant under `SymRackEquiv`. -/
theorem isHomogeneous_congr {R₁ R₂ : Type*} [SymmetricRack R₁] [SymmetricRack R₂]
    (e : SymRackEquiv R₁ R₂) : IsHomogeneous R₁ ↔ IsHomogeneous R₂ := by
  simp only [isHomogeneous_iff]
  refine ⟨fun ⟨hne, htr⟩ ↦ ⟨hne.map e, fun u v ↦ ?_⟩,
    fun ⟨hne, htr⟩ ↦ ⟨hne.map e.symm, fun x y ↦ ?_⟩⟩
  · obtain ⟨α, hα⟩ := htr (e.symm u) (e.symm v)
    exact ⟨e.symm.trans (α.trans e), by simp [hα]⟩
  · obtain ⟨β, hβ⟩ := htr (e x) (e y)
    exact ⟨e.trans (β.trans e.symm), by simp [hβ]⟩

/-- A symmetric rack `R` has a **trivial good involution** when `symm x = x` for all `x : R`. -/
@[expose] def IsTrivialSymm (R : Type*) [SymmetricRack R] : Prop := ∀ x : R, symm x = x

/-- Definitional unfolding of `SymmetricRack.IsTrivialSymm`. -/
theorem isTrivialSymm_def (R : Type*) [SymmetricRack R] :
    IsTrivialSymm R = ∀ x : R, symm x = x := rfl

/-- Characterization of `SymmetricRack.IsTrivialSymm R`. -/
@[simp, grind =] theorem isTrivialSymm_iff {R : Type*} [SymmetricRack R] :
    IsTrivialSymm R ↔ ∀ x : R, symm x = x := Iff.rfl

/-- Any symmetric rack whose good involution is trivial (`symm x = x`) is an involutory rack. -/
theorem IsTrivialSymm.isInvolutory {R : Type*} [SymmetricRack R] (h : IsTrivialSymm R) :
    Rack.IsInvolutory R :=
  Rack.isInvolutory_iff_invAct_eq_act.mpr fun x y ↦ by rw [← symm_act_eq_invAct, h x]

/-- `IsTrivialSymm R` holds iff `SymmetricRack.symm` equals `_root_.id`. -/
theorem isTrivialSymm_iff_symm_eq_id {R : Type*} [SymmetricRack R] :
    IsTrivialSymm R ↔ (symm : R → R) = _root_.id := funext_iff.symm

end SymmetricRack

end Quandle

end
