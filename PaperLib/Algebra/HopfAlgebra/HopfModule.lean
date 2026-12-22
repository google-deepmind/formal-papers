module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.HopfAlgebra.Cointegral.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfModule.Basic

import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Bundled Right Hopf Module Morphisms, Equivalences, and Cointegral Antipode Bridges

This module builds on `TauCeti.Algebra.HopfAlgebra.HopfModule.Basic` (which supplies
`TauCeti.IsRightHopfModule`, `TauCeti.RightHopfModule.coinvariantProj`,
`TauCeti.RightHopfModule.toFixedSubcomodule`, and `TauCeti.RightHopfModule.coinvariantTensorEquiv`)
and `TauCeti.Algebra.HopfAlgebra.Cointegral.Basic`, adding:

- Bundled morphisms and isomorphisms of right Hopf modules (`Bialgebra.RightHopfModuleHom`,
  `Bialgebra.RightHopfModuleEquiv`) with full `FunLike` / `EquivLike` and categorical composition
  API.
- The canonical self right Hopf module instance `Bialgebra.instIsRightHopfModuleSelf` on any
  `R`-bialgebra `B`, together with positive and negative `[Nontrivial]` witnesses on
  `MonoidAlgebra ℤ (Multiplicative (ZMod 2))`.
- The Fundamental Theorem of Hopf Modules packaged as a bundled `Bialgebra.RightHopfModuleEquiv`
  (`HopfAlgebra.fundamentalHopfModuleEquiv`), plus finite-sum Sweedler coinvariant reconstruction
  (`HopfAlgebra.sum_op_smul_coinvariantProj`).
- The antipode-induced equivalence between right and left cointegrals
  (`HopfAlgebra.isLeftCointegral_comp_antipode_iff`,
  `HopfAlgebra.rightCointegralsEquivLeftCointegrals`).

## Main declarations

- `Bialgebra.RightHopfModuleHom`, `Bialgebra.RightHopfModuleEquiv`: bundled morphisms and
  equivalences of right `B`-Hopf modules.
- `Bialgebra.instIsRightHopfModuleSelf`, `Bialgebra.exists_isRightHopfModule_monoidAlgebra`,
  `Bialgebra.exists_not_isRightHopfModule_monoidAlgebra`: self right Hopf module instance and
  separation witnesses.
- `HopfAlgebra.sum_op_smul_coinvariantProj`, `HopfAlgebra.fundamentalHopfModuleEquiv`:
  finite-sum Sweedler coinvariant reconstruction and bundled Fundamental Theorem equivalence.
- `HopfAlgebra.isLeftCointegral_comp_antipode_iff`,
  `HopfAlgebra.rightCointegralsEquivLeftCointegrals`: antipode correspondence between right and
  left cointegrals.
-/

@[expose] public section
open scoped TensorProduct Coalgebra

namespace Bialgebra

/-- Bundled morphism of right `B`-Hopf modules (`R`-linear, right `B`-linear, `B`-colinear). -/
structure RightHopfModuleHom (R B M N : Type*) [CommSemiring R] [Semiring B] [Algebra R B]
    [Coalgebra R B] [AddCommMonoid M] [Module R M] [Module Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M]
    [TauCeti.Comodule R B M] [AddCommMonoid N] [Module R N] [Module Bᵐᵒᵖ N]
    [IsScalarTower R Bᵐᵒᵖ N] [TauCeti.Comodule R B N] extends M →ₗ[R] N where
  /-- Equivariance with respect to the right `B`-action. -/
  map_op_smul' : ∀ (b : B) (m : M), toLinearMap (MulOpposite.op b • m) =
    MulOpposite.op b • toLinearMap m
  /-- Equivariance with respect to the right `B`-coaction. -/
  map_coact' : _root_.TensorProduct.map toLinearMap LinearMap.id ∘ₗ
    TauCeti.Comodule.coact (R := R) (C := B) (M := M) =
    TauCeti.Comodule.coact (R := R) (C := B) (M := N) ∘ₗ toLinearMap

namespace RightHopfModuleHom
variable {R B M N P Q : Type*} [CommSemiring R] [Semiring B] [Algebra R B] [Coalgebra R B]
  [AddCommMonoid M] [Module R M] [Module Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M] [TauCeti.Comodule R B M]
  [AddCommMonoid N] [Module R N] [Module Bᵐᵒᵖ N] [IsScalarTower R Bᵐᵒᵖ N] [TauCeti.Comodule R B N]
  [AddCommMonoid P] [Module R P] [Module Bᵐᵒᵖ P] [IsScalarTower R Bᵐᵒᵖ P] [TauCeti.Comodule R B P]
  [AddCommMonoid Q] [Module R Q] [Module Bᵐᵒᵖ Q] [IsScalarTower R Bᵐᵒᵖ Q] [TauCeti.Comodule R B Q]

/-- `FunLike` instance on `RightHopfModuleHom`. -/
instance instFunLike : FunLike (RightHopfModuleHom R B M N) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; cases LinearMap.ext (congr_fun h); rfl

/-- `LinearMapClass` instance over `R` on `RightHopfModuleHom`. -/
instance instLinearMapClass : LinearMapClass (RightHopfModuleHom R B M N) R M N where
  map_add f := f.toLinearMap.map_add; map_smulₛₗ f := f.toLinearMap.map_smul

/-- `MulActionHomClass` instance over `Bᵐᵒᵖ` on `RightHopfModuleHom`. -/
instance instMulActionHomClassOp : MulActionHomClass (RightHopfModuleHom R B M N) Bᵐᵒᵖ M N where
  map_smulₛₗ f c m := f.map_op_smul' c.unop m

/-- Coercion of `RightHopfModuleHom.toLinearMap` to a function agrees with `RightHopfModuleHom`. -/
@[simp, grind =] theorem coe_toLinearMap (f : RightHopfModuleHom R B M N) : ⇑f.toLinearMap = f :=
  rfl

/-- Evaluation of `RightHopfModuleHom.toLinearMap` at an element `m : M`. -/
@[grind =] theorem toLinearMap_apply (f : RightHopfModuleHom R B M N) (m : M) :
    f.toLinearMap m = f m :=
  rfl

/-- Extensionality for morphisms of right `B`-Hopf modules. -/
@[ext] theorem ext {f g : RightHopfModuleHom R B M N} (h : ∀ m, f m = g m) : f = g :=
  DFunLike.ext f g h

/-- A morphism of right `B`-Hopf modules commutes with the right `B`-action. -/
@[grind =] theorem map_op_smul (f : RightHopfModuleHom R B M N) (b : B) (m : M) :
    f (MulOpposite.op b • m) = MulOpposite.op b • f m := f.map_op_smul' b m

/-- Underlying right `B`-comodule morphism of a `RightHopfModuleHom`. -/
def toComoduleHom (f : RightHopfModuleHom R B M N) : TauCeti.Comodule.Hom R B M N :=
  ⟨f.toLinearMap, f.map_coact'⟩

/-- Evaluation of `RightHopfModuleHom.toComoduleHom` at an element `m : M`. -/
@[simp, grind =] theorem toComoduleHom_apply (f : RightHopfModuleHom R B M N) (m : M) :
    f.toComoduleHom m = f m := rfl

/-- A morphism of right `B`-Hopf modules intertwines the right `B`-coactions. -/
@[simp, grind =] theorem map_coact_apply (f : RightHopfModuleHom R B M N) (m : M) :
    _root_.TensorProduct.map f.toLinearMap LinearMap.id
        (TauCeti.Comodule.coact (R := R) (C := B) (M := M) m) =
      TauCeti.Comodule.coact (R := R) (C := B) (M := N) (f m) := f.toComoduleHom.map_coact_apply m

variable (R B M) in /-- Identity morphism of a right `B`-Hopf module. -/
def id : RightHopfModuleHom R B M M :=
  ⟨LinearMap.id, fun _ _ ↦ rfl, (TauCeti.Comodule.Hom.id R B M).map_coact⟩

/-- Evaluation of `RightHopfModuleHom.id` at an element `m : M`. -/
@[simp, grind =] theorem id_apply (m : M) : id R B M m = m := rfl

/-- Composition of morphisms of right `B`-Hopf modules. -/
def comp (g : RightHopfModuleHom R B N P) (f : RightHopfModuleHom R B M N) :
    RightHopfModuleHom R B M P := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun _ _ ↦ by simp,
      (g.toComoduleHom.comp f.toComoduleHom).map_coact⟩

/-- Evaluation of `RightHopfModuleHom.comp` at an element `m : M`. -/
@[simp, grind =] theorem comp_apply (g : RightHopfModuleHom R B N P)
    (f : RightHopfModuleHom R B M N) (m : M) : g.comp f m = g (f m) := rfl

/-- Left identity law for composition of `RightHopfModuleHom`. -/
@[simp] theorem id_comp (f : RightHopfModuleHom R B M N) : (id R B N).comp f = f := ext fun _ ↦ rfl

/-- Right identity law for composition of `RightHopfModuleHom`. -/
@[simp] theorem comp_id (f : RightHopfModuleHom R B M N) : f.comp (id R B M) = f := ext fun _ ↦ rfl

/-- Associativity of composition of `RightHopfModuleHom`. -/
@[simp] theorem comp_assoc (h : RightHopfModuleHom R B P Q) (g : RightHopfModuleHom R B N P)
    (f : RightHopfModuleHom R B M N) : (h.comp g).comp f = h.comp (g.comp f) := rfl
end RightHopfModuleHom

/-- Bundled isomorphism of right `B`-Hopf modules (`R`-linear equiv, right `B`-linear, colinear). -/
structure RightHopfModuleEquiv (R B M N : Type*) [CommSemiring R] [Semiring B] [Algebra R B]
    [Coalgebra R B] [AddCommMonoid M] [Module R M] [Module Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M]
    [TauCeti.Comodule R B M] [AddCommMonoid N] [Module R N] [Module Bᵐᵒᵖ N]
    [IsScalarTower R Bᵐᵒᵖ N] [TauCeti.Comodule R B N] extends M ≃ₗ[R] N where
  /-- Equivariance with respect to the right `B`-action. -/
  map_op_smul' : ∀ (b : B) (m : M), toLinearEquiv (MulOpposite.op b • m) =
    MulOpposite.op b • toLinearEquiv m
  /-- Equivariance with respect to the right `B`-coaction. -/
  map_coact' : _root_.TensorProduct.map toLinearEquiv.toLinearMap LinearMap.id ∘ₗ
    TauCeti.Comodule.coact (R := R) (C := B) (M := M) =
    TauCeti.Comodule.coact (R := R) (C := B) (M := N) ∘ₗ toLinearEquiv.toLinearMap

namespace RightHopfModuleEquiv
variable {R B M N P : Type*} [CommSemiring R] [Semiring B] [Algebra R B] [Coalgebra R B]
  [AddCommMonoid M] [Module R M] [Module Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M] [TauCeti.Comodule R B M]
  [AddCommMonoid N] [Module R N] [Module Bᵐᵒᵖ N] [IsScalarTower R Bᵐᵒᵖ N] [TauCeti.Comodule R B N]
  [AddCommMonoid P] [Module R P] [Module Bᵐᵒᵖ P] [IsScalarTower R Bᵐᵒᵖ P] [TauCeti.Comodule R B P]

/-- `EquivLike` instance on `RightHopfModuleEquiv`. -/
instance instEquivLike : EquivLike (RightHopfModuleEquiv R B M N) M N where
  coe e := e.toLinearEquiv; inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv; right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; cases LinearEquiv.ext (congr_fun h); rfl

/-- `LinearEquivClass` instance over `R` on `RightHopfModuleEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (RightHopfModuleEquiv R B M N) R M N where
  map_add e := e.toLinearEquiv.map_add; map_smulₛₗ e := e.toLinearEquiv.map_smul

/-- Coercion of `RightHopfModuleEquiv.toLinearEquiv` agrees with `RightHopfModuleEquiv`. -/
@[simp, grind =] theorem coe_toLinearEquiv (e : RightHopfModuleEquiv R B M N) :
    ⇑e.toLinearEquiv = e := rfl

/-- Evaluation of `RightHopfModuleEquiv.toLinearEquiv` at an element `m : M`. -/
@[grind =] theorem toLinearEquiv_apply (e : RightHopfModuleEquiv R B M N) (m : M) :
    e.toLinearEquiv m = e m := rfl

/-- Extensionality for isomorphisms of right `B`-Hopf modules. -/
@[ext] theorem ext {e₁ e₂ : RightHopfModuleEquiv R B M N} (h : ∀ m, e₁ m = e₂ m) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Forward morphism underlying a `RightHopfModuleEquiv`. -/
def toHom (e : RightHopfModuleEquiv R B M N) : RightHopfModuleHom R B M N :=
  ⟨e.toLinearEquiv.toLinearMap, e.map_op_smul', e.map_coact'⟩

/-- Evaluation of `RightHopfModuleEquiv.toHom` at an element `m : M`. -/
@[simp, grind =] theorem toHom_apply (e : RightHopfModuleEquiv R B M N) (m : M) :
    e.toHom m = e m := rfl

/-- Underlying right `B`-comodule morphism of a `RightHopfModuleEquiv`. -/
def toComoduleHom (e : RightHopfModuleEquiv R B M N) : TauCeti.Comodule.Hom R B M N :=
  e.toHom.toComoduleHom

/-- Evaluation of `RightHopfModuleEquiv.toComoduleHom` at an element `m : M`. -/
@[simp, grind =] theorem toComoduleHom_apply (e : RightHopfModuleEquiv R B M N) (m : M) :
    e.toComoduleHom m = e m := rfl

/-- An isomorphism of right `B`-Hopf modules commutes with the right `B`-action. -/
@[simp, grind =] theorem map_op_smul (e : RightHopfModuleEquiv R B M N) (b : B) (m : M) :
    e (MulOpposite.op b • m) = MulOpposite.op b • e m := e.map_op_smul' b m

/-- An isomorphism of right `B`-Hopf modules intertwines the right `B`-coactions. -/
@[simp, grind =] theorem map_coact_apply (e : RightHopfModuleEquiv R B M N) (m : M) :
    _root_.TensorProduct.map e.toLinearEquiv.toLinearMap LinearMap.id
        (TauCeti.Comodule.coact (R := R) (C := B) (M := M) m) =
      TauCeti.Comodule.coact (R := R) (C := B) (M := N) (e m) := e.toHom.map_coact_apply m

variable (R B M) in /-- Reflexive identity isomorphism of a right `B`-Hopf module. -/
def refl : RightHopfModuleEquiv R B M M :=
  ⟨LinearEquiv.refl R M, fun _ _ ↦ rfl, (RightHopfModuleHom.id R B M).map_coact'⟩

/-- Evaluation of `RightHopfModuleEquiv.refl` at an element `m : M`. -/
@[simp, grind =] theorem refl_apply (m : M) : refl R B M m = m := rfl

/-- Inverse isomorphism of a `RightHopfModuleEquiv`. -/
def symm (e : RightHopfModuleEquiv R B M N) : RightHopfModuleEquiv R B N M where
  toLinearEquiv := e.toLinearEquiv.symm
  map_op_smul' b n := e.toLinearEquiv.injective <| by
    rw [e.toLinearEquiv.apply_symm_apply, toLinearEquiv_apply, e.map_op_smul, ← toLinearEquiv_apply,
      e.toLinearEquiv.apply_symm_apply]
  map_coact' := LinearMap.ext fun n ↦
    (_root_.TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl R B)).injective <| by
      change _root_.TensorProduct.map e.toLinearEquiv.toLinearMap LinearMap.id
        (_root_.TensorProduct.map
        e.toLinearEquiv.symm.toLinearMap LinearMap.id (TauCeti.Comodule.coact (R := R) (C :=
          B) n)) =
        _root_.TensorProduct.map e.toLinearEquiv.toLinearMap LinearMap.id (TauCeti.Comodule.coact
          (e.toLinearEquiv.symm n))
      rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, LinearMap.comp_id,
        LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
        _root_.TensorProduct.map_id, LinearMap.id_apply, e.map_coact_apply, ← toLinearEquiv_apply,
        e.toLinearEquiv.apply_symm_apply]

/-- Underlying linear equivalence of `RightHopfModuleEquiv.symm`. -/
@[simp, grind =] theorem symm_toLinearEquiv (e : RightHopfModuleEquiv R B M N) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := rfl

/-- Left inverse cancellation for `RightHopfModuleEquiv`. -/
@[simp, grind =] theorem symm_apply_apply (e : RightHopfModuleEquiv R B M N) (m : M) :
    e.symm (e m) = m := e.toLinearEquiv.symm_apply_apply m

/-- Right inverse cancellation for `RightHopfModuleEquiv`. -/
@[simp, grind =] theorem apply_symm_apply (e : RightHopfModuleEquiv R B M N) (n : N) :
    e (e.symm n) = n := e.toLinearEquiv.apply_symm_apply n

/-- Transitive composition of isomorphisms of right `B`-Hopf modules. -/
def trans (e₁ : RightHopfModuleEquiv R B M N) (e₂ : RightHopfModuleEquiv R B N P) :
    RightHopfModuleEquiv R B M P :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, (e₂.toHom.comp e₁.toHom).map_op_smul',
    (e₂.toHom.comp e₁.toHom).map_coact'⟩

/-- Evaluation of `RightHopfModuleEquiv.trans` at an element `m : M`. -/
@[simp, grind =] theorem trans_apply (e₁ : RightHopfModuleEquiv R B M N)
    (e₂ : RightHopfModuleEquiv R B N P) (m : M) : e₁.trans e₂ m = e₂ (e₁ m) := rfl

/-- Construct a `RightHopfModuleEquiv` from a `RightHopfModuleHom` and two-sided linear inverse. -/
def ofHomInv (f : RightHopfModuleHom R B M N) (g : N →ₗ[R] M)
    (hleft : g ∘ₗ f.toLinearMap = LinearMap.id) (hright : f.toLinearMap ∘ₗ g = LinearMap.id) :
    RightHopfModuleEquiv R B M N :=
  ⟨LinearEquiv.ofLinearMap f.toLinearMap g hright hleft, f.map_op_smul', f.map_coact'⟩

/-- Forward evaluation of `RightHopfModuleEquiv.ofHomInv`. -/
@[simp, grind =] theorem ofHomInv_apply (f : RightHopfModuleHom R B M N) (g : N →ₗ[R] M)
    (hleft hright) (m : M) : ofHomInv f g hleft hright m = f m := rfl

/-- Inverse evaluation of `RightHopfModuleEquiv.ofHomInv`. -/
@[simp, grind =] theorem ofHomInv_symm_apply (f : RightHopfModuleHom R B M N) (g : N →ₗ[R] M)
    (hleft hright) (n : N) : (ofHomInv f g hleft hright).symm n = g n := rfl
end RightHopfModuleEquiv

section SelfHopfModule
variable (R B : Type*) [CommSemiring R] [Semiring B] [Bialgebra R B]

/-- Every `R`-bialgebra `B` is a right `B`-Hopf module over itself (`TauCeti.Comodule.instSelf`). -/
instance instIsRightHopfModuleSelf : TauCeti.IsRightHopfModule R B B := ⟨fun c b ↦ by
  change Coalgebra.comul (b * c) =
    (TauCeti.RightHopfModule.opSMulTensor R B B).rTensor B
      (TauCeti.Comodule.tensorCombine (R := R) (C := B) (M := B) (N := B)
        (Coalgebra.comul b ⊗ₜ[R] Coalgebra.comul c))
  rw [Bialgebra.comul_mul]
  induction Coalgebra.comul (R := R) b using TensorProduct.inductionOn with
  | add u w hu hw => simp only [add_mul, TensorProduct.add_tmul, map_add, hu, hw]
  | tmul b₁ b₂ =>
    induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
    | add u w hu hw => simp only [mul_add, TensorProduct.tmul_add, map_add, hu, hw]
    | tmul c₁ c₂ =>
      simp [TauCeti.Comodule.tensorCombine_tmul_tmul, TauCeti.RightHopfModule.opSMulTensor_tmul]⟩
end SelfHopfModule

section Witnesses

/-- Positive `[Nontrivial]` witness: `MonoidAlgebra ℤ (Multiplicative (ZMod 2))` over itself. -/
theorem exists_isRightHopfModule_monoidAlgebra :
    TauCeti.IsRightHopfModule ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))
      (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) ∧
      Nontrivial (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) := ⟨inferInstance, inferInstance⟩

/-- Negative `[Nontrivial]` witness: `MonoidAlgebra ℤ (Multiplicative (ZMod 2))` with right
multiplication and trivial coaction (`TauCeti.Comodule.trivial`) is not a right Hopf module. -/
theorem exists_not_isRightHopfModule_monoidAlgebra :
    ∃ instC : TauCeti.Comodule ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))
        (MonoidAlgebra ℤ (Multiplicative (ZMod 2))),
      Nontrivial (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) ∧
        ¬ @TauCeti.IsRightHopfModule ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))
          (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) _ _ _ _ _ _ _ instC := by
  let B := MonoidAlgebra ℤ (Multiplicative (ZMod 2))
  let instC : TauCeti.Comodule ℤ B B := TauCeti.Comodule.trivial (R := ℤ) (C := B) (M := B)
  refine ⟨instC, inferInstance, fun hHopf ↦ ?_⟩
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg1 : g ≠ 1 := by decide
  let x : B := MonoidAlgebra.single g 1
  let ev : B →ₗ[ℤ] ℤ := FunLike.evalLinearMap ℤ (Multiplicative (ZMod 2) →₀ ℤ) g ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv (R := ℤ) (S := ℤ) (M := Multiplicative (ZMod 2))).toLinearMap
  have hco := @TauCeti.IsRightHopfModule.coact_op_smul ℤ B B _ _ _ _ _ _ _ instC hHopf x 1
  have hc1 : @TauCeti.Comodule.coact ℤ B B _ _ _ _ _ _ instC 1 = (1 : B) ⊗ₜ[ℤ] (1 : B) := rfl
  have hcx : @TauCeti.Comodule.coact ℤ B B _ _ _ _ _ _ instC x = x ⊗ₜ[ℤ] (1 : B) := rfl
  rw [show MulOpposite.op x • (1 : B) = x from one_mul x, hcx, hc1,
    (MonoidAlgebra.isGroupLikeElem_single_one (R := ℤ) (A := ℤ) g).comul_eq_tmul_self,
    TauCeti.Comodule.tensorCombine_tmul_tmul, LinearMap.rTensor_tmul,
    TauCeti.RightHopfModule.opSMulTensor_tmul,
    show MulOpposite.op x • (1 : B) = x from one_mul x, one_mul] at hco
  have hxg : ev x = 1 := Finsupp.single_eq_same
  have h1g : ev 1 = 0 := Finsupp.single_eq_of_ne (a := (1 : Multiplicative (ZMod 2))) hg1
  have hr := congrArg (TensorProduct.lid ℤ B ∘ ev.rTensor B) hco
  simp only [Function.comp_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hxg, one_smul]
    at hr
  have h01 := congrArg ev hr; rw [h1g, hxg] at h01; exact zero_ne_one h01
end Witnesses
end Bialgebra

namespace HopfAlgebra

section FundamentalTheorem
variable {R H M : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Module Hᵐᵒᵖ M] [IsScalarTower R Hᵐᵒᵖ M]
  [TauCeti.Comodule R H M] [TauCeti.IsRightHopfModule R H M]

/-- Finite-sum Sweedler reconstruction: if `coact m = ∑ i ∈ s, m₀ i ⊗ₜ m₁ i`, then
`∑ i ∈ s, MulOpposite.op (m₁ i) • coinvariantProj R H M (m₀ i) = m`. -/
theorem sum_op_smul_coinvariantProj {m : M} {ι : Type*} (s : Finset ι) (m₀ : ι → M) (m₁ : ι → H)
    (hm : TauCeti.Comodule.coact (R := R) (C := H) m = ∑ i ∈ s, m₀ i ⊗ₜ[R] m₁ i) :
    ∑ i ∈ s, MulOpposite.op (m₁ i) • TauCeti.RightHopfModule.coinvariantProj R H M (m₀ i) = m := by
  have h := (TauCeti.RightHopfModule.coinvariantTensorEquiv R H M).apply_symm_apply m
  rw [TauCeti.RightHopfModule.coinvariantTensorEquiv_symm_apply, hm, map_sum, map_sum] at h
  simpa [TauCeti.RightHopfModule.coinvariantTensorEquiv_tmul,
    TauCeti.RightHopfModule.coe_toFixedSubcomodule] using h

attribute [local instance] TauCeti.Comodule.cofree TauCeti.Comodule.cofreeRightModule
  TauCeti.Comodule.cofreeRightIsScalarTower

variable (R H M) in
/-- **Fundamental Theorem of Hopf Modules**: `M^{co H} ⊗[R] H ≃ M` packaged as a bundled
`Bialgebra.RightHopfModuleEquiv`. -/
noncomputable def fundamentalHopfModuleEquiv :
    Bialgebra.RightHopfModuleEquiv R H (TauCeti.Comodule.fixedSubcomodule R H M ⊗[R] H) M where
  toLinearEquiv := TauCeti.RightHopfModule.coinvariantTensorEquiv R H M
  map_op_smul' h z := TauCeti.RightHopfModule.coinvariantTensorEquiv_op_smul h z
  map_coact' := by
    rw [← TauCeti.RightHopfModule.coinvariantTensorComoduleHom_toLinearMap]
    exact (TauCeti.RightHopfModule.coinvariantTensorComoduleHom R H M).map_coact

/-- Evaluation of `HopfAlgebra.fundamentalHopfModuleEquiv` on a pure tensor `v ⊗ₜ h`. -/
@[simp, grind =] theorem fundamentalHopfModuleEquiv_tmul
    (v : TauCeti.Comodule.fixedSubcomodule R H M) (h : H) :
    fundamentalHopfModuleEquiv R H M (v ⊗ₜ[R] h) = MulOpposite.op h • (v : M) :=
  TauCeti.RightHopfModule.coinvariantTensorEquiv_tmul v h

/-- Inverse evaluation of `HopfAlgebra.fundamentalHopfModuleEquiv` on an element `m : M`. -/
@[simp, grind =] theorem fundamentalHopfModuleEquiv_symm_apply (m : M) :
    (fundamentalHopfModuleEquiv R H M).symm m =
      (TauCeti.RightHopfModule.toFixedSubcomodule R H M).rTensor H
        (TauCeti.Comodule.coact (R := R) (C := H) m) :=
  TauCeti.RightHopfModule.coinvariantTensorEquiv_symm_apply m
end FundamentalTheorem

section AntipodeCointegralBridge
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- Over a bijective antipode `S`, `IsLeftCointegral (φ ∘ₗ S) ↔ IsRightCointegral φ`. -/
theorem isLeftCointegral_comp_antipode_iff
    (hS : Function.Bijective (antipode k : H → H)) (φ : Module.Dual k H) :
    TauCeti.IsLeftCointegral (φ ∘ₗ antipode k) ↔ TauCeti.IsRightCointegral φ := by
  let S_equiv : H ≃ₗ[k] H := LinearEquiv.ofBijective (antipode k) hS
  have hstep (h : H) :
      S_equiv (TensorProduct.rid k H ((φ ∘ₗ antipode k).lTensor H (Coalgebra.comul h))) =
        TensorProduct.lid k H (φ.rTensor H (Coalgebra.comul (antipode k h))) := by
    rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply]
    induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => exact map_smul (antipode k) (φ (antipode k b)) a
  have hunit (h : H) : S_equiv ((φ ∘ₗ antipode k) h • (1 : H)) = φ (antipode k h) • (1 : H) := by
    change antipode k (φ (antipode k h) • (1 : H)) = _; rw [map_smul, HopfAlgebra.antipode_one]
  rw [TauCeti.isLeftCointegral_def, TauCeti.isRightCointegral_def]
  refine ⟨fun hL y ↦ ?_, fun hR h ↦ ?_⟩
  · obtain ⟨h, rfl⟩ := hS.surjective y
    have hEq := congrArg S_equiv (hL h); rwa [hstep, hunit] at hEq
  · apply S_equiv.injective; rw [hstep, hunit]; exact hR (antipode k h)

/-- Linear equivalence `rightCointegrals k H ≃ₗ[k] leftCointegrals k H` via a bijective antipode. -/
noncomputable def rightCointegralsEquivLeftCointegrals
    (hS : Function.Bijective (antipode k : H → H)) :
    TauCeti.rightCointegrals k H ≃ₗ[k] TauCeti.leftCointegrals k H :=
  let S_equiv : H ≃ₗ[k] H := LinearEquiv.ofBijective (antipode k) hS
  LinearEquiv.ofLinearMap
    (((LinearMap.lcomp k k (antipode k)).comp (TauCeti.rightCointegrals k H).subtype).codRestrict
      (TauCeti.leftCointegrals k H) fun φ ↦ (TauCeti.mem_leftCointegrals _).mpr <|
        (isLeftCointegral_comp_antipode_iff hS φ.val).mpr
          ((TauCeti.mem_rightCointegrals _).mp φ.property))
    (((LinearMap.lcomp k k S_equiv.symm.toLinearMap).comp
      (TauCeti.leftCointegrals k H).subtype).codRestrict (TauCeti.rightCointegrals k H)
      fun ψ ↦ (TauCeti.mem_rightCointegrals _).mpr <|
        (isLeftCointegral_comp_antipode_iff hS (ψ.val ∘ₗ S_equiv.symm.toLinearMap)).mp <| by
          have hcomp : (ψ.val ∘ₗ S_equiv.symm.toLinearMap) ∘ₗ antipode k = ψ.val :=
            LinearMap.ext fun x ↦ congrArg ψ.val (S_equiv.symm_apply_apply x)
          rw [hcomp]; exact (TauCeti.mem_leftCointegrals _).mp ψ.property)
    (LinearMap.ext fun ψ ↦ Subtype.ext <| LinearMap.ext fun x ↦
      congrArg ψ.val (S_equiv.symm_apply_apply x))
    (LinearMap.ext fun φ ↦ Subtype.ext <| LinearMap.ext fun x ↦
      congrArg φ.val (S_equiv.apply_symm_apply x))

/-- Underlying functional of `HopfAlgebra.rightCointegralsEquivLeftCointegrals hS φ`. -/
@[simp, grind =] theorem coe_rightCointegralsEquivLeftCointegrals_apply
    (hS : Function.Bijective (antipode k : H → H)) (φ : TauCeti.rightCointegrals k H) :
    (rightCointegralsEquivLeftCointegrals hS φ : Module.Dual k H) = φ.val ∘ₗ antipode k := rfl

/-- Underlying functional of `(HopfAlgebra.rightCointegralsEquivLeftCointegrals hS).symm ψ`. -/
@[simp, grind =] theorem coe_rightCointegralsEquivLeftCointegrals_symm_apply
    (hS : Function.Bijective (antipode k : H → H)) (ψ : TauCeti.leftCointegrals k H) :
    ((rightCointegralsEquivLeftCointegrals hS).symm ψ : Module.Dual k H) =
      ψ.val ∘ₗ (LinearEquiv.ofBijective (antipode k) hS).symm.toLinearMap := rfl
end AntipodeCointegralBridge

end HopfAlgebra
