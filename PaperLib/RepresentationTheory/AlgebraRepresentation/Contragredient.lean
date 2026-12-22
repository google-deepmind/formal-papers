module

public import PaperLib.RepresentationTheory.Algebra.Burnside
public import TauCeti.LinearAlgebra.Dual.RightAction
public import TauCeti.RingTheory.Semisimple.CentralCharacter

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Contragredient Duality, Reflexivity, and Opposite Endomorphism Algebras

Contragredient dual representations of associative algebras over commutative semirings, commutative
rings, and fields, following `TauCeti.MatlisDual` and `TauCeti.linearMapOpAction` so no competing
global `Module` instance is installed on `Module.Dual k M`.

## Main declarations

- `Subalgebra.centerOpAlgEquiv`: `Subalgebra.center k A ≃ₐ[k] Subalgebra.center k Aᵐᵒᵖ`.
- `Algebra.Contragredient`, `Algebra.Contragredient.equivDual`, `Algebra.Contragredient.map`,
  `Algebra.Contragredient.congr`: contragredient left `Aᵐᵒᵖ`-module and contravariant functoriality.
- `Algebra.Contragredient.Bidual`, `Algebra.Contragredient.Bidual.equivDual`,
  `Algebra.Contragredient.Bidual.map`, `Algebra.Contragredient.eval`,
  `Algebra.Contragredient.bidualMap_comp_eval`: bidual left `A`-module and natural evaluation.
- `Algebra.Contragredient.evalEquiv`, `Algebra.Contragredient.endOpToEnd`,
  `Algebra.Contragredient.endOpAlgEquiv`: equivariant reflexivity and opposite endomorphism algebra
  isomorphism.
- `Algebra.Contragredient.map_injective_iff`, `Algebra.Contragredient.map_surjective_iff`,
  `Algebra.Contragredient.map_exact`, `Algebra.Contragredient.map_shortExact`: contravariant
  exactness over fields.
- `Algebra.Contragredient.annihilator`, `Algebra.Contragredient.coannihilator`,
  `Algebra.Contragredient.submoduleOrderIso`: annihilator lattice anti-isomorphism.
- `Algebra.Contragredient.isSimpleModule_iff`, `Algebra.Contragredient.instIsSimpleModule`,
  `Algebra.Contragredient.isSemisimpleModule_iff`,
  `Algebra.Contragredient.surjective_algebraMap_end_iff`,
  `Algebra.Contragredient.bijective_algebraMap_end_iff`,
  `Algebra.Contragredient.forall_op_smul_eq_smul_iff`,
  `Algebra.Contragredient.centralCharacter_centerOpAlgEquiv`: simplicity, semisimplicity, Schur
  splitting, and central-character compatibility.
- `Submodule.toCompatibleEndSubmodule`, `Submodule.not_isSemisimpleModule_upperTriangular`,
  `Submodule.not_isSemisimpleModule_contragredient_upperTriangular`,
  `Submodule.upperTriangular_contragredient_rat_witness`: non-semisimple upper-triangular witness.
-/

@[expose] public section

namespace Subalgebra
section CenterOp
variable (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]

/-- Center isomorphism $Z(A) \simeq_k Z(A^{\mathrm{op}})$ sending $z$ to $\mathrm{op}(z)$. -/
def centerOpAlgEquiv : Subalgebra.center k A ≃ₐ[k] Subalgebra.center k Aᵐᵒᵖ where
  __ := Subsemiring.centerToMulOpposite
  map_smul' _ _ := by ext; rfl

/-- Underlying ring equivalence of `Subalgebra.centerOpAlgEquiv`. -/
theorem centerOpAlgEquiv_def :
    (centerOpAlgEquiv k A).toRingEquiv = Subsemiring.centerToMulOpposite := rfl

variable {k A}

/-- Coercing `Subalgebra.centerOpAlgEquiv k A z` to `Aᵐᵒᵖ` yields `MulOpposite.op (z : A)`. -/
@[simp, grind =] theorem coe_centerOpAlgEquiv_apply (z : Subalgebra.center k A) :
    (centerOpAlgEquiv k A z : Aᵐᵒᵖ) = MulOpposite.op (z : A) := rfl

/-- Coercing `(Subalgebra.centerOpAlgEquiv k A).symm w` to `A` yields `MulOpposite.unop (w : Aᵐᵒᵖ)`.
-/
@[simp, grind =] theorem coe_centerOpAlgEquiv_symm_apply (w : Subalgebra.center k Aᵐᵒᵖ) :
    ((centerOpAlgEquiv k A).symm w : A) = MulOpposite.unop (w : Aᵐᵒᵖ) := rfl

end CenterOp
end Subalgebra
namespace Algebra

/-- The **contragredient dual** $M^\vee = \mathrm{Hom}_k(M, k)$ of a left $A$-module $M$ over $k$,
defined as a type synonym for `Module.Dual k M` carrying the left $A^{\mathrm{op}}$-action
$(\mathrm{op}(a) \cdot \xi)(m) = \xi(a \cdot m)$. -/
def Contragredient (k _A M : Type*) [CommSemiring k]
    [AddCommMonoid M] [Module k M] : Type _ :=
  Module.Dual k M

namespace Contragredient
section Carrier
variable (k A M : Type*) [CommSemiring k] [AddCommMonoid M] [Module k M]

/-- Additive commutative monoid structure on `Algebra.Contragredient k A M`. -/
instance instAddCommMonoid : AddCommMonoid (Contragredient k A M) :=
  inferInstanceAs (AddCommMonoid (Module.Dual k M))

/-- Base $k$-module structure on `Algebra.Contragredient k A M`. -/
instance instModuleBase : Module k (Contragredient k A M) :=
  inferInstanceAs (Module k (Module.Dual k M))

/-- Canonical $k$-linear identification of `Algebra.Contragredient k A M` with `Module.Dual k M`. -/
def equivDual : Contragredient k A M ≃ₗ[k] Module.Dual k M := LinearEquiv.refl k (Module.Dual k M)

/-- Definitional formula for `Algebra.Contragredient.equivDual` as `LinearEquiv.refl`. -/
theorem equivDual_def : equivDual k A M = LinearEquiv.refl k (Module.Dual k M) := rfl

variable {k A M}

/-- Two contragredient functionals agree when their underlying $k$-linear functionals agree
pointwise on $M$. -/
@[ext] theorem ext {ξ η : Contragredient k A M}
    (h : ∀ m : M, equivDual k A M ξ m = equivDual k A M η m) : ξ = η :=
  (equivDual k A M).injective (LinearMap.ext h)

/-- Transport of $k$-freeness to `Contragredient k A M` for finite free $k$-modules $M$. -/
instance instModuleFree [Module.Free k M] [Module.Finite k M] :
    Module.Free k (Contragredient k A M) := Module.Free.of_equiv (equivDual k A M).symm

/-- Transport of module finiteness to `Contragredient k A M` for finite projective $k$-modules. -/
instance instModuleFinite [Module.Projective k M] [Module.Finite k M] :
    Module.Finite k (Contragredient k A M) := Module.Finite.equiv (equivDual k A M).symm

/-- Transport of $k$-projectivity to `Contragredient k A M` for finite projective $k$-modules. -/
instance instModuleProjective [Module.Projective k M] [Module.Finite k M] :
    Module.Projective k (Contragredient k A M) := Module.Projective.of_equiv (equivDual k A M).symm

/-- Transport of $k$-reflexivity to `Contragredient k A M` when $M$ is $k$-reflexive. -/
instance instIsReflexive [Module.IsReflexive k M] :
    Module.IsReflexive k (Contragredient k A M) := Module.equiv (equivDual k A M).symm

variable [Semiring A] [Algebra k A] [Module A M] [IsScalarTower k A M]

/-- Left $A^{\mathrm{op}}$-module structure on `Algebra.Contragredient k A M` via
`TauCeti.linearMapOpAction`. -/
instance (priority := low) instModuleOp : Module Aᵐᵒᵖ (Contragredient k A M) :=
  have : SMulCommClass A k M := SMulCommClass.symm k A M
  Module.compHom (Module.Dual k M) (TauCeti.linearMapOpAction k M k)

/-- Evaluating $a \cdot \xi$ ($a \in A^{\mathrm{op}}$) at $m \in M$ gives $\xi(a.\mathrm{unop}
\cdot m)$. -/
@[simp, grind =] theorem equivDual_smul_op_apply (a : Aᵐᵒᵖ) (ξ : Contragredient k A M) (m : M) :
    equivDual k A M (a • ξ) m = equivDual k A M ξ (a.unop • m) := by
  have : SMulCommClass A k M := SMulCommClass.symm k A M
  exact TauCeti.linearMapOpAction_apply_apply k M k a (equivDual k A M ξ) m

/-- Evaluating $\mathrm{op}(a) \cdot \xi$ at $m \in M$ precomposes $\xi$ with $a \cdot m$. -/
@[grind =] theorem equivDual_smul_apply (a : A) (ξ : Contragredient k A M) (m : M) :
    equivDual k A M (MulOpposite.op a • ξ) m = equivDual k A M ξ (a • m) :=
  equivDual_smul_op_apply (MulOpposite.op a) ξ m

/-- Compatible $(k, A^{\mathrm{op}})$-scalar tower on `Algebra.Contragredient k A M`. -/
instance instIsScalarTowerOp : IsScalarTower k Aᵐᵒᵖ (Contragredient k A M) :=
  IsScalarTower.of_algebraMap_smul fun c ξ ↦ by
    ext m
    rw [MulOpposite.algebraMap_apply, equivDual_smul_apply, algebraMap_smul, map_smul, map_smul,
      LinearMap.smul_apply]

end Carrier

section Functoriality
variable (k : Type*) {A M N P : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommMonoid N] [Module k N] [Module A N] [IsScalarTower k A N]
  [AddCommMonoid P] [Module k P] [Module A P] [IsScalarTower k A P]

/-- The **contragredient transpose** $f^\vee : N^\vee \to M^\vee$ of an $A$-linear map
$f : M \to N$, bundled as an $A^{\mathrm{op}}$-linear map sending $\eta \mapsto \eta \circ f$. -/
def map (f : M →ₗ[A] N) : Contragredient k A N →ₗ[Aᵐᵒᵖ] Contragredient k A M where
  toFun η := (equivDual k A M).symm ((f.restrictScalars k).dualMap (equivDual k A N η))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Explicit definition of `Algebra.Contragredient.map` via `LinearMap.dualMap`. -/
theorem map_def (f : M →ₗ[A] N) (η : Contragredient k A N) :
    map k f η = (equivDual k A M).symm ((f.restrictScalars k).dualMap (equivDual k A N η)) := rfl

/-- Evaluating $f^\vee(\eta)$ at $m \in M$ yields $\eta(f(m))$. -/
@[simp, grind =] theorem equivDual_map_apply (f : M →ₗ[A] N) (η : Contragredient k A N) (m : M) :
    equivDual k A M (map k f η) m = equivDual k A N η (f m) := rfl

variable (A M) in
/-- Contragredient transposition sends the identity $A$-linear map to the identity
$A^{\mathrm{op}}$-linear map. -/
@[simp, grind =] theorem map_id : map k (LinearMap.id : M →ₗ[A] M) = LinearMap.id := by ext; simp

/-- Contragredient transposition reverses composition of $A$-linear maps:
$(g \circ f)^\vee = f^\vee \circ g^\vee$. -/
@[simp, grind =] theorem map_comp (g : N →ₗ[A] P) (f : M →ₗ[A] N) :
    map k (g ∘ₗ f) = map k f ∘ₗ map k g := by ext; simp

/-- Contragredient transpose of an $A$-linear equivalence $e : M \simeq_A N$, bundled as an
$A^{\mathrm{op}}$-linear equivalence $N^\vee \simeq_{A^{\mathrm{op}}} M^\vee$. -/
def congr (e : M ≃ₗ[A] N) : Contragredient k A N ≃ₗ[Aᵐᵒᵖ] Contragredient k A M :=
  LinearEquiv.ofLinearMap (map k e.toLinearMap) (map k e.symm.toLinearMap)
    (by ext; simp) (by ext; simp)

/-- The underlying $A^{\mathrm{op}}$-linear map of `Algebra.Contragredient.congr` is
`Algebra.Contragredient.map`. -/
theorem congr_def (e : M ≃ₗ[A] N) : (congr k e).toLinearMap = map k e.toLinearMap := rfl

/-- Applying `Algebra.Contragredient.congr k e` agrees with `Algebra.Contragredient.map`. -/
@[simp, grind =] theorem congr_apply (e : M ≃ₗ[A] N) (η : Contragredient k A N) :
    congr k e η = map k e.toLinearMap η := rfl

/-- The inverse of `Algebra.Contragredient.congr k e` is `Algebra.Contragredient.congr k e.symm`.
-/
@[simp, grind =] theorem congr_symm (e : M ≃ₗ[A] N) : (congr k e).symm = congr k e.symm := rfl

variable (A M) in
/-- `Algebra.Contragredient.congr` sends the identity equivalence to the identity equivalence. -/
@[simp, grind =] theorem congr_refl :
    congr k (LinearEquiv.refl A M) = LinearEquiv.refl Aᵐᵒᵖ (Contragredient k A M) := by ext; simp

/-- `Algebra.Contragredient.congr` reverses composition of $A$-linear equivalences. -/
@[simp, grind =] theorem congr_trans (e₁ : M ≃ₗ[A] N) (e₂ : N ≃ₗ[A] P) :
    congr k (e₁.trans e₂) = (congr k e₂).trans (congr k e₁) := by ext; simp

end Functoriality

/-- Additive commutative group structure on `Contragredient k A M` over a commutative ring $k$. -/
instance instAddCommGroup (k A M : Type*) [CommRing k]
    [AddCommMonoid M] [Module k M] :
    AddCommGroup (Contragredient k A M) :=
  inferInstanceAs (AddCommGroup (Module.Dual k M))
/-! ### Contragredient bidual and canonical evaluation -/

/-- The **contragredient bidual** $M^{\vee\vee}$ of a left $A$-module $M$ over $k$, wrapping
`Contragredient k Aᵐᵒᵖ (Contragredient k A M)` with scalars restricted from
$(A^{\mathrm{op}})^{\mathrm{op}}$ to $A$ along `RingEquiv.opOp A`. -/
def Bidual (k A M : Type*) [CommSemiring k]
    [AddCommMonoid M] [Module k M] : Type _ :=
  Contragredient k Aᵐᵒᵖ (Contragredient k A M)

namespace Bidual
section Carrier
variable (k A M : Type*) [CommSemiring k] [AddCommMonoid M] [Module k M]

/-- Additive commutative monoid structure on `Bidual k A M`. -/
instance instAddCommMonoid : AddCommMonoid (Bidual k A M) :=
  inferInstanceAs (AddCommMonoid (Contragredient k Aᵐᵒᵖ (Contragredient k A M)))

/-- Base $k$-module structure on `Bidual k A M`. -/
instance instModuleBase : Module k (Bidual k A M) :=
  inferInstanceAs (Module k (Contragredient k Aᵐᵒᵖ (Contragredient k A M)))

/-- Canonical $k$-linear identification of `Bidual k A M` with `(Contragredient k A M) →ₗ[k] k`. -/
def equivDual : Bidual k A M ≃ₗ[k] Module.Dual k (Contragredient k A M) :=
  Contragredient.equivDual k Aᵐᵒᵖ (Contragredient k A M)

/-- Definitional formula for `Algebra.Contragredient.Bidual.equivDual`. -/
theorem equivDual_def :
    equivDual k A M = Contragredient.equivDual k Aᵐᵒᵖ (Contragredient k A M) := rfl

variable {k A M}

/-- Two bidual functionals agree when they agree pointwise on all contragredient functionals. -/
@[ext] theorem ext {Φ Ψ : Bidual k A M}
    (h : ∀ ξ : Contragredient k A M, equivDual k A M Φ ξ = equivDual k A M Ψ ξ) : Φ = Ψ :=
  (equivDual k A M).injective (LinearMap.ext h)

variable [Semiring A] [Algebra k A] [Module A M] [IsScalarTower k A M]

/-- Left $A$-module structure on `Bidual k A M` restricted along `RingEquiv.opOp A`, satisfying
$(a \cdot \Phi)(\xi) = \Phi(\mathrm{op}(a) \cdot \xi)$. -/
instance (priority := low) instModule : Module A (Bidual k A M) :=
  Module.compHom (Contragredient k Aᵐᵒᵖ (Contragredient k A M)) (RingEquiv.opOp A).toRingHom

/-- Evaluating $a \cdot \Phi$ at a contragredient functional $\xi$ yields
$\Phi(\mathrm{op}(a) \cdot \xi)$. -/
@[simp, grind =]
theorem equivDual_smul_apply (a : A) (Φ : Bidual k A M) (ξ : Contragredient k A M) :
    equivDual k A M (a • Φ) ξ = equivDual k A M Φ (MulOpposite.op a • ξ) :=
  Contragredient.equivDual_smul_apply (MulOpposite.op a) Φ ξ

/-- Compatible $(k, A)$-scalar tower on `Algebra.Contragredient.Bidual k A M`. -/
instance instIsScalarTower : IsScalarTower k A (Bidual k A M) :=
  IsScalarTower.of_algebraMap_smul fun c Φ ↦ by
    ext ξ
    rw [equivDual_smul_apply, ← MulOpposite.algebraMap_apply, algebraMap_smul, map_smul, map_smul,
      LinearMap.smul_apply]

end Carrier

section Functoriality
variable (k : Type*) {A M₁ M₂ M N P : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [AddCommMonoid M₁] [Module k M₁] [Module A M₁] [IsScalarTower k A M₁]
  [AddCommMonoid M₂] [Module k M₂] [Module A M₂] [IsScalarTower k A M₂]
  [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommMonoid N] [Module k N] [Module A N] [IsScalarTower k A N]
  [AddCommMonoid P] [Module k P] [Module A P] [IsScalarTower k A P]

/-- Contravariant transpose of an $A^{\mathrm{op}}$-linear map $g : M_1^\vee \to M_2^\vee$ into an
$A$-linear map $M_2^{\vee\vee} \to M_1^{\vee\vee}$. -/
def liftOpMap (g : Contragredient k A M₁ →ₗ[Aᵐᵒᵖ] Contragredient k A M₂) :
    Bidual k A M₂ →ₗ[A] Bidual k A M₁ where
  toFun Φ := (equivDual k A M₁).symm ((g.restrictScalars k).dualMap (equivDual k A M₂ Φ))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Explicit definition of `Algebra.Contragredient.Bidual.liftOpMap` via `LinearMap.dualMap`. -/
theorem liftOpMap_def (g : Contragredient k A M₁ →ₗ[Aᵐᵒᵖ] Contragredient k A M₂)
    (Φ : Bidual k A M₂) :
    liftOpMap k g Φ =
      (equivDual k A M₁).symm ((g.restrictScalars k).dualMap (equivDual k A M₂ Φ)) := rfl

/-- Evaluating `Bidual.liftOpMap k g Φ` at $\xi$ gives $\Phi(g(\xi))$. -/
@[simp, grind =] theorem equivDual_liftOpMap_apply
    (g : Contragredient k A M₁ →ₗ[Aᵐᵒᵖ] Contragredient k A M₂) (Φ : Bidual k A M₂)
    (ξ : Contragredient k A M₁) :
    equivDual k A M₁ (liftOpMap k g Φ) ξ = equivDual k A M₂ Φ (g ξ) := rfl

/-- Covariant functorial action $f^{\vee\vee} : M^{\vee\vee} \to N^{\vee\vee}$ on biduals. -/
def map (f : M →ₗ[A] N) : Bidual k A M →ₗ[A] Bidual k A N := liftOpMap k (Contragredient.map k f)

/-- Definitional formula for `Algebra.Contragredient.Bidual.map` via `liftOpMap`. -/
theorem map_def (f : M →ₗ[A] N) : map k f = liftOpMap k (Contragredient.map k f) := rfl

/-- Evaluating $f^{\vee\vee}(\Phi)$ at $\eta$ gives $\Phi(f^\vee(\eta))$. -/
@[simp, grind =] theorem equivDual_map_apply (f : M →ₗ[A] N) (Φ : Bidual k A M)
    (η : Contragredient k A N) :
    equivDual k A N (map k f Φ) η = equivDual k A M Φ (Contragredient.map k f η) := rfl

variable (A M) in
/-- `Algebra.Contragredient.Bidual.map` sends the identity map to the identity map. -/
@[simp, grind =] theorem map_id : map k (LinearMap.id : M →ₗ[A] M) = LinearMap.id := by ext; simp

/-- `Algebra.Contragredient.Bidual.map` preserves composition of $A$-linear maps. -/
@[simp, grind =] theorem map_comp (g : N →ₗ[A] P) (f : M →ₗ[A] N) :
    map k (g ∘ₗ f) = map k g ∘ₗ map k f := by ext; simp

end Functoriality

/-- Additive commutative group structure on `Bidual k A M` over a commutative ring $k$. -/
instance instAddCommGroup (k A M : Type*) [CommRing k]
    [AddCommMonoid M] [Module k M] :
    AddCommGroup (Bidual k A M) :=
  inferInstanceAs (AddCommGroup (Contragredient k Aᵐᵒᵖ (Contragredient k A M)))

end Bidual
section EvalAndReflexivity
variable (k A M : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
  [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- The canonical $A$-linear **bidual evaluation map** $\mathrm{ev}_M : M \to M^{\vee\vee}$ sending
$m \in M$ to $\xi \mapsto \xi(m)$. -/
def eval : M →ₗ[A] Bidual k A M where
  toFun m := (Bidual.equivDual k A M).symm
    ((Module.Dual.eval k M m).comp (equivDual k A M).toLinearMap)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Explicit definition of `Algebra.Contragredient.eval` via `Module.Dual.eval`. -/
theorem eval_def (m : M) :
    eval k A M m = (Bidual.equivDual k A M).symm
      ((Module.Dual.eval k M m).comp (equivDual k A M).toLinearMap) := rfl

variable {k A M}

/-- Evaluating $\mathrm{ev}_M(m)$ at a contragredient functional $\xi \in M^\vee$ gives $\xi(m)$. -/
@[simp, grind =] theorem equivDual_eval_apply (m : M) (ξ : Contragredient k A M) :
    Bidual.equivDual k A M (eval k A M m) ξ = equivDual k A M ξ m := rfl

variable (k) in
/-- Naturality of bidual evaluation: $f^{\vee\vee} \circ \mathrm{ev}_M = \mathrm{ev}_N \circ f$. -/
theorem bidualMap_comp_eval {N : Type*} [AddCommMonoid N] [Module k N] [Module A N]
    [IsScalarTower k A N] (f : M →ₗ[A] N) :
    Bidual.map k f ∘ₗ eval k A M = eval k A N ∘ₗ f := by ext; simp

variable (k A M)

/-- **Equivariant reflexivity (bijectivity form).** Whenever $M$ is reflexive over $k$, the
$A$-linear bidual evaluation map $\mathrm{ev}_M : M \to M^{\vee\vee}$ is bijective. -/
theorem bijective_eval [Module.IsReflexive k M] : Function.Bijective (eval k A M) := by
  have heq : (equivDual k A M).symm.dualMap.toLinearMap ∘ₗ
      (Bidual.equivDual k A M).toLinearMap ∘ₗ (eval k A M).restrictScalars k =
      Module.Dual.eval k M := by ext; simp
  have hbij : Function.Bijective ((equivDual k A M).symm.dualMap.toLinearMap ∘ₗ
      (Bidual.equivDual k A M).toLinearMap ∘ₗ (eval k A M).restrictScalars k) :=
    heq ▸ Module.bijective_dual_eval k M
  have h1 : Function.Bijective
      ((equivDual k A M).symm.dualMap.toLinearMap ∘ₗ (Bidual.equivDual k A M).toLinearMap) :=
    (equivDual k A M).symm.dualMap.bijective.comp (Bidual.equivDual k A M).bijective
  exact (Function.Bijective.of_comp_iff' h1 (eval k A M)).mp hbij

/-- **Equivariant reflexivity.** Whenever $M$ is reflexive over $k$ (including finite projective
$k$-modules and finite-dimensional vector spaces), bidual evaluation defines an $A$-linear
isomorphism $M \simeq_A M^{\vee\vee}$. -/
noncomputable def evalEquiv [Module.IsReflexive k M] : M ≃ₗ[A] Bidual k A M :=
  LinearEquiv.ofBijective (eval k A M) (bijective_eval k A M)

/-- Definitional formula for `Algebra.Contragredient.evalEquiv` via `LinearEquiv.ofBijective`. -/
theorem evalEquiv_def [Module.IsReflexive k M] :
    evalEquiv k A M = LinearEquiv.ofBijective (eval k A M) (bijective_eval k A M) := rfl

variable {k A M}

/-- Applying `Algebra.Contragredient.evalEquiv` agrees with `Algebra.Contragredient.eval`. -/
@[simp, grind =] theorem evalEquiv_apply [Module.IsReflexive k M] (m : M) :
    evalEquiv k A M m = eval k A M m := rfl

/-- Evaluating $\xi$ at $\mathrm{ev}_M^{-1}(\Phi)$ recovers $\Phi(\xi)$. -/
@[simp, grind =] theorem equivDual_evalEquiv_symm_apply [Module.IsReflexive k M]
    (Φ : Bidual k A M) (ξ : Contragredient k A M) :
    equivDual k A M ξ ((evalEquiv k A M).symm Φ) = Bidual.equivDual k A M Φ ξ := by
  rw [← equivDual_eval_apply, ← evalEquiv_apply, LinearEquiv.apply_symm_apply]
/-! ### Opposite endomorphism algebra homomorphism and isomorphism -/

variable (k A M)

/-- Contragredient transposition as a $k$-algebra homomorphism
$\Psi_M : \mathrm{End}_A(M)^{\mathrm{op}} \to \mathrm{End}_{A^{\mathrm{op}}}(M^\vee)$ sending
$\mathrm{op}(f) \mapsto f^\vee$. -/
def endOpToEnd : (Module.End A M)ᵐᵒᵖ →ₐ[k] Module.End Aᵐᵒᵖ (Contragredient k A M) where
  toFun f := map k f.unop
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  commutes' _ := by ext; simp

/-- Applying `Algebra.Contragredient.endOpToEnd` to `f` yields `map k f.unop`. -/
@[simp, grind =] theorem endOpToEnd_apply (f : (Module.End A M)ᵐᵒᵖ) :
    endOpToEnd k A M f = map k f.unop := rfl

/-- **Opposite endomorphism algebra isomorphism.** Whenever $M$ is reflexive over $k$,
contragredient transposition defines a $k$-algebra isomorphism
$\mathrm{End}_A(M)^{\mathrm{op}} \simeq_k \mathrm{End}_{A^{\mathrm{op}}}(M^\vee)$ with explicit
inverse $h \mapsto \mathrm{op}(\mathrm{ev}_M^{-1} \circ h^\vee \circ \mathrm{ev}_M)$. -/
noncomputable def endOpAlgEquiv [Module.IsReflexive k M] :
    (Module.End A M)ᵐᵒᵖ ≃ₐ[k] Module.End Aᵐᵒᵖ (Contragredient k A M) where
  __ := endOpToEnd k A M
  invFun h := MulOpposite.op <|
    (evalEquiv k A M).symm.toLinearMap ∘ₗ Bidual.liftOpMap k h ∘ₗ (evalEquiv k A M).toLinearMap
  left_inv f := MulOpposite.unop_injective <| LinearMap.ext fun m ↦
    (evalEquiv k A M).injective <| by ext ξ; simp
  right_inv h := by ext ξ m; simp

/-- The underlying $k$-algebra homomorphism of `endOpAlgEquiv` is `endOpToEnd`. -/
theorem endOpAlgEquiv_def [Module.IsReflexive k M] :
    (endOpAlgEquiv k A M).toAlgHom = endOpToEnd k A M := rfl

variable {k A M}

/-- Applying `Algebra.Contragredient.endOpAlgEquiv` to `f` yields `map k f.unop`. -/
@[simp, grind =] theorem endOpAlgEquiv_apply [Module.IsReflexive k M] (f : (Module.End A M)ᵐᵒᵖ) :
    endOpAlgEquiv k A M f = map k f.unop := rfl

/-- The inverse of `Algebra.Contragredient.endOpAlgEquiv` maps `map k f` to `MulOpposite.op f`. -/
@[simp, grind =] theorem endOpAlgEquiv_symm_op_map [Module.IsReflexive k M] (f : Module.End A M) :
    (endOpAlgEquiv k A M).symm (map k f) = MulOpposite.op f :=
  (endOpAlgEquiv k A M).injective (by simp)

/-- Pairing $\xi$ with the inverse image of $h \in \mathrm{End}_{A^{\mathrm{op}}}(M^\vee)$
under `endOpAlgEquiv` evaluated at $m$ gives $(h(\xi))(m)$. -/
@[simp, grind =] theorem equivDual_endOpAlgEquiv_symm_apply [Module.IsReflexive k M]
    (h : Module.End Aᵐᵒᵖ (Contragredient k A M)) (ξ : Contragredient k A M) (m : M) :
    equivDual k A M ξ (((endOpAlgEquiv k A M).symm h).unop m) = equivDual k A M (h ξ) m := by
  change equivDual k A M ξ
      ((evalEquiv k A M).symm (Bidual.liftOpMap k h (evalEquiv k A M m))) = _
  simp

end EvalAndReflexivity
/-! ### Annihilator and coannihilator submodules -/

section Annihilators
variable (k : Type*) {A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- The **contragredient annihilator** $U^\perp \subseteq M^\vee$ of an $A$-submodule
$U \subseteq M$, bundled as an $A^{\mathrm{op}}$-submodule of `Contragredient k A M`. -/
def annihilator (U : Submodule A M) : Submodule Aᵐᵒᵖ (Contragredient k A M) where
  __ := ((U.restrictScalars k).dualAnnihilator.comap (equivDual k A M).toLinearMap).toAddSubmonoid
  smul_mem' a ξ hξ := (Submodule.mem_dualAnnihilator _).mpr fun u hu ↦
    (equivDual_smul_op_apply a ξ u).trans
      ((Submodule.mem_dualAnnihilator _).mp hξ _ (U.smul_mem a.unop hu))

variable {k}

/-- Restricting `annihilator k U` to $k$ recovers the $k$-linear dual annihilator pulled back
along `equivDual`. -/
theorem annihilator_restrictScalars (U : Submodule A M) :
    (annihilator k U).restrictScalars k =
      (U.restrictScalars k).dualAnnihilator.comap (equivDual k A M).toLinearMap := rfl

/-- Membership characterization for the contragredient annihilator $U^\perp$. -/
@[simp, grind =] theorem mem_annihilator (U : Submodule A M) (ξ : Contragredient k A M) :
    ξ ∈ annihilator k U ↔ ∀ u ∈ U, equivDual k A M ξ u = 0 :=
  Submodule.mem_dualAnnihilator _

/-- The **contragredient coannihilator** $^\perp W \subseteq M$ of an $A^{\mathrm{op}}$-submodule
$W \subseteq M^\vee$, bundled as an $A$-submodule of $M$. -/
def coannihilator (W : Submodule Aᵐᵒᵖ (Contragredient k A M)) : Submodule A M where
  __ := (((W.restrictScalars k).map (equivDual k A M).toLinearMap).dualCoannihilator).toAddSubmonoid
  smul_mem' a m hm := (Submodule.mem_dualCoannihilator _).mpr <| by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact (equivDual_smul_apply a ξ m).symm.trans
      ((Submodule.mem_dualCoannihilator _).mp hm _
        ⟨MulOpposite.op a • ξ, W.smul_mem (MulOpposite.op a) hξ, rfl⟩)

/-- Restricting `coannihilator W` to $k$ recovers the $k$-linear dual coannihilator of the image
of $W$ under `equivDual`. -/
theorem coannihilator_restrictScalars (W : Submodule Aᵐᵒᵖ (Contragredient k A M)) :
    (coannihilator W).restrictScalars k =
      ((W.restrictScalars k).map (equivDual k A M).toLinearMap).dualCoannihilator := rfl

/-- Membership characterization for the contragredient coannihilator $^\perp W$. -/
@[simp, grind =] theorem mem_coannihilator (W : Submodule Aᵐᵒᵖ (Contragredient k A M)) (m : M) :
    m ∈ coannihilator W ↔ ∀ ξ ∈ W, equivDual k A M ξ m = 0 :=
  ⟨fun hm ξ hξ ↦ (Submodule.mem_dualCoannihilator _).mp hm _ ⟨ξ, hξ, rfl⟩,
    fun hm ↦ (Submodule.mem_dualCoannihilator _).mpr fun _ ⟨ξ, hξ, hφ⟩ ↦ hφ ▸ hm ξ hξ⟩

/-- Contragredient annihilation turns joins into meets: $(U \sqcup V)^\perp = U^\perp \sqcap
V^\perp$. -/
@[simp, grind =] theorem annihilator_sup (U V : Submodule A M) :
    annihilator k (U ⊔ V) = annihilator k U ⊓ annihilator k V := by
  apply Submodule.restrictScalars_injective k
  rw [annihilator_restrictScalars, Submodule.restrictScalars_inf, annihilator_restrictScalars,
    annihilator_restrictScalars, Submodule.restrictScalars_sup, Submodule.dualAnnihilator_sup_eq,
    Submodule.comap_inf]

/-- The contragredient annihilator of $\bot$ is $\top$. -/
@[simp, grind =] theorem annihilator_bot : annihilator k (⊥ : Submodule A M) = ⊤ := by
  apply Submodule.restrictScalars_injective k; simp [annihilator_restrictScalars]

/-- The contragredient annihilator of $\top$ is $\bot$. -/
@[simp, grind =] theorem annihilator_top : annihilator k (⊤ : Submodule A M) = ⊥ := by
  apply Submodule.restrictScalars_injective k; simp [annihilator_restrictScalars, LinearEquiv.ker]

/-- Contragredient coannihilation turns joins into meets:
$^\perp(W_1 \sqcup W_2) = (^\perp W_1) \sqcap (^\perp W_2)$. -/
@[simp, grind =] theorem coannihilator_sup (W₁ W₂ : Submodule Aᵐᵒᵖ (Contragredient k A M)) :
    coannihilator (W₁ ⊔ W₂) = coannihilator W₁ ⊓ coannihilator W₂ := by
  apply Submodule.restrictScalars_injective k
  rw [coannihilator_restrictScalars, Submodule.restrictScalars_inf, coannihilator_restrictScalars,
    coannihilator_restrictScalars, Submodule.restrictScalars_sup, Submodule.map_sup,
    Submodule.dualCoannihilator_sup_eq]

/-- The contragredient coannihilator of $\bot$ is $\top$. -/
@[simp, grind =] theorem coannihilator_bot :
    coannihilator (⊥ : Submodule Aᵐᵒᵖ (Contragredient k A M)) = ⊤ := by
  apply Submodule.restrictScalars_injective k; simp [coannihilator_restrictScalars]

end Annihilators
/-! ### Scalar-action transfer over projective base modules -/

section ProjectiveScalarTransfer
variable {k A M : Type*} [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [Module.Projective k M]

/-- Over a commutative ring $k$ on a $k$-projective module $M$ (including any vector space over a
field $k$), $\mathrm{op}(a) \in A^{\mathrm{op}}$ acts as scalar multiplication by $c \in k$ on
$M^\vee$ if and only if $a \in A$ acts as scalar multiplication by $c$ on $M$. -/
theorem forall_op_smul_eq_smul_iff (a : A) (c : k) :
    (∀ ξ : Contragredient k A M, MulOpposite.op a • ξ = c • ξ) ↔ ∀ m : M, a • m = c • m := by
  refine ⟨fun h m ↦ ?_, fun h ξ ↦ ?_⟩
  · rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
    intro φ
    have hξ := congrArg (fun η ↦ equivDual k A M η m) (h ((equivDual k A M).symm φ))
    simp only [equivDual_smul_apply, map_smul, LinearEquiv.apply_symm_apply,
      LinearMap.smul_apply] at hξ
    rw [map_sub, φ.map_smul, hξ, sub_self]
  · ext m
    rw [equivDual_smul_apply, h m, map_smul, map_smul, LinearMap.smul_apply]

end ProjectiveScalarTransfer
/-! ### Exactness, lattice anti-isomorphism, simplicity, semisimplicity, and central characters -/

/-- Over a field $k$, the contragredient dual has the same $k$-dimension as $M$. -/
@[simp] theorem finrank_contragredient (k A M : Type*) [Field k]
    [AddCommGroup M] [Module k M] :
    Module.finrank k (Contragredient k A M) = Module.finrank k M :=
  (equivDual k A M).finrank_eq.trans Subspace.dual_finrank_eq

section FieldSemiring
variable {k A M₁ M₂ M₃ M : Type*} [Field k] [Semiring A] [Algebra k A]
  [AddCommGroup M₁] [Module k M₁] [Module A M₁] [IsScalarTower k A M₁]
  [AddCommGroup M₂] [Module k M₂] [Module A M₂] [IsScalarTower k A M₂]
  [AddCommGroup M₃] [Module k M₃] [Module A M₃] [IsScalarTower k A M₃]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- Over a field $k$, $f^\vee$ is injective if and only if $f$ is surjective. -/
@[simp, grind =] theorem map_injective_iff (f : M₁ →ₗ[A] M₂) :
    Function.Injective (map k f) ↔ Function.Surjective f := by
  change Function.Injective
      (⇑(equivDual k A M₁).symm ∘ ⇑(f.restrictScalars k).dualMap ∘ ⇑(equivDual k A M₂)) ↔ _
  rw [EquivLike.comp_injective, EquivLike.injective_comp, LinearMap.dualMap_injective_iff]; rfl

/-- Over a field $k$, $f^\vee$ is surjective if and only if $f$ is injective. -/
@[simp, grind =] theorem map_surjective_iff (f : M₁ →ₗ[A] M₂) :
    Function.Surjective (map k f) ↔ Function.Injective f := by
  change Function.Surjective
      (⇑(equivDual k A M₁).symm ∘ ⇑(f.restrictScalars k).dualMap ∘ ⇑(equivDual k A M₂)) ↔ _
  rw [EquivLike.comp_surjective, EquivLike.surjective_comp, LinearMap.dualMap_surjective_iff]; rfl

/-- Over a field $k$, contragredient duality reverses exactness at the middle term: if
$M_1 \xrightarrow{i} M_2 \xrightarrow{p} M_3$ is exact, then
$M_3^\vee \xrightarrow{p^\vee} M_2^\vee \xrightarrow{i^\vee} M_1^\vee$ is exact. -/
theorem map_exact {i : M₁ →ₗ[A] M₂} {p : M₂ →ₗ[A] M₃} (hex : Function.Exact i p) :
    Function.Exact (map k p) (map k i) := by
  rw [LinearMap.exact_iff] at hex ⊢
  apply Submodule.restrictScalars_injective k
  apply Submodule.map_injective_of_injective (equivDual k A M₂).injective
  have hker : ((LinearMap.ker (map k i)).restrictScalars k).map (equivDual k A M₂).toLinearMap =
      LinearMap.ker (i.restrictScalars k).dualMap := by
    ext φ
    obtain ⟨ξ, rfl⟩ := (equivDual k A M₂).surjective φ
    simp [LinearMap.mem_ker, Contragredient.ext_iff, LinearMap.ext_iff]
  have hran : ((LinearMap.range (map k p)).restrictScalars k).map (equivDual k A M₂).toLinearMap =
      LinearMap.range (p.restrictScalars k).dualMap := by
    ext φ
    constructor
    · rintro ⟨_, ⟨η, rfl⟩, rfl⟩
      exact ⟨equivDual k A M₃ η, by ext m; simp⟩
    · rintro ⟨ψ, rfl⟩
      exact ⟨map k p ((equivDual k A M₃).symm ψ), ⟨(equivDual k A M₃).symm ψ, rfl⟩, by ext m; simp⟩
  rw [hker, hran, LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.range_restrictScalars,
    LinearMap.ker_restrictScalars, hex]

/-- **Contravariant short exactness.** Over a field $k$, any short exact sequence
$0 \to M_1 \xrightarrow{i} M_2 \xrightarrow{p} M_3 \to 0$ of left $A$-modules dualizes to a short
exact sequence $0 \to M_3^\vee \xrightarrow{p^\vee} M_2^\vee \xrightarrow{i^\vee} M_1^\vee \to 0$
of left $A^{\mathrm{op}}$-modules. -/
theorem map_shortExact {i : M₁ →ₗ[A] M₂} {p : M₂ →ₗ[A] M₃}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p) :
    Function.Injective (map k p) ∧ Function.Surjective (map k i) ∧
      Function.Exact (map k p) (map k i) :=
  ⟨(map_injective_iff p).mpr hp, (map_surjective_iff i).mpr hi, map_exact hex⟩

/-- Over a field $k$, contragredient annihilation turns meets into joins:
$(U \sqcap V)^\perp = U^\perp \sqcup V^\perp$. -/
@[simp, grind =] theorem annihilator_inf (U V : Submodule A M) :
    annihilator k (U ⊓ V) = annihilator k U ⊔ annihilator k V := by
  apply Submodule.restrictScalars_injective k
  simp only [annihilator_restrictScalars, Submodule.restrictScalars_inf,
    Submodule.restrictScalars_sup, Subspace.dualAnnihilator_inf_eq,
    Submodule.comap_equiv_eq_map_symm, Submodule.map_sup]

/-- Over a field $k$, taking the coannihilator of $U^\perp$ recovers $U$. -/
@[simp, grind =] theorem coannihilator_annihilator (U : Submodule A M) :
    coannihilator (annihilator k U) = U := by
  apply Submodule.restrictScalars_injective k
  rw [coannihilator_restrictScalars, annihilator_restrictScalars,
    Submodule.map_comap_eq_of_surjective (equivDual k A M).surjective,
    Subspace.dualAnnihilator_dualCoannihilator_eq]

/-- Over a field $k$, the contragredient coannihilator of $\top$ is $\bot$. -/
@[simp, grind =] theorem coannihilator_top :
    coannihilator (⊤ : Submodule Aᵐᵒᵖ (Contragredient k A M)) = ⊥ := by
  rw [← annihilator_bot (k := k), coannihilator_annihilator]

/-- Over a field $k$, contragredient annihilation reverses inclusion:
$U^\perp \le V^\perp \iff V \le U$. -/
@[simp, grind =] theorem annihilator_le_annihilator_iff (U V : Submodule A M) :
    annihilator k U ≤ annihilator k V ↔ V ≤ U := by
  rw [← Submodule.restrictScalars_le k, annihilator_restrictScalars, annihilator_restrictScalars,
    Submodule.comap_le_comap_iff_of_surjective (equivDual k A M).surjective,
    Subspace.dualAnnihilator_le_dualAnnihilator_iff, Submodule.restrictScalars_le]

/-- Over a field $k$, contragredient annihilation on $A$-submodules of $M$ is injective. -/
theorem annihilator_injective :
    Function.Injective (annihilator k : Submodule A M → Submodule Aᵐᵒᵖ (Contragredient k A M)) :=
  fun U V h ↦ by rw [← coannihilator_annihilator (k := k) U, h, coannihilator_annihilator]

/-- Over a field $k$, $U^\perp = \bot$ if and only if $U = \top$. -/
@[simp, grind =] theorem annihilator_eq_bot_iff (U : Submodule A M) :
    annihilator k U = ⊥ ↔ U = ⊤ := by
  rw [← annihilator_top (k := k) (A := A) (M := M), annihilator_injective.eq_iff]

/-- Over a field $k$, $U^\perp = \top$ if and only if $U = \bot$. -/
@[simp, grind =] theorem annihilator_eq_top_iff (U : Submodule A M) :
    annihilator k U = ⊤ ↔ U = ⊥ := by
  rw [← annihilator_bot (k := k) (A := A) (M := M), annihilator_injective.eq_iff]



section FiniteDimensionalSemiring
variable [FiniteDimensional k M]

/-- Dimension complementarity for contragredient annihilators: $\dim_k U + \dim_k U^\perp =
\dim_k M$. -/
theorem finrank_add_finrank_annihilator (U : Submodule A M) :
    Module.finrank k (U.restrictScalars k) +
      Module.finrank k ((annihilator k U).restrictScalars k) = Module.finrank k M := by
  rw [annihilator_restrictScalars, Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.finrank_map_eq, Subspace.finrank_add_finrank_dualAnnihilator_eq]

/-- When $M$ is finite-dimensional over a field $k$, taking the annihilator of $^\perp W$ recovers
$W$. -/
@[simp, grind =] theorem annihilator_coannihilator (W : Submodule Aᵐᵒᵖ (Contragredient k A M)) :
    annihilator k (coannihilator W) = W := by
  apply Submodule.restrictScalars_injective k
  rw [annihilator_restrictScalars, coannihilator_restrictScalars,
    Subspace.dualCoannihilator_dualAnnihilator_eq,
    Submodule.comap_map_eq_of_injective (equivDual k A M).injective]

/-- When $M$ is finite-dimensional over a field $k$, coannihilation turns meets into joins:
$^\perp(W_1 \sqcap W_2) = (^\perp W_1) \sqcup (^\perp W_2)$. -/
@[simp, grind =] theorem coannihilator_inf (W₁ W₂ : Submodule Aᵐᵒᵖ (Contragredient k A M)) :
    coannihilator (W₁ ⊓ W₂) = coannihilator W₁ ⊔ coannihilator W₂ := by
  apply Submodule.restrictScalars_injective k
  simp only [coannihilator_restrictScalars, Submodule.restrictScalars_inf,
    Submodule.restrictScalars_sup, Submodule.map_inf _ (equivDual k A M).injective,
    Subspace.dualCoannihilator_inf]

variable (k A M)

/-- **Annihilator lattice anti-isomorphism.** When $M$ is finite-dimensional over a field $k$,
contragredient annihilation defines an order isomorphism
$\mathrm{Sub}_A(M) \simeq_o \mathrm{Sub}_{A^{\mathrm{op}}}(M^\vee)^{\mathrm{op}}$ with inverse
given by coannihilation. -/
def submoduleOrderIso : Submodule A M ≃o (Submodule Aᵐᵒᵖ (Contragredient k A M))ᵒᵈ where
  toFun U := OrderDual.toDual (annihilator k U)
  invFun W := coannihilator (OrderDual.ofDual W)
  left_inv U := coannihilator_annihilator (k := k) U
  right_inv W := congrArg OrderDual.toDual (annihilator_coannihilator (k := k) (OrderDual.ofDual W))
  map_rel_iff' {U V} := annihilator_le_annihilator_iff (k := k) V U

variable {k A M}

/-- Applying `Algebra.Contragredient.submoduleOrderIso` yields `OrderDual.toDual (annihilator k U)`.
-/
@[simp, grind =] theorem submoduleOrderIso_apply (U : Submodule A M) :
    submoduleOrderIso k A M U = OrderDual.toDual (annihilator k U) := rfl

/-- Applying the inverse of `Algebra.Contragredient.submoduleOrderIso` to `OrderDual.toDual W`
yields `coannihilator W`. -/
@[simp, grind =] theorem submoduleOrderIso_symm_apply (W : Submodule Aᵐᵒᵖ (Contragredient k A M)) :
    (submoduleOrderIso k A M).symm (OrderDual.toDual W) = coannihilator W := rfl

private lemma algebraMap_end_contragredient_eq :
    ⇑(algebraMap k (Module.End Aᵐᵒᵖ (Contragredient k A M))) =
      ⇑(endOpAlgEquiv k A M) ∘ ⇑(MulOpposite.opEquiv (α := Module.End A M)) ∘
        ⇑(algebraMap k (Module.End A M)) :=
  funext fun c ↦ ((endOpAlgEquiv k A M).commutes c).symm

/-- **Contragredient Schur-splitting (surjectivity form).** For finite-dimensional $M$ over a
field $k$, every $A^{\mathrm{op}}$-endomorphism of $M^\vee$ is a $k$-scalar if and only if every
$A$-endomorphism of $M$ is a $k$-scalar. -/
theorem surjective_algebraMap_end_iff :
    Function.Surjective (algebraMap k (Module.End Aᵐᵒᵖ (Contragredient k A M))) ↔
      Function.Surjective (algebraMap k (Module.End A M)) := by
  rw [algebraMap_end_contragredient_eq, EquivLike.comp_surjective, EquivLike.comp_surjective]

/-- **Contragredient Schur-splitting (bijectivity form).** For finite-dimensional $M$ over a
field $k$, `algebraMap k (Module.End Aᵐᵒᵖ (Contragredient k A M))` is bijective if and only if
`algebraMap k (Module.End A M)` is bijective. -/
theorem bijective_algebraMap_end_iff :
    Function.Bijective (algebraMap k (Module.End Aᵐᵒᵖ (Contragredient k A M))) ↔
      Function.Bijective (algebraMap k (Module.End A M)) := by
  rw [algebraMap_end_contragredient_eq, EquivLike.comp_bijective, EquivLike.comp_bijective]

end FiniteDimensionalSemiring
end FieldSemiring

section FieldRing
variable {k A M : Type*} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]

/-- **Contragredient simplicity.** For finite-dimensional $M$ over a field $k$, $M^\vee$ is simple
over $A^{\mathrm{op}}$ if and only if $M$ is simple over $A$. -/
@[simp] theorem isSimpleModule_iff :
    IsSimpleModule Aᵐᵒᵖ (Contragredient k A M) ↔ IsSimpleModule A M := by
  rw [_root_.isSimpleModule_iff, _root_.isSimpleModule_iff,
    isSimpleOrder_iff_isSimpleOrder_orderDual (α := Submodule Aᵐᵒᵖ (Contragredient k A M)),
    (submoduleOrderIso k A M).isSimpleOrder_iff]

/-- **Contragredient simplicity instance.** If a finite-dimensional module $M$ over a field $k$ is
simple over $A$, its contragredient dual $M^\vee$ is simple over $A^{\mathrm{op}}$. -/
instance instIsSimpleModule [IsSimpleModule A M] :
    IsSimpleModule Aᵐᵒᵖ (Contragredient k A M) :=
  isSimpleModule_iff.mpr inferInstance

/-- **Contragredient semisimplicity.** For finite-dimensional $M$ over a field $k$, $M^\vee$ is
semisimple over $A^{\mathrm{op}}$ if and only if $M$ is semisimple over $A$. -/
@[simp] theorem isSemisimpleModule_iff :
    IsSemisimpleModule Aᵐᵒᵖ (Contragredient k A M) ↔ IsSemisimpleModule A M := by
  rw [_root_.isSemisimpleModule_iff, _root_.isSemisimpleModule_iff,
    complementedLattice_iff, complementedLattice_iff]
  refine ⟨fun h U ↦ ?_, fun h W ↦ ?_⟩
  · obtain ⟨W', hW'⟩ := h (annihilator k U)
    rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hW'
    refine ⟨coannihilator W', isCompl_iff.mpr ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩⟩
    · rw [← coannihilator_annihilator (k := k) U, ← coannihilator_sup, hW'.2, coannihilator_top]
    · rw [← coannihilator_annihilator (k := k) U, ← coannihilator_inf, hW'.1, coannihilator_bot]
  · obtain ⟨U', hU'⟩ := h (coannihilator W)
    rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hU'
    refine ⟨annihilator k U', isCompl_iff.mpr ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩⟩
    · rw [← annihilator_coannihilator (k := k) W, ← annihilator_sup, hU'.2, annihilator_top]
    · rw [← annihilator_coannihilator (k := k) W, ← annihilator_inf, hU'.1, annihilator_bot]

/-- **Contragredient central character compatibility.** Over an algebraically closed field $k$, for
any finite-dimensional simple $A$-module $M$, the central character of $M^\vee$ matches that of $M$
along `Subalgebra.centerOpAlgEquiv`: $\omega_{M^\vee}(\mathrm{op}(z)) = \omega_M(z)$. -/
@[simp] theorem centralCharacter_centerOpAlgEquiv [IsAlgClosed k] [IsSimpleModule A M]
    (z : Subalgebra.center k A) :
    TauCeti.centralCharacter k Aᵐᵒᵖ (Contragredient k A M) (Subalgebra.centerOpAlgEquiv k A z) =
      TauCeti.centralCharacter k A M z :=
  TauCeti.centralCharacter_eq_of_smul_eq
    ((forall_op_smul_eq_smul_iff (z : A) (TauCeti.centralCharacter k A M z)).mpr
      (TauCeti.smul_eq_centralCharacter_smul k A M z))

end FieldRing
end Contragredient
end Algebra
/-! ### Non-semisimple upper-triangular witness -/

namespace Submodule
section CompatibleEndSubmodule
variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- Compatible $(R, W.\mathrm{compatibleEndSubalgebra}, V)$-scalar tower on $V$. -/
instance instIsScalarTowerCompatibleEndSubalgebra (W : Submodule R V) :
    IsScalarTower R (PaperLib.Submodule.compatibleEndSubalgebra W) V :=
  Subalgebra.isScalarTower_mid (PaperLib.Submodule.compatibleEndSubalgebra W)

/-- Any $R$-submodule $W \le V$ canonically lifts to a submodule over its stabilizer subalgebra
`W.compatibleEndSubalgebra`. -/
def toCompatibleEndSubmodule (W : Submodule R V) :
    Submodule (PaperLib.Submodule.compatibleEndSubalgebra W) V :=
  { W with smul_mem' :=
      fun f v hv ↦ PaperLib.Submodule.mem_compatibleEndSubalgebra.mp f.property v hv }

/-- Carrier equality between `W.toCompatibleEndSubmodule` and `W`. -/
theorem toCompatibleEndSubmodule_def (W : Submodule R V) :
    (W.toCompatibleEndSubmodule : Set V) = (W : Set V) := rfl

/-- Membership in `W.toCompatibleEndSubmodule` coincides with membership in `W`. -/
@[simp, grind =] theorem mem_toCompatibleEndSubmodule (W : Submodule R V) (v : V) :
    v ∈ W.toCompatibleEndSubmodule ↔ v ∈ W := Iff.rfl

/-- Restricting scalars of `W.toCompatibleEndSubmodule` back to `R` recovers `W`. -/
@[simp, grind =] theorem restrictScalars_toCompatibleEndSubmodule (W : Submodule R V) :
    W.toCompatibleEndSubmodule.restrictScalars R = W := rfl

end CompatibleEndSubmodule

section UpperTriangularWitness
variable (k : Type*) [Field k]

/-- Over any field $k$, the lifted line $L = k \cdot (1, 0)$ is nonzero over $T_2(k)$. -/
theorem toCompatibleEndSubmodule_span_fin_two_ne_bot :
    (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule ≠ ⊥ := by
  intro hbot
  have h0 : ![(1 : k), 0] ∈ (⊥ : Submodule _ (Fin 2 → k)) :=
    SetLike.ext_iff.mp hbot ![(1 : k), 0] |>.mp (Submodule.mem_span_singleton_self ![(1 : k), 0])
  exact one_ne_zero (congrFun ((Submodule.mem_bot _).mp h0) 0)

/-- Over any field $k$, the lifted line $L = k \cdot (1, 0)$ is proper over $T_2(k)$. -/
theorem toCompatibleEndSubmodule_span_fin_two_ne_top :
    (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule ≠ ⊤ := by
  intro htop
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : ![(0 : k), 1] ∈
    (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule)
  simpa using congrFun hc 1

variable {k} in
private lemma mkEnd_mem_upperTriangular (f : Module.End k (Fin 2 → k)) (hf : f ![(1 : k), 0] = 0) :
    f ∈ PaperLib.Submodule.compatibleEndSubalgebra
      (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)) := by
  rw [PaperLib.Submodule.mem_compatibleEndSubalgebra]
  intro v hv
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul, hf, smul_zero]
  exact Submodule.zero_mem _

variable {k} in
/-- Over any field $k$, the lifted first coordinate line $L = k \cdot (1, 0)$ is the **unique**
proper nonzero $T_2(k)$-submodule of $k^2$. -/
theorem eq_bot_or_eq_top_or_eq_upperTriangularLine
    (U : Submodule
      (PaperLib.Submodule.compatibleEndSubalgebra
        (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)))
      (Fin 2 → k)) :
    U = ⊥ ∨ U = ⊤ ∨ U =
      (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  right
  let L0 : Submodule k (Fin 2 → k) := Submodule.span k {![(1 : k), 0]}
  by_cases h1 : ∃ u ∈ U, u 1 ≠ 0
  · left
    obtain ⟨u, hu, hu1⟩ := h1
    let E01 : Module.End k (Fin 2 → k) :=
      { toFun := fun v ↦ ![v 1, 0], map_add' := fun v w ↦ by ext i; fin_cases i <;> simp,
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
    let E11 : Module.End k (Fin 2 → k) :=
      { toFun := fun v ↦ ![0, v 1], map_add' := fun v w ↦ by ext i; fin_cases i <;> simp,
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
    have hE01 : E01 ∈ PaperLib.Submodule.compatibleEndSubalgebra L0 :=
      mkEnd_mem_upperTriangular E01 (by ext i; fin_cases i <;> simp [E01])
    have hE11 : E11 ∈ PaperLib.Submodule.compatibleEndSubalgebra L0 :=
      mkEnd_mem_upperTriangular E11 (by ext i; fin_cases i <;> simp [E11])
    have he0 : ![(1 : k), 0] ∈ U := by
      have hmem :
          (u 1)⁻¹ • ((⟨E01, hE01⟩ : PaperLib.Submodule.compatibleEndSubalgebra L0) • u) ∈ U :=
        Submodule.smul_mem (U.restrictScalars k) (u 1)⁻¹ (U.smul_mem _ hu)
      have hvec :
          (u 1)⁻¹ • ((⟨E01, hE01⟩ : PaperLib.Submodule.compatibleEndSubalgebra L0) • u) =
            ![(1 : k), 0] := by
        change (u 1)⁻¹ • (![u 1, 0] : Fin 2 → k) = ![(1 : k), 0]
        ext i; fin_cases i <;> simp [inv_mul_cancel₀ hu1]
      rwa [hvec] at hmem
    have he1 : ![(0 : k), 1] ∈ U := by
      have hmem :
          (u 1)⁻¹ • ((⟨E11, hE11⟩ : PaperLib.Submodule.compatibleEndSubalgebra L0) • u) ∈ U :=
        Submodule.smul_mem (U.restrictScalars k) (u 1)⁻¹ (U.smul_mem _ hu)
      have hvec :
          (u 1)⁻¹ • ((⟨E11, hE11⟩ : PaperLib.Submodule.compatibleEndSubalgebra L0) • u) =
            ![(0 : k), 1] := by
        change (u 1)⁻¹ • (![0, u 1] : Fin 2 → k) = ![(0 : k), 1]
        ext i; fin_cases i <;> simp [inv_mul_cancel₀ hu1]
      rwa [hvec] at hmem
    refine eq_top_iff.mpr fun v _ ↦ ?_
    have hv : v = v 0 • ![(1 : k), 0] + v 1 • ![(0 : k), 1] := by ext i; fin_cases i <;> simp
    exact hv ▸ U.add_mem (Submodule.smul_mem (U.restrictScalars k) (v 0) he0)
      (Submodule.smul_mem (U.restrictScalars k) (v 1) he1)
  · right
    push Not at h1
    obtain ⟨u, hu, hu0⟩ := U.ne_bot_iff.mp hbot
    have hu0_ne : u 0 ≠ 0 := fun h0 ↦ hu0 <| by ext i; fin_cases i <;> simp [h0, h1 u hu]
    have he0 : ![(1 : k), 0] ∈ U := by
      have hmem : (u 0)⁻¹ • u ∈ U := Submodule.smul_mem (U.restrictScalars k) (u 0)⁻¹ hu
      have hvec : (u 0)⁻¹ • u = ![(1 : k), 0] := by
        ext i; fin_cases i <;> simp [inv_mul_cancel₀ hu0_ne, h1 u hu]
      rwa [hvec] at hmem
    ext v
    rw [mem_toCompatibleEndSubmodule, Submodule.mem_span_singleton]
    refine ⟨fun hv ↦ ⟨v 0, ?_⟩, fun ⟨c, hc⟩ ↦ hc ▸ Submodule.smul_mem (U.restrictScalars k) c he0⟩
    ext i; fin_cases i <;> simp [h1 v hv]

/-- Over any field $k$, $k^2$ is **not** semisimple over the upper-triangular subalgebra $T_2(k)$
stabilizing $k \cdot (1, 0)$. -/
theorem not_isSemisimpleModule_upperTriangular :
    ¬ IsSemisimpleModule
      (PaperLib.Submodule.compatibleEndSubalgebra
        (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)))
      (Fin 2 → k) := by
  intro hss
  let L := (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule
  obtain ⟨U, hLU⟩ := hss.exists_isCompl L
  rcases eq_bot_or_eq_top_or_eq_upperTriangularLine U with rfl | rfl | rfl
  · exact toCompatibleEndSubmodule_span_fin_two_ne_top k (by simpa [L] using hLU.sup_eq_top)
  · exact toCompatibleEndSubmodule_span_fin_two_ne_bot k (by simpa [L] using hLU.inf_eq_bot)
  · exact toCompatibleEndSubmodule_span_fin_two_ne_top k (by simpa [L] using hLU.sup_eq_top)

/-- Over any field $k$, the contragredient dual $(k^2)^\vee$ is **not** semisimple over
$T_2(k)^{\mathrm{op}}$. -/
theorem not_isSemisimpleModule_contragredient_upperTriangular :
    ¬ IsSemisimpleModule
      (PaperLib.Submodule.compatibleEndSubalgebra
        (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)))ᵐᵒᵖ
      (Algebra.Contragredient k
        (PaperLib.Submodule.compatibleEndSubalgebra
          (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)))
        (Fin 2 → k)) := by
  rw [Algebra.Contragredient.isSemisimpleModule_iff (k := k)
    (A := PaperLib.Submodule.compatibleEndSubalgebra
      (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)))
    (M := Fin 2 → k)]
  exact not_isSemisimpleModule_upperTriangular k

/-- Over any field $k$, the contragredient annihilator $L^\perp \subseteq (k^2)^\vee$ of the
invariant coordinate line $L = k \cdot (1, 0)$ is $1$-dimensional over $k$. -/
theorem finrank_annihilator_upperTriangularLine :
    Module.finrank k
      ((Algebra.Contragredient.annihilator k
        (Submodule.span k {![(1 : k), 0]} :
          Submodule k (Fin 2 → k)).toCompatibleEndSubmodule).restrictScalars k) = 1 := by
  have hL : Module.finrank k
      ((Submodule.span k {![(1 : k), 0]} :
        Submodule k (Fin 2 → k)).toCompatibleEndSubmodule.restrictScalars k) = 1 := by
    rw [restrictScalars_toCompatibleEndSubmodule]
    exact finrank_span_singleton fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hsum := Algebra.Contragredient.finrank_add_finrank_annihilator (k := k)
    (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule
  rw [hL, Module.finrank_fin_fun] at hsum
  omega

/-- Complete concrete witness over $\mathbb{Q}$: on $M = \mathbb{Q}^2$ over the upper-triangular
stabilizer $T_2(\mathbb{Q}) = (\mathbb{Q} \cdot (1, 0)).\mathrm{compatibleEndSubalgebra}$,
neither $M$ nor $M^\vee$ is semisimple, and the lifted line $L = \mathbb{Q} \cdot (1, 0)$ is a
proper nonzero $T_2(\mathbb{Q})$-submodule whose contragredient annihilator $L^\perp$ is the unique
proper nonzero $T_2(\mathbb{Q})^{\mathrm{op}}$-submodule of $M^\vee$ and has $\mathbb{Q}$-dimension
$1$. -/
theorem upperTriangular_contragredient_rat_witness :
    let L0 : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {![(1 : ℚ), 0]}
    let L : Submodule (PaperLib.Submodule.compatibleEndSubalgebra L0) (Fin 2 → ℚ) :=
      L0.toCompatibleEndSubmodule
    let Lperp := Algebra.Contragredient.annihilator ℚ L
    ¬ IsSemisimpleModule (PaperLib.Submodule.compatibleEndSubalgebra L0) (Fin 2 → ℚ) ∧
      ¬ IsSemisimpleModule (PaperLib.Submodule.compatibleEndSubalgebra L0)ᵐᵒᵖ
        (Algebra.Contragredient ℚ (PaperLib.Submodule.compatibleEndSubalgebra L0) (Fin 2 → ℚ)) ∧
      L ≠ ⊥ ∧ L ≠ ⊤ ∧
      Lperp ≠ ⊥ ∧ Lperp ≠ ⊤ ∧
      Module.finrank ℚ (Lperp.restrictScalars ℚ) = 1 ∧
      ∀ W : Submodule (PaperLib.Submodule.compatibleEndSubalgebra L0)ᵐᵒᵖ
        (Algebra.Contragredient ℚ (PaperLib.Submodule.compatibleEndSubalgebra L0) (Fin 2 → ℚ)),
        W = ⊥ ∨ W = ⊤ ∨ W = Lperp := by
  refine ⟨not_isSemisimpleModule_upperTriangular ℚ,
    not_isSemisimpleModule_contragredient_upperTriangular ℚ,
    toCompatibleEndSubmodule_span_fin_two_ne_bot ℚ,
    toCompatibleEndSubmodule_span_fin_two_ne_top ℚ, ?_, ?_,
    finrank_annihilator_upperTriangularLine ℚ, fun W ↦ ?_⟩
  · exact mt (Algebra.Contragredient.annihilator_eq_bot_iff _).mp
      (toCompatibleEndSubmodule_span_fin_two_ne_top ℚ)
  · exact mt (Algebra.Contragredient.annihilator_eq_top_iff _).mp
      (toCompatibleEndSubmodule_span_fin_two_ne_bot ℚ)
  · rw [← Algebra.Contragredient.annihilator_coannihilator (k := ℚ) W]
    rcases eq_bot_or_eq_top_or_eq_upperTriangularLine (Algebra.Contragredient.coannihilator W) with
      h | h | h <;> simp [h]

end UpperTriangularWitness
end Submodule
end
