module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.BaseChange
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Finiteness
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.FixedPointIdeal
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Free
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Grading
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Grading.Connected
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Integral
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.IntegrallyClosed
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.LinearlyReductive
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Localization
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.MvPolynomial
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Polynomial
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Quotient
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Reynolds
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.ScalarExtension
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.SmashProduct
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.SymmetricAlgebra

import PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.Canonical

/-!
# Equivariant Comodule Algebra Morphisms, Regular Ergodicity, and Parity Coactions

Building directly on Layer 2's `TauCeti.Comodule` and `TauCeti.ComoduleAlgebra`, this module
develops bundled equivariant algebra homomorphisms and isomorphisms between right comodule algebras
over an `R`-bialgebra `H`, their functoriality on coinvariant subalgebras, injectivity of right
coactions, scalar ergodicity of regular right coactions, and the `ℤ/2ℤ` polynomial parity coaction
and reflection on `Polynomial ℤ`.

## Main declarations

- `TauCeti.ComoduleAlgebra.injective_coactAlgHom`: right counitality
  (`TauCeti.Comodule.coact_injective`) makes `ComoduleAlgebra.coactAlgHom` injective.
- `TauCeti.ComoduleAlgebra.Hom`, `TauCeti.ComoduleAlgebra.Hom.toComoduleHom`,
  `TauCeti.ComoduleAlgebra.Hom.id`, `TauCeti.ComoduleAlgebra.Hom.comp`,
  `TauCeti.ComoduleAlgebra.Hom.mapsTo_coinvariants`,
  `TauCeti.ComoduleAlgebra.Hom.coinvariantsMap`: bundled equivariant `R`-algebra homomorphisms
  between right `H`-comodule algebras, equipped with `FunLike`, `RingHomClass`, `AlgHomClass`,
  forgetful coercion to `TauCeti.Comodule.Hom`, identity and composition laws, and functorial
  restriction to `TauCeti.ComoduleAlgebra.coinvariants`.
- `TauCeti.ComoduleAlgebra.Equiv`, `TauCeti.ComoduleAlgebra.Equiv.toHom`,
  `TauCeti.ComoduleAlgebra.Equiv.symm`, `TauCeti.ComoduleAlgebra.Equiv.refl`,
  `TauCeti.ComoduleAlgebra.Equiv.trans`, `TauCeti.ComoduleAlgebra.Equiv.ofHomInv`,
  `TauCeti.ComoduleAlgebra.Equiv.coinvariantsEquiv`: bundled equivariant `R`-algebra equivalences
  between right `H`-comodule algebras, equipped with `EquivLike`, `RingEquivClass`,
  `AlgEquivClass`, inverse/reflexivity/transitivity combinators, and induced `R`-algebra
  equivalences on coinvariant subalgebras.
- `TauCeti.ComoduleAlgebra.one_mem_coinvariants`, `TauCeti.ComoduleAlgebra.trivial`,
  `TauCeti.ComoduleAlgebra.mem_coinvariants_trivial`,
  `TauCeti.ComoduleAlgebra.coinvariants_trivial_eq_top`,
  `TauCeti.Comodule.mem_fixedSubcomodule_self_iff`,
  `TauCeti.ComoduleAlgebra.mem_coinvariants_self_iff`,
  `TauCeti.ComoduleAlgebra.coinvariants_self_eq_bot`,
  `TauCeti.ComoduleAlgebra.single_notMem_coinvariants_instSelf`,
  `TauCeti.ComoduleAlgebra.single_one_notMem_coinvariants_addMonoidAlgebra_int`: unit coinvariance,
  trivial comodule algebra coinvariants, and regular coaction ergodicity characterizing fixed
  vectors of `(C, Δ)` and coinvariants of `(H, Δ)` as scalar multiples of `1`, together with
  `MonoidAlgebra R G` and `AddMonoidAlgebra ℤ ℤ` witnesses.
- `TauCeti.ComoduleAlgebra.zmod2PolyComoduleAlgebra`,
  `TauCeti.ComoduleAlgebra.X_sq_mem_coinvariants_zmod2Poly`,
  `TauCeti.ComoduleAlgebra.X_notMem_coinvariants_zmod2Poly`,
  `TauCeti.ComoduleAlgebra.zmod2PolyParityHom`,
  `TauCeti.ComoduleAlgebra.zmod2PolyParityEquiv`,
  `TauCeti.ComoduleAlgebra.zmod2PolyParityEquiv_ne_refl`: the `ℤ/2ℤ`-parity right comodule algebra
  structure on `Polynomial ℤ` sending `X ↦ X ⊗ₜ σ`, coinvariance of `X ^ 2` versus non-coinvariance
  of `X`, and the non-identity involutive equivariant reflection `X ↦ -X`.
-/

public section

open scoped TensorProduct

namespace TauCeti

/-! ### Regular fixed vectors -/

section ComoduleFoundations

universe u v w

/-- For an `R`-coalgebra `C` equipped with a group-like element `1 : C`, an element `c : C` lies in
the fixed subcomodule of the regular right `C`-comodule `Comodule.instSelf R C` if and only if
`c = ε(c) • 1`. -/
theorem Comodule.mem_fixedSubcomodule_self_iff {R : Type u} {C : Type v}
    [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C] [One C]
    (h1 : IsGroupLikeElem R (1 : C)) {c : C} :
    c ∈ Comodule.fixedSubcomodule R C C ↔ c = Coalgebra.counit (R := R) c • (1 : C) := by
  rw [Comodule.mem_fixedSubcomodule, Comodule.instSelf_coact]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg ((TensorProduct.lid R C).toLinearMap ∘ₗ
      (Coalgebra.counit (R := R)).rTensor C) h
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Coalgebra.rTensor_counit_comul,
      TensorProduct.lid_tmul, one_smul, LinearMap.rTensor_tmul] using h'
  · conv_lhs => rw [h]
    rw [map_smul, h1.comul_eq_tmul_self, TensorProduct.smul_tmul', ← h]

end ComoduleFoundations

namespace ComoduleAlgebra

/-! ### Injectivity of comodule algebra coactions -/

section CoactInjective

universe u v w

/-- For any right `H`-comodule algebra `A` over an `R`-bialgebra `H`, the coaction algebra
homomorphism `coactAlgHom R H A : A →ₐ[R] A ⊗[R] H` is injective. -/
theorem injective_coactAlgHom (R : Type u) (H : Type v) (A : Type w)
    [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A]
    [ComoduleAlgebra R H A] :
    Function.Injective (coactAlgHom R H A) := by
  intro x y hxy
  apply Comodule.coact_injective (R := R) (C := H) (M := A)
  simpa only [coactAlgHom_apply] using hxy

/-- In any right `H`-comodule algebra `A`, the multiplicative identity `1 : A` is coinvariant. -/
theorem one_mem_coinvariants {R : Type u} {H : Type v} {A : Type w}
    [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A]
    [ComoduleAlgebra R H A] :
    (1 : A) ∈ coinvariants R H A :=
  (coinvariants R H A).one_mem

end CoactInjective

/-! ### Bundled equivariant algebra homomorphisms -/

section Hom

universe u v w w' w'' w'''

/-- Bundled equivariant `R`-algebra homomorphism between right `H`-comodule algebras `A` and `B`,
intertwining the coaction algebra homomorphisms:
`(coactAlgHom R H B).comp toAlgHom = (map toAlgHom id).comp (coactAlgHom R H A)`. -/
structure Hom (R : Type u) (H : Type v) (A : Type w) (B : Type w')
    [CommSemiring R] [Semiring H] [Bialgebra R H]
    [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
    [Semiring B] [Algebra R B] [ComoduleAlgebra R H B] extends A →ₐ[R] B where
  /-- Coaction equivariance of the underlying `R`-algebra homomorphism. -/
  map_coact' :
    (coactAlgHom R H B).comp toAlgHom =
      (Algebra.TensorProduct.map toAlgHom (AlgHom.id R H)).comp (coactAlgHom R H A)

namespace Hom

variable {R : Type u} {H : Type v} {A : Type w} {B : Type w'} {C : Type w''} {D : Type w'''}
variable [CommSemiring R] [Semiring H] [Bialgebra R H]
variable [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
variable [Semiring B] [Algebra R B] [ComoduleAlgebra R H B]
variable [Semiring C] [Algebra R C] [ComoduleAlgebra R H C]
variable [Semiring D] [Algebra R D] [ComoduleAlgebra R H D]

/-- `FunLike` instance coercing a `ComoduleAlgebra.Hom` to a function `A → B`. -/
instance instFunLike : FunLike (Hom R H A B) A B where
  coe f := f.toAlgHom
  coe_injective f g h := by
    cases f; cases g; congr
    exact AlgHom.ext (congr_fun h)

/-- `RingHomClass` instance on `ComoduleAlgebra.Hom`. -/
instance instRingHomClass : RingHomClass (Hom R H A B) A B where
  map_mul f := f.toAlgHom.map_mul'
  map_one f := f.toAlgHom.map_one'
  map_add f := f.toAlgHom.map_add'
  map_zero f := f.toAlgHom.map_zero'

/-- `AlgHomClass` instance on `ComoduleAlgebra.Hom`. -/
instance instAlgHomClass : AlgHomClass (Hom R H A B) R A B where
  commutes f := f.toAlgHom.commutes'

/-- Coercion of `f.toAlgHom` to a function `A → B` equals `⇑f`. -/
@[simp, grind =]
theorem coe_toAlgHom (f : Hom R H A B) : ⇑f.toAlgHom = f := (rfl)

/-- Pointwise evaluation of `f.toAlgHom` at `a` equals `f a`. -/
@[simp, grind =]
theorem toAlgHom_apply (f : Hom R H A B) (a : A) : f.toAlgHom a = f a := (rfl)

/-- Coercion of `Hom.mk f hf` to a function `A → B` equals `⇑f`. -/
@[simp]
theorem coe_mk (f : A →ₐ[R] B) (hf) : ((⟨f, hf⟩ : Hom R H A B) : A → B) = f := (rfl)

/-- Two equivariant comodule algebra homomorphisms are equal iff they agree pointwise. -/
@[ext]
theorem ext {f g : Hom R H A B} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Coaction equivariance of `f : Hom R H A B` as an equality of `R`-algebra homomorphisms. -/
theorem map_coactAlgHom (f : Hom R H A B) :
    (coactAlgHom R H B).comp f.toAlgHom =
      (Algebra.TensorProduct.map f.toAlgHom (AlgHom.id R H)).comp (coactAlgHom R H A) :=
  f.map_coact'

/-- Pointwise coaction equivariance of `f : Hom R H A B` in terms of `Algebra.TensorProduct.map`. -/
theorem coact_apply (f : Hom R H A B) (a : A) :
    Comodule.coact (R := R) (C := H) (f a) =
      Algebra.TensorProduct.map f.toAlgHom (AlgHom.id R H)
        (Comodule.coact (R := R) (C := H) a) := by
  have h := DFunLike.congr_fun f.map_coact' a
  simpa only [AlgHom.comp_apply, coactAlgHom_apply, toAlgHom_apply] using h

/-- Pointwise coaction equivariance of `f : Hom R H A B` in terms of `TensorProduct.map`. -/
@[simp, grind =]
theorem map_coact_apply (f : Hom R H A B) (a : A) :
    TensorProduct.map f.toAlgHom.toLinearMap LinearMap.id (Comodule.coact (R := R) (C := H) a) =
      Comodule.coact (R := R) (C := H) (f a) := by
  have hlin := congrArg AlgHom.toLinearMap f.map_coact'
  have ha := LinearMap.congr_fun hlin a
  simpa only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, toLinearMap_coactAlgHom,
    Algebra.TensorProduct.toLinearMap_map, AlgHom.toLinearMap_id,
    TensorProduct.AlgebraTensorModule.map_eq, AlgHom.toLinearMap_apply, toAlgHom_apply] using
    ha.symm

/-- Forgetful conversion from `ComoduleAlgebra.Hom` to `Comodule.Hom`. -/
def toComoduleHom (f : Hom R H A B) : Comodule.Hom R H A B where
  toLinearMap := f.toAlgHom.toLinearMap
  map_coact := LinearMap.ext fun a ↦ f.map_coact_apply a

/-- Pointwise evaluation of `f.toComoduleHom` at `a` equals `f a`. -/
@[simp, grind =]
theorem toComoduleHom_apply (f : Hom R H A B) (a : A) : f.toComoduleHom a = f a := (rfl)

/-- Underlying `R`-linear map of `f.toComoduleHom` equals `f.toAlgHom.toLinearMap`. -/
@[simp]
theorem toLinearMap_toComoduleHom (f : Hom R H A B) :
    f.toComoduleHom.toLinearMap = f.toAlgHom.toLinearMap := (rfl)

variable (R H A) in
/-- Identity equivariant comodule algebra homomorphism on `A`. -/
def id : Hom R H A A where
  toAlgHom := AlgHom.id R A
  map_coact' := by ext a; simp

/-- Pointwise evaluation of `Hom.id R H A` at `a` returns `a`. -/
@[simp, grind =]
theorem id_apply (a : A) : id R H A a = a := (rfl)

/-- Underlying `R`-algebra homomorphism of `Hom.id R H A` is `AlgHom.id R A`. -/
@[simp]
theorem toAlgHom_id : (id R H A).toAlgHom = AlgHom.id R A := (rfl)

/-- Underlying right `H`-comodule homomorphism of `Hom.id R H A` is `Comodule.Hom.id R H A`. -/
@[simp]
theorem toComoduleHom_id : (id R H A).toComoduleHom = Comodule.Hom.id R H A := by
  ext a; rfl

/-- Composition `g.comp f` of equivariant comodule algebra homomorphisms. -/
def comp (g : Hom R H B C) (f : Hom R H A B) : Hom R H A C where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_coact' := by
    rw [← AlgHom.comp_assoc, g.map_coact', AlgHom.comp_assoc, f.map_coact',
      ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]

/-- Pointwise evaluation of `g.comp f` at `a` equals `g (f a)`. -/
@[simp, grind =]
theorem comp_apply (g : Hom R H B C) (f : Hom R H A B) (a : A) :
    g.comp f a = g (f a) := (rfl)

/-- Underlying `R`-algebra homomorphism of `g.comp f` is `g.toAlgHom.comp f.toAlgHom`. -/
@[simp]
theorem toAlgHom_comp (g : Hom R H B C) (f : Hom R H A B) :
    (g.comp f).toAlgHom = g.toAlgHom.comp f.toAlgHom := (rfl)

/-- Underlying right `H`-comodule homomorphism of `g.comp f` is
`g.toComoduleHom.comp f.toComoduleHom`. -/
@[simp]
theorem toComoduleHom_comp (g : Hom R H B C) (f : Hom R H A B) :
    (g.comp f).toComoduleHom = g.toComoduleHom.comp f.toComoduleHom := by
  ext a; rfl

/-- Right identity law `f.comp (id R H A) = f` for `ComoduleAlgebra.Hom`. -/
@[simp]
theorem comp_id (f : Hom R H A B) : f.comp (id R H A) = f := by ext a; rfl

/-- Left identity law `(id R H B).comp f = f` for `ComoduleAlgebra.Hom`. -/
@[simp]
theorem id_comp (f : Hom R H A B) : (id R H B).comp f = f := by ext a; rfl

/-- Associativity `(h.comp g).comp f = h.comp (g.comp f)` for `ComoduleAlgebra.Hom`. -/
@[simp]
theorem comp_assoc (h : Hom R H C D) (g : Hom R H B C) (f : Hom R H A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext a; rfl

/-- Every equivariant comodule algebra homomorphism maps `coinvariants R H A` into
`coinvariants R H B`. -/
theorem mapsTo_coinvariants (f : Hom R H A B) {a : A} (ha : a ∈ coinvariants R H A) :
    f a ∈ coinvariants R H B :=
  map_mem_coinvariants f.toAlgHom f.coact_apply ha

/-- Induced `R`-algebra homomorphism `coinvariants R H A →ₐ[R] coinvariants R H B` obtained by
restricting `f : Hom R H A B`. -/
noncomputable def coinvariantsMap (f : Hom R H A B) :
    coinvariants R H A →ₐ[R] coinvariants R H B :=
  (f.toAlgHom.comp (coinvariants R H A).val).codRestrict (coinvariants R H B)
    fun x ↦ f.mapsTo_coinvariants x.property

/-- Definitional unfolding of `Hom.coinvariantsMap`. -/
theorem coinvariantsMap_def (f : Hom R H A B) :
    f.coinvariantsMap =
      (f.toAlgHom.comp (coinvariants R H A).val).codRestrict (coinvariants R H B)
        fun x ↦ f.mapsTo_coinvariants x.property := (rfl)

/-- Coercing `f.coinvariantsMap x` to `B` evaluates `f` at `(x : A)`. -/
@[simp, grind =]
theorem coinvariantsMap_apply (f : Hom R H A B) (x : coinvariants R H A) :
    (f.coinvariantsMap x : B) = f x := (rfl)

/-- Restricting `Hom.id` to coinvariants yields `AlgHom.id`. -/
@[simp]
theorem coinvariantsMap_id :
    (id R H A).coinvariantsMap = AlgHom.id R (coinvariants R H A) := by
  ext x; rfl

/-- Restricting a composite `g.comp f` to coinvariants composes the coinvariant maps. -/
@[simp]
theorem coinvariantsMap_comp (g : Hom R H B C) (f : Hom R H A B) :
    (g.comp f).coinvariantsMap = g.coinvariantsMap.comp f.coinvariantsMap := by
  ext x; rfl

end Hom

end Hom

/-! ### Bundled equivariant algebra isomorphisms -/

section Equiv

universe u v w w' w'' w'''

/-- Bundled equivariant `R`-algebra equivalence between right `H`-comodule algebras `A` and `B`,
extending `A ≃ₐ[R] B` with coaction intertwining. -/
structure Equiv (R : Type u) (H : Type v) (A : Type w) (B : Type w')
    [CommSemiring R] [Semiring H] [Bialgebra R H]
    [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
    [Semiring B] [Algebra R B] [ComoduleAlgebra R H B] extends A ≃ₐ[R] B where
  /-- Coaction equivariance of the forward `R`-algebra equivalence. -/
  map_coact' :
    (coactAlgHom R H B).comp toAlgEquiv.toAlgHom =
      (Algebra.TensorProduct.map toAlgEquiv.toAlgHom (AlgHom.id R H)).comp (coactAlgHom R H A)

namespace Equiv

variable {R : Type u} {H : Type v} {A : Type w} {B : Type w'} {C : Type w''}
variable [CommSemiring R] [Semiring H] [Bialgebra R H]
variable [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
variable [Semiring B] [Algebra R B] [ComoduleAlgebra R H B]
variable [Semiring C] [Algebra R C] [ComoduleAlgebra R H C]

/-- `EquivLike` instance on `ComoduleAlgebra.Equiv`. -/
instance instEquivLike : EquivLike (Equiv R H A B) A B where
  coe e := e.toAlgEquiv
  inv e := e.toAlgEquiv.symm
  left_inv e := e.toAlgEquiv.left_inv
  right_inv e := e.toAlgEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr
    exact AlgEquiv.ext (congr_fun h)

/-- `RingEquivClass` instance on `ComoduleAlgebra.Equiv`. -/
instance instRingEquivClass : RingEquivClass (Equiv R H A B) A B where
  map_mul e := e.toAlgEquiv.map_mul'
  map_add e := e.toAlgEquiv.map_add'

/-- `AlgEquivClass` instance on `ComoduleAlgebra.Equiv`. -/
instance instAlgEquivClass : AlgEquivClass (Equiv R H A B) R A B where
  map_smulₛₗ e := e.toAlgEquiv.map_smul'

/-- Coercion of `e.toAlgEquiv` to a function `A → B` equals `⇑e`. -/
@[simp, grind =]
theorem coe_toAlgEquiv (e : Equiv R H A B) : ⇑e.toAlgEquiv = e := (rfl)

/-- Pointwise evaluation of `e.toAlgEquiv` at `a` equals `e a`. -/
@[simp, grind =]
theorem toAlgEquiv_apply (e : Equiv R H A B) (a : A) : e.toAlgEquiv a = e a := (rfl)

/-- Two equivariant comodule algebra equivalences are equal iff they agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : Equiv R H A B} (h : ∀ a : A, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying forward equivariant morphism `Hom R H A B` of `e : Equiv R H A B`. -/
def toHom (e : Equiv R H A B) : Hom R H A B where
  toAlgHom := e.toAlgEquiv.toAlgHom
  map_coact' := e.map_coact'

/-- Pointwise evaluation of `e.toHom` at `a` equals `e a`. -/
@[simp, grind =]
theorem toHom_apply (e : Equiv R H A B) (a : A) : e.toHom a = e a := (rfl)

/-- Underlying `R`-algebra homomorphism of `e.toHom` equals `e.toAlgEquiv.toAlgHom`. -/
@[simp]
theorem toAlgHom_toHom (e : Equiv R H A B) : e.toHom.toAlgHom = e.toAlgEquiv.toAlgHom := (rfl)

/-- The forgetful map `Equiv.toHom` from equivariant equivalences to equivariant homomorphisms
is injective. -/
theorem toHom_injective : Function.Injective (toHom : Equiv R H A B → Hom R H A B) := by
  intro e₁ e₂ h
  ext a
  exact DFunLike.congr_fun h a

/-- Inverse equivariant comodule algebra equivalence `e.symm : Equiv R H B A`. -/
def symm (e : Equiv R H A B) : Equiv R H B A where
  toAlgEquiv := e.toAlgEquiv.symm
  map_coact' := by
    let f : A →ₐ[R] B := e.toAlgEquiv.toAlgHom
    let g : B →ₐ[R] A := e.toAlgEquiv.symm.toAlgHom
    have hmap :
        (Algebra.TensorProduct.map f (AlgHom.id R H)).comp
          (Algebra.TensorProduct.map g (AlgHom.id R H)) = AlgHom.id R (B ⊗[R] H) := by
      rw [← Algebra.TensorProduct.map_comp, AlgEquiv.comp_symm, AlgHom.id_comp,
        Algebra.TensorProduct.map_id]
    have hinj : Function.Injective (Algebra.TensorProduct.map f (AlgHom.id R H)) :=
      Function.LeftInverse.injective
        (g := Algebra.TensorProduct.map g (AlgHom.id R H)) fun z ↦ by
          exact DFunLike.congr_fun (by
            rw [← Algebra.TensorProduct.map_comp, AlgEquiv.symm_comp, AlgHom.id_comp,
              Algebra.TensorProduct.map_id] :
            (Algebra.TensorProduct.map g (AlgHom.id R H)).comp
              (Algebra.TensorProduct.map f (AlgHom.id R H)) = AlgHom.id R (A ⊗[R] H)) z
    apply AlgHom.ext
    intro b
    apply hinj
    have h1 : Algebra.TensorProduct.map f (AlgHom.id R H) (coactAlgHom R H A (g b)) =
        coactAlgHom R H B (e.toAlgEquiv (e.toAlgEquiv.symm b)) :=
      (DFunLike.congr_fun e.map_coact' (g b)).symm
    have h2 : Algebra.TensorProduct.map f (AlgHom.id R H)
        (Algebra.TensorProduct.map g (AlgHom.id R H) (coactAlgHom R H B b)) =
        coactAlgHom R H B b :=
      DFunLike.congr_fun hmap (coactAlgHom R H B b)
    simp only [AlgHom.comp_apply]
    rw [h1, AlgEquiv.apply_symm_apply, h2]

/-- Underlying `R`-algebra equivalence of `e.symm` is `e.toAlgEquiv.symm`. -/
@[simp, grind =]
theorem toAlgEquiv_symm (e : Equiv R H A B) : e.symm.toAlgEquiv = e.toAlgEquiv.symm := (rfl)

/-- Left-inverse pointwise evaluation `e.symm (e a) = a` for `ComoduleAlgebra.Equiv`. -/
@[simp, grind =]
theorem symm_apply_apply (e : Equiv R H A B) (a : A) : e.symm (e a) = a :=
  e.toAlgEquiv.symm_apply_apply a

/-- Right-inverse pointwise evaluation `e (e.symm b) = b` for `ComoduleAlgebra.Equiv`. -/
@[simp, grind =]
theorem apply_symm_apply (e : Equiv R H A B) (b : B) : e (e.symm b) = b :=
  e.toAlgEquiv.apply_symm_apply b

/-- Double inversion `e.symm.symm` recovers `e`. -/
@[simp]
theorem symm_symm (e : Equiv R H A B) : e.symm.symm = e := by ext a; rfl

/-- Inversion `Equiv.symm` is a bijection between `Equiv R H A B` and `Equiv R H B A`. -/
theorem symm_bijective : Function.Bijective (symm : Equiv R H A B → Equiv R H B A) :=
  Function.bijective_iff_has_inverse.mpr ⟨symm, symm_symm, symm_symm⟩

/-- Left-inverse composition `e.symm.toHom.comp e.toHom = Hom.id R H A`. -/
@[simp]
theorem symm_toHom_comp_toHom (e : Equiv R H A B) : e.symm.toHom.comp e.toHom = Hom.id R H A := by
  ext a; exact e.symm_apply_apply a

/-- Right-inverse composition `e.toHom.comp e.symm.toHom = Hom.id R H B`. -/
@[simp]
theorem toHom_comp_symm_toHom (e : Equiv R H A B) : e.toHom.comp e.symm.toHom = Hom.id R H B := by
  ext b; exact e.apply_symm_apply b

variable (R H A) in
/-- Reflexive identity equivariant equivalence on `A`. -/
def refl : Equiv R H A A where
  toAlgEquiv := AlgEquiv.refl
  map_coact' := (Hom.id R H A).map_coact'

/-- Definitional underlying `AlgEquiv` of `Equiv.refl`. -/
theorem refl_def : (refl R H A).toAlgEquiv = AlgEquiv.refl := (rfl)

/-- Pointwise evaluation of `Equiv.refl R H A` at `a` returns `a`. -/
@[simp, grind =]
theorem refl_apply (a : A) : refl R H A a = a := (rfl)

/-- Forward equivariant morphism of `Equiv.refl R H A` is `Hom.id R H A`. -/
@[simp]
theorem toHom_refl : (refl R H A).toHom = Hom.id R H A := by ext a; rfl

/-- The inverse of `Equiv.refl R H A` is `Equiv.refl R H A`. -/
@[simp]
theorem symm_refl : (refl R H A).symm = refl R H A := by ext a; rfl

/-- Canonical `Inhabited` instance on `Equiv R H A A`, given by `Equiv.refl`. -/
instance instInhabited : Inhabited (Equiv R H A A) := ⟨refl R H A⟩

/-- Transitive composition `e₁.trans e₂ : Equiv R H A C` of equivariant equivalences. -/
def trans (e₁ : Equiv R H A B) (e₂ : Equiv R H B C) : Equiv R H A C where
  toAlgEquiv := e₁.toAlgEquiv.trans e₂.toAlgEquiv
  map_coact' := (e₂.toHom.comp e₁.toHom).map_coact'

/-- Definitional underlying `AlgEquiv` of `Equiv.trans`. -/
theorem trans_def (e₁ : Equiv R H A B) (e₂ : Equiv R H B C) :
    (e₁.trans e₂).toAlgEquiv = e₁.toAlgEquiv.trans e₂.toAlgEquiv := (rfl)

/-- Pointwise evaluation of `e₁.trans e₂` at `a` equals `e₂ (e₁ a)`. -/
@[simp, grind =]
theorem trans_apply (e₁ : Equiv R H A B) (e₂ : Equiv R H B C) (a : A) :
    e₁.trans e₂ a = e₂ (e₁ a) := (rfl)

/-- Forward equivariant morphism of `e₁.trans e₂` is `e₂.toHom.comp e₁.toHom`. -/
@[simp]
theorem toHom_trans (e₁ : Equiv R H A B) (e₂ : Equiv R H B C) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := by ext a; rfl

/-- The inverse of `e₁.trans e₂` is `e₂.symm.trans e₁.symm`. -/
@[simp]
theorem symm_trans (e₁ : Equiv R H A B) (e₂ : Equiv R H B C) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := by ext c; rfl

/-- Left unit law for `Equiv.trans` with `Equiv.refl`. -/
@[simp]
theorem refl_trans (e : Equiv R H A B) : (refl R H A).trans e = e := by ext a; rfl

/-- Right unit law for `Equiv.trans` with `Equiv.refl`. -/
@[simp]
theorem trans_refl (e : Equiv R H A B) : e.trans (refl R H B) = e := by ext a; rfl

/-- Associativity of transitive composition `Equiv.trans`. -/
theorem trans_assoc {D : Type w'''} [Semiring D] [Algebra R D] [ComoduleAlgebra R H D]
    (e₁ : Equiv R H A B) (e₂ : Equiv R H B C) (e₃ : Equiv R H C D) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext a; rfl

/-- Right inverse law `e.trans e.symm = Equiv.refl`. -/
@[simp]
theorem self_trans_symm (e : Equiv R H A B) : e.trans e.symm = refl R H A := by
  ext a; exact e.symm_apply_apply a

/-- Left inverse law `e.symm.trans e = Equiv.refl`. -/
@[simp]
theorem symm_trans_self (e : Equiv R H A B) : e.symm.trans e = refl R H B := by
  ext b; exact e.apply_symm_apply b

/-- Construct an equivariant equivalence `Equiv R H A B` from mutually inverse equivariant
morphisms `f : Hom R H A B` and `g : Hom R H B A`. -/
def ofHomInv (f : Hom R H A B) (g : Hom R H B A)
    (hfg : g.comp f = Hom.id R H A) (hgf : f.comp g = Hom.id R H B) : Equiv R H A B where
  toAlgEquiv := AlgEquiv.ofAlgHom f.toAlgHom g.toAlgHom
    (AlgHom.ext fun b ↦ DFunLike.congr_fun hgf b)
    (AlgHom.ext fun a ↦ DFunLike.congr_fun hfg a)
  map_coact' := f.map_coact'

/-- Definitional forward morphism of `Equiv.ofHomInv`. -/
theorem ofHomInv_def (f : Hom R H A B) (g : Hom R H B A)
    (hfg : g.comp f = Hom.id R H A) (hgf : f.comp g = Hom.id R H B) :
    (ofHomInv f g hfg hgf).toHom = f := by ext a; rfl

/-- Pointwise evaluation of `Equiv.ofHomInv f g hfg hgf` at `a` equals `f a`. -/
@[simp, grind =]
theorem ofHomInv_apply (f : Hom R H A B) (g : Hom R H B A)
    (hfg : g.comp f = Hom.id R H A) (hgf : f.comp g = Hom.id R H B) (a : A) :
    ofHomInv f g hfg hgf a = f a := (rfl)

/-- Pointwise evaluation of `(Equiv.ofHomInv f g hfg hgf).symm` at `b` equals `g b`. -/
@[simp, grind =]
theorem ofHomInv_symm_apply (f : Hom R H A B) (g : Hom R H B A)
    (hfg : g.comp f = Hom.id R H A) (hgf : f.comp g = Hom.id R H B) (b : B) :
    (ofHomInv f g hfg hgf).symm b = g b := (rfl)

/-- Induced `R`-algebra equivalence `coinvariants R H A ≃ₐ[R] coinvariants R H B` associated with an
equivariant equivalence `e : Equiv R H A B`. -/
noncomputable def coinvariantsEquiv (e : Equiv R H A B) :
    coinvariants R H A ≃ₐ[R] coinvariants R H B :=
  AlgEquiv.ofAlgHom e.toHom.coinvariantsMap e.symm.toHom.coinvariantsMap
    (by rw [← Hom.coinvariantsMap_comp, e.toHom_comp_symm_toHom, Hom.coinvariantsMap_id])
    (by rw [← Hom.coinvariantsMap_comp, e.symm_toHom_comp_toHom, Hom.coinvariantsMap_id])

/-- Definitional forward algebra map of `Equiv.coinvariantsEquiv`. -/
theorem coinvariantsEquiv_def (e : Equiv R H A B) :
    e.coinvariantsEquiv.toAlgHom = e.toHom.coinvariantsMap := (rfl)

/-- Coercing `e.coinvariantsEquiv x` to `B` evaluates `e` at `(x : A)`. -/
@[simp, grind =]
theorem coinvariantsEquiv_apply (e : Equiv R H A B) (x : coinvariants R H A) :
    (e.coinvariantsEquiv x : B) = e x := (rfl)

/-- Coercing `e.coinvariantsEquiv.symm y` to `A` evaluates `e.symm` at `(y : B)`. -/
@[simp, grind =]
theorem coinvariantsEquiv_symm_apply (e : Equiv R H A B) (y : coinvariants R H B) :
    (e.coinvariantsEquiv.symm y : A) = e.symm y := (rfl)

/-- `Equiv.coinvariantsEquiv` maps `Equiv.refl` to `AlgEquiv.refl`. -/
@[simp]
theorem coinvariantsEquiv_refl :
    (refl R H A).coinvariantsEquiv = AlgEquiv.refl := by
  ext x; rfl

/-- `Equiv.coinvariantsEquiv` commutes with `Equiv.symm`. -/
@[simp]
theorem coinvariantsEquiv_symm (e : Equiv R H A B) :
    e.symm.coinvariantsEquiv = e.coinvariantsEquiv.symm := by
  ext y; rfl

/-- `Equiv.coinvariantsEquiv` preserves transitive composition `Equiv.trans`. -/
@[simp]
theorem coinvariantsEquiv_trans (e₁ : Equiv R H A B) (e₂ : Equiv R H B C) :
    (e₁.trans e₂).coinvariantsEquiv = e₁.coinvariantsEquiv.trans e₂.coinvariantsEquiv := by
  ext x; rfl

end Equiv

end Equiv

/-! ### Regular coaction ergodicity and group-algebra witnesses -/

section RegularErgodicity

universe u v

/-- Any element `h : H` outside `⊥ : Subalgebra R H` is not coinvariant in the regular comodule
algebra `H`. -/
theorem notMem_coinvariants_instSelf_of_notMem_bot {R : Type u} {H : Type v}
    [CommSemiring R] [Semiring H] [Bialgebra R H] {h : H} (hh : h ∉ (⊥ : Subalgebra R H)) :
    h ∉ coinvariants R H H := by
  rwa [coinvariants_self_eq_bot]

/-- Over a nontrivial commutative semiring `R`, any basis element `MonoidAlgebra.single g 1` with
`g ≠ 1` in `MonoidAlgebra R G` is not coinvariant under the regular comultiplication coaction. -/
theorem single_notMem_coinvariants_instSelf {R : Type u} [CommSemiring R] [Nontrivial R]
    {G : Type v} [Monoid G] {g : G} (hg : g ≠ 1) :
    MonoidAlgebra.single g (1 : R) ∉ coinvariants R (MonoidAlgebra R G) (MonoidAlgebra R G) := by
  refine notMem_coinvariants_instSelf_of_notMem_bot ?_
  rw [Algebra.mem_bot]
  rintro ⟨r, hr⟩
  have h1 := congrArg (fun x : MonoidAlgebra R G ↦ x.coeff g) hr
  simp only [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one, MonoidAlgebra.coeff_single] at h1
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hg] at h1
  exact zero_ne_one h1

/-- Concrete `[Nontrivial]` regular-coaction witness on `AddMonoidAlgebra ℤ ℤ`: the generator
`AddMonoidAlgebra.single 1 1` is not coinvariant. -/
theorem single_one_notMem_coinvariants_addMonoidAlgebra_int :
    AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ) ∉
      coinvariants ℤ (AddMonoidAlgebra ℤ ℤ) (AddMonoidAlgebra ℤ ℤ) := by
  rw [mem_coinvariants_self_iff]
  intro h
  have h1 := congrArg (fun p : AddMonoidAlgebra ℤ ℤ ↦ p.coeff (1 : ℤ)) h
  have hrhs : (algebraMap ℤ (AddMonoidAlgebra ℤ ℤ)
      (Coalgebra.counit (R := ℤ) (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)))).coeff (1 : ℤ) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by decide : (1 : ℤ) ≠ 0)]
  rw [hrhs, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

end RegularErgodicity

/-! ### `ℤ/2ℤ` parity coaction and equivariant reflection on `Polynomial ℤ` -/

section ZMod2PolynomialParity

private noncomputable def zmod2PolyCoactAlgHom :
    Polynomial ℤ →ₐ[ℤ] Polynomial ℤ ⊗[ℤ] MonoidAlgebra ℤ (Multiplicative (ZMod 2)) :=
  Polynomial.aeval
    ((Polynomial.X : Polynomial ℤ) ⊗ₜ[ℤ]
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ))

private lemma zmod2PolyCoactAlgHom_monomial (n : ℕ) (c : ℤ) :
    zmod2PolyCoactAlgHom (Polynomial.monomial n c) =
      (Polynomial.monomial n c) ⊗ₜ[ℤ]
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2) ^ n) (1 : ℤ) := by
  have hpow : zmod2PolyCoactAlgHom ((Polynomial.X : Polynomial ℤ) ^ n) =
      (Polynomial.X ^ n) ⊗ₜ[ℤ]
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2) ^ n) (1 : ℤ) := by
    rw [map_pow, zmod2PolyCoactAlgHom, Polynomial.aeval_X]
    induction n with
    | zero => simp [MonoidAlgebra.one_def, Algebra.TensorProduct.one_def]
    | succ k ih =>
      rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single,
        one_mul, ← pow_succ, ← pow_succ]
  have hsmul : zmod2PolyCoactAlgHom (c • (Polynomial.X : Polynomial ℤ) ^ n) =
      c • zmod2PolyCoactAlgHom ((Polynomial.X : Polynomial ℤ) ^ n) :=
    zmod2PolyCoactAlgHom.toLinearMap.map_smul c (Polynomial.X ^ n)
  rw [← Polynomial.smul_X_eq_monomial, hsmul, hpow, TensorProduct.smul_tmul']

/-- The `ℤ/2ℤ`-parity grading right comodule algebra structure on `Polynomial ℤ` over the integer
group bialgebra `MonoidAlgebra ℤ (Multiplicative (ZMod 2))`, sending `X ↦ X ⊗ₜ σ` where
`σ = Multiplicative.ofAdd 1` is the nontrivial element of `ZMod 2`. -/
@[instance_reducible]
noncomputable def zmod2PolyComoduleAlgebra :
    ComoduleAlgebra ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (Polynomial ℤ) where
  coact := zmod2PolyCoactAlgHom.toLinearMap
  coassoc := by
    refine LinearMap.ext fun p ↦ Polynomial.induction_on' p
      (fun q r hq hr ↦ by simp only [LinearMap.comp_apply, map_add] at hq hr ⊢; rw [hq, hr])
      fun n c ↦ ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, zmod2PolyCoactAlgHom_monomial,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.assoc_tmul, MonoidAlgebra.comul_single, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply]
  lTensor_counit_comp_coact := by
    refine LinearMap.ext fun p ↦ Polynomial.induction_on' p
      (fun q r hq hr ↦ by simp only [LinearMap.comp_apply, map_add] at hq hr ⊢; rw [hq, hr])
      fun n c ↦ ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, zmod2PolyCoactAlgHom_monomial,
      LinearMap.lTensor_tmul, MonoidAlgebra.counit_single, Bialgebra.counit_one,
      LinearMap.flip_apply, TensorProduct.mk_apply]
  coact_one := map_one zmod2PolyCoactAlgHom
  coact_mul := map_mul zmod2PolyCoactAlgHom

section WithZMod2Instance

attribute [local instance] zmod2PolyComoduleAlgebra

/-- Explicit formula for the coaction of `zmod2PolyComoduleAlgebra` on `p : Polynomial ℤ`. -/
@[simp, grind =]
theorem zmod2Poly_coact_apply (p : Polynomial ℤ) :
    Comodule.coact (R := ℤ) (C := MonoidAlgebra ℤ (Multiplicative (ZMod 2))) p =
      Polynomial.aeval
        ((Polynomial.X : Polynomial ℤ) ⊗ₜ[ℤ]
          MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ)) p := (rfl)

/-- Definitional unfolding of the algebra coaction of `zmod2PolyComoduleAlgebra`. -/
theorem zmod2PolyComoduleAlgebra_coactAlgHom_def :
    coactAlgHom ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (Polynomial ℤ) =
      Polynomial.aeval
        ((Polynomial.X : Polynomial ℤ) ⊗ₜ[ℤ]
          MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ)) :=
  AlgHom.ext fun p ↦ (coactAlgHom_apply p).trans (zmod2Poly_coact_apply p)

/-- Positive `[Nontrivial]` witness: under `zmod2PolyComoduleAlgebra`, the non-scalar polynomial
`X ^ 2 : Polynomial ℤ` is coinvariant. -/
theorem X_sq_mem_coinvariants_zmod2Poly :
    (Polynomial.X : Polynomial ℤ) ^ 2 ∈
      coinvariants ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (Polynomial ℤ) := by
  rw [mem_coinvariants, zmod2Poly_coact_apply]
  simp only [sq, map_mul, Polynomial.aeval_X, Algebra.TensorProduct.tmul_mul_tmul,
    MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h2, ofAdd_zero, MonoidAlgebra.one_def]

/-- Negative `[Nontrivial]` witness: under `zmod2PolyComoduleAlgebra`, the indeterminate
`X : Polynomial ℤ` is not coinvariant. -/
theorem X_notMem_coinvariants_zmod2Poly :
    (Polynomial.X : Polynomial ℤ) ∉
      coinvariants ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (Polynomial ℤ) := by
  rw [mem_coinvariants, zmod2Poly_coact_apply, Polynomial.aeval_X]
  intro heq
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let coeffSigma : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) →ₗ[ℤ] ℤ :=
    { toFun := fun x ↦ x.coeff σ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let proj : (Polynomial ℤ ⊗[ℤ] MonoidAlgebra ℤ (Multiplicative (ZMod 2))) →ₗ[ℤ] ℤ :=
    TensorProduct.lift (((LinearMap.mul ℤ ℤ).comp (Polynomial.lcoeff ℤ 1)).compl₂ coeffSigma)
  have h1 := congrArg proj heq
  have hlhs : proj ((Polynomial.X : Polynomial ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single σ (1 : ℤ)) = 1 := by
    change (Polynomial.X : Polynomial ℤ).coeff 1 * (MonoidAlgebra.single σ (1 : ℤ)).coeff σ = 1
    simp
  have hrhs : proj ((Polynomial.X : Polynomial ℤ) ⊗ₜ[ℤ]
      (1 : MonoidAlgebra ℤ (Multiplicative (ZMod 2)))) = 0 := by
    change (Polynomial.X : Polynomial ℤ).coeff 1 *
      (1 : MonoidAlgebra ℤ (Multiplicative (ZMod 2))).coeff σ = 0
    rw [Polynomial.coeff_X_one, one_mul, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (by decide : σ ≠ 1)]
  rw [hlhs, hrhs] at h1
  exact one_ne_zero h1

/-- Equivariant parity reflection morphism `τ : Polynomial ℤ → Polynomial ℤ` sending `X ↦ -X` with
respect to `zmod2PolyComoduleAlgebra`. -/
noncomputable def zmod2PolyParityHom :
    Hom ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (Polynomial ℤ) (Polynomial ℤ) where
  toAlgHom := Polynomial.aeval (-Polynomial.X : Polynomial ℤ)
  map_coact' := Polynomial.algHom_ext <| by
    simp [zmod2PolyComoduleAlgebra_coactAlgHom_def, TensorProduct.neg_tmul]

/-- Definitional underlying algebra homomorphism of `zmod2PolyParityHom`. -/
theorem zmod2PolyParityHom_def :
    zmod2PolyParityHom.toAlgHom = Polynomial.aeval (-Polynomial.X : Polynomial ℤ) := (rfl)

/-- Pointwise evaluation of `zmod2PolyParityHom` substitutes `-X` into `p : Polynomial ℤ`. -/
@[simp, grind =]
theorem zmod2PolyParityHom_apply (p : Polynomial ℤ) :
    zmod2PolyParityHom p = Polynomial.aeval (-Polynomial.X : Polynomial ℤ) p := (rfl)

/-- `zmod2PolyParityHom` is an involution (`τ ∘ τ = id`). -/
@[simp, grind =]
theorem zmod2PolyParityHom_comp_self :
    zmod2PolyParityHom.comp zmod2PolyParityHom =
      Hom.id ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (Polynomial ℤ) := by
  have h : (Polynomial.aeval (-Polynomial.X : Polynomial ℤ)).comp
      (Polynomial.aeval (-Polynomial.X : Polynomial ℤ)) = AlgHom.id ℤ (Polynomial ℤ) :=
    Polynomial.algHom_ext (by simp [AlgHom.comp_apply])
  exact Hom.ext fun p ↦ AlgHom.congr_fun h p

/-- `zmod2PolyParityHom` is distinct from the identity equivariant morphism. -/
theorem zmod2PolyParityHom_ne_id :
    zmod2PolyParityHom ≠ Hom.id ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (Polynomial ℤ) := by
  intro h
  have hX : zmod2PolyParityHom (Polynomial.X : Polynomial ℤ) =
      Hom.id ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (Polynomial ℤ) Polynomial.X :=
    DFunLike.congr_fun h Polynomial.X
  rw [zmod2PolyParityHom_apply, Hom.id_apply, Polynomial.aeval_X] at hX
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) hX
  simp at hcoeff

/-- Self-inverse equivariant parity equivalence `X ↦ -X` on `Polynomial ℤ` with respect to
`zmod2PolyComoduleAlgebra`. -/
noncomputable def zmod2PolyParityEquiv :
    Equiv ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (Polynomial ℤ) (Polynomial ℤ) :=
  Equiv.ofHomInv zmod2PolyParityHom zmod2PolyParityHom
    zmod2PolyParityHom_comp_self zmod2PolyParityHom_comp_self

/-- Definitional forward morphism of `zmod2PolyParityEquiv`. -/
theorem zmod2PolyParityEquiv_def :
    zmod2PolyParityEquiv.toHom = zmod2PolyParityHom := by ext p; rfl

/-- Pointwise evaluation of `zmod2PolyParityEquiv` substitutes `-X` into `p : Polynomial ℤ`. -/
@[simp, grind =]
theorem zmod2PolyParityEquiv_apply (p : Polynomial ℤ) :
    zmod2PolyParityEquiv p = Polynomial.aeval (-Polynomial.X : Polynomial ℤ) p := (rfl)

/-- `zmod2PolyParityEquiv` is self-inverse (`zmod2PolyParityEquiv.symm = zmod2PolyParityEquiv`). -/
@[simp, grind =]
theorem zmod2PolyParityEquiv_symm :
    zmod2PolyParityEquiv.symm = zmod2PolyParityEquiv := by ext p; rfl

/-- Non-triviality witness: `zmod2PolyParityEquiv` is distinct from `Equiv.refl`. -/
theorem zmod2PolyParityEquiv_ne_refl :
    zmod2PolyParityEquiv ≠
      Equiv.refl ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (Polynomial ℤ) := by
  intro h
  apply zmod2PolyParityHom_ne_id
  rw [← zmod2PolyParityEquiv_def, h, Equiv.toHom_refl]

end WithZMod2Instance

end ZMod2PolynomialParity

end ComoduleAlgebra

end TauCeti
