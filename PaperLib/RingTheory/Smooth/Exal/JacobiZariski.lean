module

public import PaperLib.RingTheory.Smooth.Exal.DerivationTorsor
public import PaperLib.RingTheory.Smooth.Exal.ModuleStructure
public import Mathlib.RingTheory.Etale.Basic

import PaperLib.RingTheory.Smooth.Exal.FormallySmooth

/-!
# Base-Ring Change and Grothendieck's Jacobi–Zariski Exact Sequence for `Exal`

For a tower of commutative rings `A → B → C` and a `C`-module `M`, this module constructs
base-ring restriction and derivation-twisted extensions and proves Grothendieck's six-term
Jacobi–Zariski exact sequence:

1. **Base-ring restriction & lift promotion**: `PaperLib.SquareZeroExtension.restrictScalars A`
   descends to `PaperLib.Exal.restrictScalarsLinearMap A : Exal B C M →ₗ[C] Exal A C M`, while
   `PaperLib.SquareZeroExtension.ofLift F l` promotes an `A`-extension along `l : Lift F B` to a
   `B`-extension recovering `F` over `A`.
2. **Derivation-twisted extensions**: `d : Derivation A B M` twists `TrivSqZeroExt C M` via
   `b ↦ inl (algebraMap B C b) + inr (d b)` into `PaperLib.SquareZeroExtension.ofDerivationTwist`,
   inducing the `C`-linear connecting homomorphism
   `PaperLib.Exal.jacobiZariskiConnectingHom : Derivation A B M →ₗ[C] Exal B C M`.
3. **Six-term exactness & base change**: `0 → Der_B(C, M) → Der_A(C, M) → Der_A(B, M) →
   Exal_B(C, M) → Exal_A(C, M) → Exal_A(B, M)` is unconditionally exact, yielding étale
   base-change isomorphisms and smooth extension/injectivity corollaries.
4. **Augmentation witness**: along `ℤ → Polynomial ℤ → ℤ` (`f ↦ f.eval 0`), `∂` is a `ℤ`-linear
   isomorphism sending `f ↦ (Polynomial.derivative f).eval 0` to a nonzero class killed over `ℤ`.

## Main definitions

- `PaperLib.Derivation.restrictScalarsLinearMap`,
  `PaperLib.Derivation.restrictScalarsLinearEquivOfFormallyEtale`: base-ring restriction on
  derivations and its isomorphism for formally étale intermediate algebras.
- `PaperLib.SquareZeroExtension.restrictScalars`,
  `PaperLib.SquareZeroExtension.restrictScalarsRingEquiv`,
  `PaperLib.SquareZeroExtension.structureMapLift`,
  `PaperLib.SquareZeroExtension.restrictScalarsMap`,
  `PaperLib.SquareZeroExtension.Splitting.restrictScalars`: base-ring restriction for square-zero
  extensions, morphisms, and splittings.
- `PaperLib.SquareZeroExtension.ofLift`, `PaperLib.SquareZeroExtension.ofLiftRingEquiv`,
  `PaperLib.SquareZeroExtension.ofLiftRestrictScalarsHom`: promotion of an `A`-extension along a
  lift `l : Lift F B` to a `B`-extension.
- `PaperLib.SquareZeroExtension.derivationTwistAlgHom`,
  `PaperLib.SquareZeroExtension.ofDerivationTwist`,
  `PaperLib.SquareZeroExtension.ofDerivationTwistRingEquiv`: derivation-twisted square-zero
  extension `C ⊕_d M` attached to `d : Derivation A B M`.
- `PaperLib.Exal.restrictScalars`, `PaperLib.Exal.restrictScalarsLinearMap`,
  `PaperLib.Exal.jacobiZariskiConnectingHom`,
  `PaperLib.Exal.restrictScalarsLinearEquivOfFormallyEtale`: base-ring restriction, connecting
  homomorphism, and formally étale base-change isomorphism on `Exal`.
- `PaperLib.Exal.intEvalZeroAlgebra`, `PaperLib.Exal.jacobiZariskiAugmentationEquiv`,
  `PaperLib.Exal.evalZeroDerivIntPolynomial`: augmentation-tower witness along
  `ℤ → Polynomial ℤ → ℤ`.

## Main results

- `PaperLib.Derivation.injective_restrictScalars`,
  `PaperLib.Derivation.injective_restrictScalarsLinearMap`,
  `PaperLib.Derivation.exact_restrictScalars_compAlgebraMap`
- `PaperLib.Exal.algebraMap_smul_eq_smul`,
  `PaperLib.Exal.exact_compAlgebraMap_jacobiZariskiConnectingHom`,
  `PaperLib.Exal.exact_jacobiZariskiConnectingHom_restrictScalars`,
  `PaperLib.Exal.exact_restrictScalars_pullback`
- `PaperLib.Derivation.surjective_compAlgebraMap_of_formallySmooth`,
  `PaperLib.Exal.injective_pullback_of_formallySmooth`
- `PaperLib.Exal.jacobiZariskiConnectingHom_evalZeroDeriv_ne_zero`

## References

- A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : IV. Étude locale des
  schémas et des morphismes de schémas, Première partie*, Publ. Math. IHÉS 20 (1964),
  DOI: 10.1007/bf02684747, Proposition 20.2.3.
- S. Lichtenbaum and M. Schlessinger, *The Cotangent Complex of a Morphism*,
  Trans. Amer. Math. Soc. 128 (1967), 41–70, DOI: 10.1090/s0002-9947-1967-0209339-1.
- L. Illusie, *Complexe Cotangent et Déformations I*, Lecture Notes in Math. 239,
  Springer-Verlag (1971), DOI: 10.1007/bfb0059052, Chapter III, Proposition 1.2.4.
-/

public section
universe w u v' v t t'
namespace PaperLib
open scoped PaperLib.Exal PaperLib.SquareZeroExtension PaperLib.Derivation PaperLib.Algebra

/-! ### 1. Derivation exactness along an algebra tower -/

namespace Derivation
section TowerExactness

variable (A : Type u) {B : Type v'} {C : Type v} {M : Type t}
  [CommSemiring A] [CommSemiring B] [CommSemiring C] [Algebra A C] [Algebra B C]
  [AddCommMonoid M] [Module A M] [Module B M] [Module C M] [LinearMap.CompatibleSMul C M A B]

/-- Base-ring restriction `Derivation B C M → Derivation A C M` is injective. -/
theorem injective_restrictScalars :
    Function.Injective
      (_root_.Derivation.restrictScalars A : _root_.Derivation B C M → _root_.Derivation A C M) :=
  fun _ _ h ↦ by ext c; exact _root_.Derivation.congr_fun h c

section Linear
variable [SMulCommClass A C M] [SMulCommClass B C M]

/-- Base-ring restriction of derivations bundled as `Derivation B C M →ₗ[C] Derivation A C M`. -/
def restrictScalarsLinearMap : _root_.Derivation B C M →ₗ[C] _root_.Derivation A C M where
  toFun := _root_.Derivation.restrictScalars A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Function-level formula for `PaperLib.Derivation.restrictScalarsLinearMap A`. -/
theorem restrictScalarsLinearMap_def :
    ⇑(restrictScalarsLinearMap A : _root_.Derivation B C M →ₗ[C] _root_.Derivation A C M) =
      _root_.Derivation.restrictScalars A := (rfl)

/-- Pointwise evaluation formula for `PaperLib.Derivation.restrictScalarsLinearMap A`. -/
@[simp, grind =] theorem restrictScalarsLinearMap_apply (D : _root_.Derivation B C M) :
    restrictScalarsLinearMap A D = D.restrictScalars A := (rfl)

/-- The `C`-linear base-ring restriction `restrictScalarsLinearMap A` is injective. -/
theorem injective_restrictScalarsLinearMap :
    Function.Injective
      (restrictScalarsLinearMap A : _root_.Derivation B C M →ₗ[C] _root_.Derivation A C M) :=
  injective_restrictScalars A
end Linear
end TowerExactness

/-- Exactness of `0 → Der_B(C, M) → Der_A(C, M) → Der_A(B, M)` at `Der_A(C, M)` for any tower
`A → B → C` and `C`-module `M`: an `A`-derivation `D : C → M` is `B`-linear if and only if
`D.compAlgebraMap B = 0`. -/
theorem exact_restrictScalars_compAlgebraMap {A : Type u} {B : Type v'} {C : Type v} {M : Type t}
    [CommSemiring A] [CommSemiring B] [CommSemiring C] [Algebra A B] [Algebra A C] [Algebra B C]
    [IsScalarTower A B C] [AddCommMonoid M] [Module A M] [Module B M] [Module C M]
    [IsScalarTower A B M] [IsScalarTower A C M] [IsScalarTower B C M] :
    Function.Exact
      (restrictScalarsLinearMap A : _root_.Derivation B C M →ₗ[C] _root_.Derivation A C M)
      (_root_.Derivation.compAlgebraMapL A B C M) := by
  intro D; refine ⟨fun hD ↦ ?_, ?_⟩
  · refine ⟨{
      toLinearMap :=
        { toFun := D
          map_add' := D.map_add
          map_smul' b c := by
            have hb : D (algebraMap B C b) = 0 := _root_.Derivation.congr_fun hD b
            rw [RingHom.id_apply, _root_.Algebra.smul_def, D.leibniz, hb, smul_zero, add_zero,
              algebraMap_smul] }
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }, ?_⟩
    ext c; rfl
  · rintro ⟨d, rfl⟩; ext b; exact d.map_algebraMap b
end Derivation

/-! ### 2. Base-ring restriction and lift promotion of square-zero extensions -/

open CategoryTheory TauCeti
open TrivSqZeroExt hiding map map_id

namespace SquareZeroExtension
open TauCeti.SquareZeroExtension
noncomputable section RestrictAndLift

section RestrictScalars

variable {B : Type v'} {C : Type v} {M : Type t} [CommRing B] [CommRing C] [Algebra B C]
  [AddCommGroup M] [Module C M]

private def RestrictRing (A : Type u) (E : SquareZeroExtension.{w} B C M) : Type w :=
  Function.const (Type u) E.Ring A

private instance instCommRingRestrictRing (A : Type u) (E : SquareZeroExtension.{w} B C M) :
    CommRing (RestrictRing A E) := E.commRing

private instance instAlgebraRestrictRing (A : Type u) [CommRing A] [Algebra A B]
    (E : SquareZeroExtension.{w} B C M) :
    Algebra A (RestrictRing A E) := _root_.Algebra.compHom E.Ring (algebraMap A B)

/-- Restrict the base ring of a square-zero `B`-extension `E` of `C` by `M` along a tower
`A → B → C` to obtain a square-zero `A`-extension `restrictScalars A E` of `C` by `M`. -/
def restrictScalars (A : Type u) [CommRing A] [Algebra A B] [Algebra A C]
    [IsScalarTower A B C] (E : SquareZeroExtension.{w} B C M) :
    SquareZeroExtension.{w} A C M where
  Ring := RestrictRing A E
  π :=
    { toRingHom := (E.π.toRingHom : RestrictRing A E →+* C)
      commutes' a := by
        change E.π (algebraMap B E.Ring (algebraMap A B a)) = algebraMap A C a
        rw [E.π.commutes, ← IsScalarTower.algebraMap_apply A B C] }
  π_surjective := E.π_surjective
  ι := (E.ι : M →+ RestrictRing A E)
  ι_injective := E.ι_injective
  exact := E.exact
  mul_ι := E.mul_ι

/-- Canonical ring isomorphism `(restrictScalars A E).Ring ≃+* E.Ring` identifying the underlying
rings of `restrictScalars A E` and `E`. -/
def restrictScalarsRingEquiv (A : Type u) [CommRing A] [Algebra A B] [Algebra A C]
    [IsScalarTower A B C] (E : SquareZeroExtension.{w} B C M) :
    (restrictScalars A E).Ring ≃+* E.Ring :=
  RingEquiv.refl E.Ring

section RestrictAPI

variable (A : Type u) [CommRing A] [Algebra A B] [Algebra A C] [IsScalarTower A B C]
  (E : SquareZeroExtension.{w} B C M)

/-- `restrictScalarsRingEquiv A E` intertwines the projections onto `C`. -/
@[simp, grind =] theorem π_restrictScalarsRingEquiv (x : (restrictScalars A E).Ring) :
    E.π (restrictScalarsRingEquiv A E x) = (restrictScalars A E).π x := (rfl)

/-- The inverse of `restrictScalarsRingEquiv A E` intertwines the projections onto `C`. -/
@[simp, grind =] theorem restrictScalars_π_symm (x : E.Ring) :
    (restrictScalars A E).π ((restrictScalarsRingEquiv A E).symm x) = E.π x := (rfl)

/-- `restrictScalarsRingEquiv A E` intertwines the kernel inclusions `ι`. -/
@[simp, grind =] theorem restrictScalarsRingEquiv_ι (m : M) :
    restrictScalarsRingEquiv A E ((restrictScalars A E).ι m) = E.ι m := (rfl)

/-- The inverse of `restrictScalarsRingEquiv A E` intertwines the kernel inclusions `ι`. -/
@[simp, grind =] theorem restrictScalarsRingEquiv_symm_ι (m : M) :
    (restrictScalarsRingEquiv A E).symm (E.ι m) = (restrictScalars A E).ι m := (rfl)

/-- `restrictScalarsRingEquiv A E` maps the restricted `A`-algebra structure map to
`algebraMap B E.Ring ∘ algebraMap A B`. -/
@[simp, grind =] theorem restrictScalarsRingEquiv_algebraMap (a : A) :
    restrictScalarsRingEquiv A E (algebraMap A (restrictScalars A E).Ring a) =
      algebraMap B E.Ring (algebraMap A B a) := (rfl)

/-- The `B`-algebra structure map `B → E.Ring` viewed as an `A`-algebra lift of `B → C` along
`restrictScalars A E`. -/
def structureMapLift : Lift (restrictScalars A E) B where
  toAlgHom := { toRingHom := (algebraMap B E.Ring : B →+* (restrictScalars A E).Ring),
                commutes' _ := rfl }
  π_toAlgHom b := E.π.commutes b

/-- Function-level identification of `structureMapLift A E` via `restrictScalarsRingEquiv`. -/
theorem structureMapLift_def :
    ⇑(restrictScalarsRingEquiv A E) ∘ ⇑(structureMapLift A E).toAlgHom = algebraMap B E.Ring :=
  (rfl)

/-- Pointwise formula for `structureMapLift A E` under `restrictScalarsRingEquiv A E`. -/
@[simp, grind =] theorem restrictScalarsRingEquiv_structureMapLift_apply (b : B) :
    restrictScalarsRingEquiv A E ((structureMapLift A E).toAlgHom b) = algebraMap B E.Ring b :=
  (rfl)

/-- Functoriality of `PaperLib.SquareZeroExtension.restrictScalars` on morphisms of extensions. -/
def restrictScalarsMap {E F : SquareZeroExtension.{w} B C M} (φ : E ⟶ F) :
    restrictScalars A E ⟶ restrictScalars A F where
  toAlgHom :=
    { toRingHom := (φ.toAlgHom.toRingHom :
        (restrictScalars A E).Ring →+* (restrictScalars A F).Ring)
      commutes' a := φ.toAlgHom.commutes (algebraMap A B a) }
  π_toAlgHom := φ.π_toAlgHom
  toAlgHom_ι := φ.toAlgHom_ι

/-- `restrictScalarsMap A φ` agrees with `φ` under the canonical ring equivalences. -/
@[simp, grind =] theorem restrictScalarsRingEquiv_restrictScalarsMap_apply
    {E F : SquareZeroExtension.{w} B C M} (φ : E ⟶ F) (x : (restrictScalars A E).Ring) :
    restrictScalarsRingEquiv A F ((restrictScalarsMap A φ).toAlgHom x) =
      φ.toAlgHom (restrictScalarsRingEquiv A E x) := (rfl)

/-- Base-ring restriction of a `B`-algebra splitting of `E` to an `A`-algebra splitting of
`restrictScalars A E`. -/
def Splitting.restrictScalars {E : SquareZeroExtension.{w} B C M} (s : E.Splitting) :
    (restrictScalars A E).Splitting where
  toAlgHom :=
    { toRingHom := (s.toAlgHom.toRingHom : C →+* (SquareZeroExtension.restrictScalars A E).Ring)
      commutes' a := by
        change s.toAlgHom (algebraMap A C a) = algebraMap B E.Ring (algebraMap A B a)
        rw [IsScalarTower.algebraMap_apply A B C, s.toAlgHom.commutes] }
  π_toAlgHom := s.π_toAlgHom

/-- `Splitting.restrictScalars A s` agrees with `s` under `restrictScalarsRingEquiv A E`. -/
@[simp, grind =] theorem restrictScalarsRingEquiv_splitting_restrictScalars_apply
    {E : SquareZeroExtension.{w} B C M} (s : E.Splitting) (c : C) :
    restrictScalarsRingEquiv A E ((Splitting.restrictScalars A s).toAlgHom c) = s.toAlgHom c :=
  (rfl)

private theorem mem_fiberProduct_of_restrictScalars {E₁ E₂ : SquareZeroExtension.{w} B C M}
    (p : AlgHom.pullback (restrictScalars A E₁).π (restrictScalars A E₂).π) :
    p.val ∈ AlgHom.pullback E₁.π E₂.π :=
  AlgHom.mem_pullback_iff.2 (AlgHom.mem_pullback_iff.1 p.property)

private def baerSumRestrictScalarsHom (E₁ E₂ : SquareZeroExtension.{w} B C M) :
    baerSum (restrictScalars A E₁) (restrictScalars A E₂) ⟶
      restrictScalars A (baerSum E₁ E₂) :=
  baerSumLift
    { toFun p := (baerSumMk E₁ E₂ ⟨p.val, mem_fiberProduct_of_restrictScalars A p⟩ :
        (restrictScalars A (baerSum E₁ E₂)).Ring)
      map_one' := (congrArg (baerSumMk E₁ E₂) (Subtype.ext rfl)).trans (map_one _)
      map_mul' p q := (congrArg (baerSumMk E₁ E₂) (Subtype.ext rfl)).trans
        (map_mul (baerSumMk E₁ E₂) ⟨p.val, mem_fiberProduct_of_restrictScalars A p⟩
          ⟨q.val, mem_fiberProduct_of_restrictScalars A q⟩)
      map_zero' := (congrArg (baerSumMk E₁ E₂) (Subtype.ext rfl)).trans (map_zero _)
      map_add' p q := (congrArg (baerSumMk E₁ E₂) (Subtype.ext rfl)).trans
        (map_add (baerSumMk E₁ E₂) ⟨p.val, mem_fiberProduct_of_restrictScalars A p⟩
          ⟨q.val, mem_fiberProduct_of_restrictScalars A q⟩)
      commutes' a := (congrArg (baerSumMk E₁ E₂) (Subtype.ext rfl)).trans
        ((baerSumMk E₁ E₂).commutes (algebraMap A B a)) }
    (fun p ↦ π_baerSumMk (E := E₁) (F := E₂) ⟨p.val, mem_fiberProduct_of_restrictScalars A p⟩)
    (fun m n ↦ (congrArg (baerSumMk E₁ E₂) (Subtype.ext rfl)).trans (baerSumMk_ι_ι E₁ E₂ m n))

private def pushoutRestrictScalarsHom {N : Type t'} [AddCommGroup N] [Module C N]
    (E : SquareZeroExtension.{w} B C M) (f : M →ₗ[C] N) :
    (restrictScalars A E).pushout f ⟶ restrictScalars A (E.pushout f) :=
  pushoutDesc (restrictScalars A (E.pushout f))
    { toRingHom := ((E.toPushout f).toRingHom :
        (restrictScalars A E).Ring →+* (restrictScalars A (E.pushout f)).Ring)
      commutes' a := (E.toPushout f).commutes (algebraMap A B a) }
    (E.π_toPushout f) (E.toPushout_ι f)

end RestrictAPI

private def restrictScalarsSelfHom (E : SquareZeroExtension.{w} B C M) :
    restrictScalars B E ⟶ E where
  toAlgHom := { toRingHom := RingHom.id E.Ring, commutes' _ := rfl }
  π_toAlgHom _ := rfl
  toAlgHom_ι _ := rfl

private def restrictScalarsCompHom (A₀ : Type*) (A : Type u) [CommRing A₀] [CommRing A]
    [Algebra A₀ A] [Algebra A₀ B] [Algebra A₀ C] [Algebra A B] [Algebra A C]
    [IsScalarTower A₀ A B] [IsScalarTower A₀ A C] [IsScalarTower A₀ B C] [IsScalarTower A B C]
    (E : SquareZeroExtension.{w} B C M) :
    restrictScalars A₀ (restrictScalars A E) ⟶ restrictScalars A₀ E where
  toAlgHom :=
    { toRingHom := RingHom.id E.Ring
      commutes' a₀ := by
        change algebraMap B E.Ring (algebraMap A B (algebraMap A₀ A a₀)) =
          algebraMap B E.Ring (algebraMap A₀ B a₀)
        rw [← IsScalarTower.algebraMap_apply A₀ A B] }
  π_toAlgHom _ := rfl
  toAlgHom_ι _ := rfl

end RestrictScalars

section OfLift

variable {A : Type u} {B : Type v'} {C : Type v} {M : Type t}
  [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [Algebra B C]
  [AddCommGroup M] [Module C M]

private def LiftRing (F : SquareZeroExtension.{w} A C M) (l : Lift F B) : Type w :=
  Function.const (Lift F B) F.Ring l

private instance instCommRingLiftRing (F : SquareZeroExtension.{w} A C M) (l : Lift F B) :
    CommRing (LiftRing F l) := F.commRing

private instance instAlgebraLiftRing (F : SquareZeroExtension.{w} A C M) (l : Lift F B) :
    Algebra B (LiftRing F l) := l.toAlgHom.toRingHom.toAlgebra

/-- Promote a square-zero `A`-extension `F` of `C` by `M` to a `B`-extension along an `A`-algebra
lift `l : Lift F B` of `algebraMap B C : B → C`. -/
def ofLift (F : SquareZeroExtension.{w} A C M) (l : Lift F B) :
    SquareZeroExtension.{w} B C M where
  Ring := LiftRing F l
  π := { toRingHom := (F.π.toRingHom : LiftRing F l →+* C), commutes' := l.π_toAlgHom }
  π_surjective := F.π_surjective
  ι := (F.ι : M →+ LiftRing F l)
  ι_injective := F.ι_injective
  exact := F.exact
  mul_ι := F.mul_ι

/-- Canonical ring isomorphism `(ofLift F l).Ring ≃+* F.Ring`. -/
def ofLiftRingEquiv (F : SquareZeroExtension.{w} A C M) (l : Lift F B) :
    (ofLift F l).Ring ≃+* F.Ring :=
  RingEquiv.refl F.Ring

/-- `ofLiftRingEquiv F l` intertwines the projections onto `C`. -/
@[simp, grind =] theorem π_ofLiftRingEquiv (F : SquareZeroExtension.{w} A C M) (l : Lift F B)
    (x : (ofLift F l).Ring) : F.π (ofLiftRingEquiv F l x) = (ofLift F l).π x := (rfl)

/-- The inverse of `ofLiftRingEquiv F l` intertwines the projections onto `C`. -/
@[simp, grind =] theorem ofLift_π_symm (F : SquareZeroExtension.{w} A C M) (l : Lift F B)
    (x : F.Ring) : (ofLift F l).π ((ofLiftRingEquiv F l).symm x) = F.π x := (rfl)

/-- `ofLiftRingEquiv F l` intertwines the kernel inclusions `ι`. -/
@[simp, grind =] theorem ofLiftRingEquiv_ι (F : SquareZeroExtension.{w} A C M) (l : Lift F B)
    (m : M) : ofLiftRingEquiv F l ((ofLift F l).ι m) = F.ι m := (rfl)

/-- The inverse of `ofLiftRingEquiv F l` intertwines the kernel inclusions `ι`. -/
@[simp, grind =] theorem ofLiftRingEquiv_symm_ι (F : SquareZeroExtension.{w} A C M) (l : Lift F B)
    (m : M) : (ofLiftRingEquiv F l).symm (F.ι m) = (ofLift F l).ι m := (rfl)

/-- Under `ofLiftRingEquiv F l`, the `B`-algebra structure map of `ofLift F l` is `l`. -/
@[simp, grind =] theorem ofLiftRingEquiv_algebraMap (F : SquareZeroExtension.{w} A C M)
    (l : Lift F B) (b : B) :
    ofLiftRingEquiv F l (algebraMap B (ofLift F l).Ring b) = l.toAlgHom b := (rfl)

/-- Restricting `ofLift F l` back to `A` along a tower `A → B → C` recovers `F`. -/
def ofLiftRestrictScalarsHom [IsScalarTower A B C]
    (F : SquareZeroExtension.{w} A C M) (l : Lift F B) :
    restrictScalars A (ofLift F l) ⟶ F where
  toAlgHom := { toRingHom := RingHom.id F.Ring, commutes' a := l.toAlgHom.commutes a }
  π_toAlgHom _ := rfl
  toAlgHom_ι _ := rfl

/-- Pointwise action of `ofLiftRestrictScalarsHom F l` via the canonical ring equivalences. -/
@[simp, grind =] theorem toAlgHom_ofLiftRestrictScalarsHom_apply [IsScalarTower A B C]
    (F : SquareZeroExtension.{w} A C M) (l : Lift F B)
    (x : (restrictScalars A (ofLift F l)).Ring) :
    (ofLiftRestrictScalarsHom F l).toAlgHom x =
      ofLiftRingEquiv F l (restrictScalarsRingEquiv A (ofLift F l) x) := (rfl)

/-- Restricting `ofLift F l` back to `A` yields the same extension class as `F`. -/
@[simp, grind =] theorem extensionClass_restrictScalars_ofLift [IsScalarTower A B C]
    (F : SquareZeroExtension.{max v t} A C M) (l : Lift F B) :
    (restrictScalars A (ofLift F l)).extensionClass = F.extensionClass :=
  extensionClass_eq_extensionClass_iff.2 ⟨ofLiftRestrictScalarsHom F l⟩

end OfLift
end RestrictAndLift
end SquareZeroExtension

namespace Exal
open TauCeti.Exal SquareZeroExtension TauCeti.SquareZeroExtension

section RestrictScalars

variable {B : Type v'} {C : Type v} {M N : Type t} [CommRing B] [CommRing C] [Algebra B C]
  [AddCommGroup M] [Module C M]

/-- Base-ring restriction of extension classes `Exal B C M → Exal A C M` along `A → B → C`. -/
noncomputable def restrictScalars (A : Type u) [CommRing A] [Algebra A B] [Algebra A C]
    [IsScalarTower A B C] : Exal B C M → Exal A C M :=
  TauCeti.Exal.lift (fun E ↦ (SquareZeroExtension.restrictScalars A E).extensionClass)
    fun _ _ ⟨φ⟩ ↦ extensionClass_eq_extensionClass_iff.2 ⟨restrictScalarsMap A φ⟩

/-- Function-level formula for `PaperLib.Exal.restrictScalars A` on extension classes. -/
theorem restrictScalars_def (A : Type u) [CommRing A] [Algebra A B] [Algebra A C]
    [IsScalarTower A B C] :
    restrictScalars A ∘ (extensionClass : SquareZeroExtension.{max v t} B C M → Exal B C M) =
      fun E ↦ (SquareZeroExtension.restrictScalars A E).extensionClass :=
  funext fun E ↦ TauCeti.Exal.lift_extensionClass _ _ E

/-- `PaperLib.Exal.restrictScalars A` sends `E.extensionClass` to
`(SquareZeroExtension.restrictScalars A E).extensionClass`. -/
@[simp, grind =] theorem restrictScalars_extensionClass (A : Type u) [CommRing A] [Algebra A B]
    [Algebra A C] [IsScalarTower A B C] (E : SquareZeroExtension.{max v t} B C M) :
    restrictScalars A E.extensionClass = (SquareZeroExtension.restrictScalars A E).extensionClass :=
  TauCeti.Exal.lift_extensionClass _ _ E

/-- Restricting an extension class along the identity base change `B → B` is the identity. -/
@[simp, grind =] theorem restrictScalars_self (x : Exal B C M) : restrictScalars B x = x := by
  induction x using TauCeti.Exal.ind with | h E =>
  rw [restrictScalars_extensionClass, extensionClass_eq_extensionClass_iff]
  exact ⟨restrictScalarsSelfHom E⟩

/-- Base-ring restriction on `Exal` is functorial along a tower `A₀ → A → B → C`. -/
@[simp, grind =] theorem restrictScalars_restrictScalars (A₀ : Type*) (A : Type u)
    [CommRing A₀] [CommRing A] [Algebra A₀ A] [Algebra A₀ B] [Algebra A₀ C] [Algebra A B]
    [Algebra A C] [IsScalarTower A₀ A B] [IsScalarTower A₀ A C] [IsScalarTower A₀ B C]
    [IsScalarTower A B C] (x : Exal B C M) :
    restrictScalars A₀ (restrictScalars A x) = restrictScalars A₀ x := by
  induction x using TauCeti.Exal.ind with | h E =>
  simp only [restrictScalars_extensionClass, extensionClass_eq_extensionClass_iff]
  exact ⟨restrictScalarsCompHom A₀ A E⟩

variable (A : Type u) [CommRing A] [Algebra A B] [Algebra A C] [IsScalarTower A B C]

/-- `PaperLib.Exal.restrictScalars A` preserves Baer addition of extension classes. -/
@[simp, grind =] theorem restrictScalars_add (x y : Exal B C M) :
    restrictScalars A (x + y) = restrictScalars A x + restrictScalars A y := by
  induction x using TauCeti.Exal.ind with | h E₁ =>
  induction y using TauCeti.Exal.ind with | h E₂ =>
  simp only [← extensionClass_baerSum, restrictScalars_extensionClass,
    extensionClass_eq_extensionClass_iff]
  exact ⟨inv (baerSumRestrictScalarsHom A E₁ E₂)⟩

/-- `PaperLib.Exal.restrictScalars A` commutes with module pushout along any `C`-linear map `f`. -/
theorem restrictScalars_map [AddCommGroup N] [Module C N] (f : M →ₗ[C] N) (x : Exal B C M) :
    restrictScalars A (map f x) = map f (restrictScalars A x) := by
  induction x using TauCeti.Exal.ind with | h E =>
  simp only [map_extensionClass, restrictScalars_extensionClass,
    extensionClass_eq_extensionClass_iff]
  exact ⟨inv (pushoutRestrictScalarsHom A E f)⟩

/-- `PaperLib.Exal.restrictScalars A` commutes with `S`-scalar multiplication for any scalar type
`S` commuting with `C` on `M`. -/
@[simp, grind =] theorem restrictScalars_smul {S : Type*} [DistribSMul S M] [SMulCommClass S C M]
    (s : S) (x : Exal B C M) : restrictScalars A (s • x) = s • restrictScalars A x := by
  rw [smul_def', smul_def', restrictScalars_map]

variable [Module Cᵐᵒᵖ M] [IsCentralScalar C M] [Module B M] [IsScalarTower B C M]
  [IsScalarTower B Cᵐᵒᵖ M] [Module A M] [IsScalarTower A C M] [IsScalarTower A Cᵐᵒᵖ M]

/-- `PaperLib.Exal.restrictScalars A` sends the split class `0` to `0`. -/
@[simp, grind =] theorem restrictScalars_zero : restrictScalars A (0 : Exal B C M) = 0 := by
  rw [← extensionClass_squareZero B C M, restrictScalars_extensionClass,
    extensionClass_eq_zero_iff]
  exact ⟨Splitting.restrictScalars A (squareZeroSplitting B C M)⟩

/-- Base-ring restriction bundled as a `C`-linear map `Exal B C M →ₗ[C] Exal A C M`. -/
noncomputable def restrictScalarsLinearMap : Exal B C M →ₗ[C] Exal A C M where
  toFun := restrictScalars A
  map_add' := restrictScalars_add A
  map_smul' c x := restrictScalars_smul A c x

/-- Function-level formula for `PaperLib.Exal.restrictScalarsLinearMap A`. -/
theorem restrictScalarsLinearMap_def :
    ⇑(restrictScalarsLinearMap A : Exal B C M →ₗ[C] Exal A C M) = restrictScalars A := (rfl)

/-- Pointwise evaluation formula for `PaperLib.Exal.restrictScalarsLinearMap A`. -/
@[simp, grind =] theorem restrictScalarsLinearMap_apply (x : Exal B C M) :
    restrictScalarsLinearMap A x = restrictScalars A x := (rfl)

/-- `PaperLib.Exal.restrictScalars A` commutes with negation of extension classes. -/
@[simp, grind =] theorem restrictScalars_neg (x : Exal B C M) :
    restrictScalars A (-x) = -restrictScalars A x :=
  _root_.map_neg (restrictScalarsLinearMap A : Exal B C M →ₗ[C] Exal A C M) x

/-- `PaperLib.Exal.restrictScalars A` commutes with subtraction of extension classes. -/
@[simp, grind =] theorem restrictScalars_sub (x y : Exal B C M) :
    restrictScalars A (x - y) = restrictScalars A x - restrictScalars A y :=
  _root_.map_sub (restrictScalarsLinearMap A : Exal B C M →ₗ[C] Exal A C M) x y

end RestrictScalars

/-- For a tower `A → B → C` and a `C`-module `M`, the `C`-module action on `Exal A B M` extends its
canonical `B`-scalar action via `algebraMap B C`. -/
theorem algebraMap_smul_eq_smul {A : Type u} {B : Type v'} {C : Type v} {M : Type t}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
    [AddCommGroup M] [Module C M] [Module B M] [IsScalarTower B C M]
    (b : B) (x : Exal A B M) : algebraMap B C b • x = b • x := by
  rw [smul_def', smul_def']
  exact congrArg (map · x) (LinearMap.ext fun m ↦ algebraMap_smul C b m)

end Exal

/-! ### 3. Derivation-twisted extensions and the Jacobi–Zariski exact sequence -/

namespace SquareZeroExtension
open TauCeti.SquareZeroExtension
noncomputable section DerivationTwist

variable {A : Type u} {B : Type v'} {C : Type v} {M : Type t}
  [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [Algebra B C]
  [IsScalarTower A B C] [AddCommGroup M] [Module C M] [Module Cᵐᵒᵖ M] [IsCentralScalar C M]
  [Module B M] [IsScalarTower B C M] [Module A M] [IsScalarTower A C M] [IsScalarTower A Cᵐᵒᵖ M]

variable (C) in
/-- The `d`-twisted `A`-algebra map `B →ₐ[A] TrivSqZeroExt C M`,
`b ↦ inl (algebraMap B C b) + inr (d b)`, attached to `d : Derivation A B M`. -/
def derivationTwistAlgHom (d : _root_.Derivation A B M) : B →ₐ[A] TrivSqZeroExt C M where
  toFun b := inl (algebraMap B C b) + inr (d b)
  map_one' := by simp
  map_mul' b₁ b₂ := by ext <;> simp [op_smul_eq_smul, algebraMap_smul]
  map_zero' := by simp
  map_add' b₁ b₂ := by ext <;> simp
  commutes' a := by ext <;> simp [algebraMap_eq_inl', IsScalarTower.algebraMap_apply A B C]

/-- Pointwise evaluation formula for `derivationTwistAlgHom C d`. -/
@[simp, grind =] theorem derivationTwistAlgHom_apply (d : _root_.Derivation A B M) (b : B) :
    derivationTwistAlgHom C d b = inl (algebraMap B C b) + inr (d b) := (rfl)

variable (C) in
private def DerivationTwistRing (d : _root_.Derivation A B M) : Type (max v t) :=
  Function.const (_root_.Derivation A B M) (TrivSqZeroExt C M) d

private abbrev commRingDerivationTwist (d : _root_.Derivation A B M) :
    CommRing (DerivationTwistRing C d) := inferInstanceAs (CommRing (TrivSqZeroExt C M))
attribute [local instance] commRingDerivationTwist
private instance instAlgebraDerivationTwistRing (d : _root_.Derivation A B M) :
    Algebra B (DerivationTwistRing C d) :=
  (derivationTwistAlgHom C d).toRingHom.toAlgebra

variable (C) in
/-- The `d`-twisted square-zero `B`-extension `C ⊕_d M` of `C` by `M` attached to
`d : Derivation A B M` along `A → B → C`, with `B`-algebra map `b ↦ (algebraMap B C b, d b)`. -/
def ofDerivationTwist (d : _root_.Derivation A B M) : SquareZeroExtension.{max v t} B C M where
  Ring := DerivationTwistRing C d
  π :=
    { toRingHom := ((fstHom C C M).toRingHom : DerivationTwistRing C d →+* C)
      commutes' b := by change (inl (algebraMap B C b) + inr (d b)).fst = _; simp }
  π_surjective c := ⟨(inl c : TrivSqZeroExt C M), fst_inl M c⟩
  ι := ((inrHom C M).toAddMonoidHom : M →+ DerivationTwistRing C d)
  ι_injective := inr_injective
  exact z := ⟨fun hz ↦ by
      have hz' : (z : TrivSqZeroExt C M).fst = 0 := hz
      exact ⟨(z : TrivSqZeroExt C M).snd, TrivSqZeroExt.ext ((fst_inr C _).trans hz'.symm) rfl⟩,
    by rintro ⟨m, rfl⟩; exact fst_inr C m⟩
  mul_ι z m := (by intro z' m; ext <;> simp :
    ∀ (z' : TrivSqZeroExt C M) (m : M), z' * inr m = inr (z'.fst • m)) z m

variable (C) in
/-- Canonical ring isomorphism `(ofDerivationTwist C d).Ring ≃+* TrivSqZeroExt C M`. -/
def ofDerivationTwistRingEquiv (d : _root_.Derivation A B M) :
    (ofDerivationTwist C d).Ring ≃+* TrivSqZeroExt C M :=
  RingEquiv.refl (TrivSqZeroExt C M)

/-- The projection of `ofDerivationTwist C d` is the first coordinate in `TrivSqZeroExt C M`. -/
theorem ofDerivationTwist_π (d : _root_.Derivation A B M) (x : (ofDerivationTwist C d).Ring) :
    (ofDerivationTwist C d).π x = (ofDerivationTwistRingEquiv C d x).fst := (rfl)

/-- The first coordinate of `ofDerivationTwistRingEquiv C d x` is `(ofDerivationTwist C d).π x`. -/
@[simp, grind =] theorem fst_ofDerivationTwistRingEquiv (d : _root_.Derivation A B M)
    (x : (ofDerivationTwist C d).Ring) :
    (ofDerivationTwistRingEquiv C d x).fst = (ofDerivationTwist C d).π x := (rfl)

/-- Projection of `(ofDerivationTwistRingEquiv C d).symm z` equals `z.fst`. -/
@[simp, grind =] theorem ofDerivationTwist_π_symm (d : _root_.Derivation A B M)
    (z : TrivSqZeroExt C M) :
    (ofDerivationTwist C d).π ((ofDerivationTwistRingEquiv C d).symm z) = z.fst := (rfl)

/-- `ofDerivationTwistRingEquiv C d` sends the kernel inclusion `ι m` to `inr m`. -/
@[simp, grind =] theorem ofDerivationTwistRingEquiv_ι (d : _root_.Derivation A B M) (m : M) :
    ofDerivationTwistRingEquiv C d ((ofDerivationTwist C d).ι m) = inr m := (rfl)

/-- The inverse of `ofDerivationTwistRingEquiv C d` sends `inr m` to `ι m`. -/
@[simp, grind =] theorem ofDerivationTwistRingEquiv_symm_inr (d : _root_.Derivation A B M)
    (m : M) :
    (ofDerivationTwistRingEquiv C d).symm (inr m) = (ofDerivationTwist C d).ι m := (rfl)

/-- Under `ofDerivationTwistRingEquiv C d`, the `B`-algebra structure map sends `b` to
`inl (algebraMap B C b) + inr (d b)`. -/
@[simp, grind =] theorem ofDerivationTwistRingEquiv_algebraMap (d : _root_.Derivation A B M)
    (b : B) :
    ofDerivationTwistRingEquiv C d (algebraMap B (ofDerivationTwist C d).Ring b) =
      inl (algebraMap B C b) + inr (d b) := (rfl)

variable (C) in
private def ofDerivationTwistRestrictScalarsSplitting (d : _root_.Derivation A B M) :
    (restrictScalars A (ofDerivationTwist C d)).Splitting where
  toAlgHom :=
    { toRingHom := ((inlHom C M : C →+* TrivSqZeroExt C M) :
        C →+* (restrictScalars A (ofDerivationTwist C d)).Ring)
      commutes' a := by
        change (inl (algebraMap A C a) : TrivSqZeroExt C M) =
          inl (algebraMap B C (algebraMap A B a)) + inr (d (algebraMap A B a))
        rw [← IsScalarTower.algebraMap_apply A B C, d.map_algebraMap, inr_zero, add_zero] }
  π_toAlgHom c := fst_inl M c

private def ofDerivationTwistBaerSumHom (d₁ d₂ : _root_.Derivation A B M) :
    baerSum (ofDerivationTwist C d₁) (ofDerivationTwist C d₂) ⟶ ofDerivationTwist C (d₁ + d₂) :=
  baerSumLift
    { toFun q := (ofDerivationTwistRingEquiv C (d₁ + d₂)).symm
        (inl ((ofDerivationTwist C d₁).π q.val.1) +
          inr ((ofDerivationTwistRingEquiv C d₁ q.val.1).snd +
            (ofDerivationTwistRingEquiv C d₂ q.val.2).snd))
      map_one' := (ofDerivationTwistRingEquiv C (d₁ + d₂)).injective (by ext <;> simp [map_one])
      map_mul' q r := (ofDerivationTwistRingEquiv C (d₁ + d₂)).injective <|
        TrivSqZeroExt.ext (by simp [map_mul]) (by
          have hq := (AlgHom.mem_pullback_iff.1 q.property).symm
          have hr := (AlgHom.mem_pullback_iff.1 r.property).symm
          simp only [RingEquiv.apply_symm_apply, Subalgebra.coe_mul, Prod.fst_mul, Prod.snd_mul,
            map_mul, snd_add, snd_inl, snd_inr, zero_add, snd_mul, op_smul_eq_smul,
            fst_ofDerivationTwistRingEquiv, hq, hr, fst_add, fst_inl, fst_inr, add_zero, smul_add]
          abel)
      map_zero' := (ofDerivationTwistRingEquiv C (d₁ + d₂)).injective (by ext <;> simp [map_zero])
      map_add' q r := (ofDerivationTwistRingEquiv C (d₁ + d₂)).injective <|
        TrivSqZeroExt.ext (by simp [map_add]) (by
          simp only [RingEquiv.apply_symm_apply, Subalgebra.coe_add, Prod.fst_add, Prod.snd_add,
            map_add, snd_add, snd_inl, snd_inr, zero_add]; abel)
      commutes' b := (ofDerivationTwistRingEquiv C (d₁ + d₂)).injective <| by
        have hb : (algebraMap B
            (AlgHom.pullback (ofDerivationTwist C d₁).π (ofDerivationTwist C d₂).π) b).val =
          (algebraMap B _ b, algebraMap B _ b) := rfl
        rw [hb]; ext <;> simp }
    (fun q ↦ by simp)
    (fun m n ↦ (ofDerivationTwistRingEquiv C (d₁ + d₂)).injective (by ext <;> simp))

private def ofDerivationTwistPushoutSmulHom (c₀ : C) (d : _root_.Derivation A B M) :
    (ofDerivationTwist C d).pushout (LinearMap.lsmul C M c₀) ⟶ ofDerivationTwist C (c₀ • d) :=
  pushoutDesc (ofDerivationTwist C (c₀ • d))
    { toFun x := (ofDerivationTwistRingEquiv C (c₀ • d)).symm
        (inl ((ofDerivationTwist C d).π x) + inr (c₀ • (ofDerivationTwistRingEquiv C d x).snd))
      map_one' := (ofDerivationTwistRingEquiv C (c₀ • d)).injective (by ext <;> simp [map_one])
      map_mul' x y := (ofDerivationTwistRingEquiv C (c₀ • d)).injective <|
        TrivSqZeroExt.ext (by simp [map_mul]) (by
          simp only [RingEquiv.apply_symm_apply, map_mul, snd_add, snd_inl, snd_inr, zero_add,
            snd_mul, op_smul_eq_smul, fst_ofDerivationTwistRingEquiv, fst_add, fst_inl, fst_inr,
            add_zero, smul_add]
          rw [smul_comm c₀ ((ofDerivationTwist C d).π x),
            smul_comm c₀ ((ofDerivationTwist C d).π y)])
      map_zero' := (ofDerivationTwistRingEquiv C (c₀ • d)).injective (by ext <;> simp [map_zero])
      map_add' x y := (ofDerivationTwistRingEquiv C (c₀ • d)).injective <|
        TrivSqZeroExt.ext (by simp [map_add]) (by
          simp only [RingEquiv.apply_symm_apply, map_add, snd_add, snd_inl, snd_inr, zero_add,
            smul_add])
      commutes' b := (ofDerivationTwistRingEquiv C (c₀ • d)).injective (by ext <;> simp) }
    (fun x ↦ by simp)
    (fun m ↦ (ofDerivationTwistRingEquiv C (c₀ • d)).injective (by ext <;> simp))

end DerivationTwist
end SquareZeroExtension

namespace Exal
open TauCeti.Exal SquareZeroExtension TauCeti.SquareZeroExtension

section JacobiZariski

variable {A : Type u} {B : Type v'} {C : Type v} {M : Type t}
  [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [Algebra B C]
  [IsScalarTower A B C] [AddCommGroup M] [Module C M] [Module Cᵐᵒᵖ M] [IsCentralScalar C M]
  [Module B M] [IsScalarTower B C M] [Module A M] [IsScalarTower A C M] [IsScalarTower A Cᵐᵒᵖ M]

/-- The `C`-linear Jacobi–Zariski connecting homomorphism
`Derivation A B M →ₗ[C] Exal B C M`, sending `d` to the class of `ofDerivationTwist C d`. -/
noncomputable def jacobiZariskiConnectingHom : _root_.Derivation A B M →ₗ[C] Exal B C M where
  toFun d := (ofDerivationTwist C d).extensionClass
  map_add' d₁ d₂ := by
    rw [← extensionClass_baerSum, extensionClass_eq_extensionClass_iff]
    exact ⟨inv (ofDerivationTwistBaerSumHom d₁ d₂)⟩
  map_smul' c₀ d := by
    dsimp only [RingHom.id_apply]
    rw [smul_extensionClass, extensionClass_eq_extensionClass_iff]
    exact ⟨inv (ofDerivationTwistPushoutSmulHom c₀ d)⟩

/-- Function-level formula for `PaperLib.Exal.jacobiZariskiConnectingHom`. -/
theorem jacobiZariskiConnectingHom_def :
    ⇑(jacobiZariskiConnectingHom (A := A) (B := B) (C := C) (M := M)) =
      fun d ↦ (ofDerivationTwist C d).extensionClass := (rfl)

/-- Pointwise evaluation formula for `PaperLib.Exal.jacobiZariskiConnectingHom`. -/
@[simp, grind =] theorem jacobiZariskiConnectingHom_apply (d : _root_.Derivation A B M) :
    jacobiZariskiConnectingHom (C := C) d = (ofDerivationTwist C d).extensionClass := (rfl)

/-- Exactness of `Der_A(C, M) → Der_A(B, M) → Exal_B(C, M)` at `Der_A(B, M)` for a tower
`A → B → C`: `jacobiZariskiConnectingHom d = 0` if and only if `d` extends along `algebraMap B C`
to an `A`-derivation `C → M`. -/
theorem exact_compAlgebraMap_jacobiZariskiConnectingHom :
    Function.Exact (_root_.Derivation.compAlgebraMapL A B C M)
      (jacobiZariskiConnectingHom (A := A) (B := B) (C := C) (M := M)) := by
  intro d; rw [jacobiZariskiConnectingHom_apply, extensionClass_eq_zero_iff]; constructor
  · rintro ⟨s⟩
    let φ : C →ₐ[A] TrivSqZeroExt C M :=
      { toRingHom := (ofDerivationTwistRingEquiv C d : _ →+* TrivSqZeroExt C M).comp
          s.toAlgHom.toRingHom
        commutes' a := by
          change ofDerivationTwistRingEquiv C d (s.toAlgHom (algebraMap A C a)) =
            algebraMap A (TrivSqZeroExt C M) a
          rw [IsScalarTower.algebraMap_apply A B C, s.toAlgHom.commutes,
            ofDerivationTwistRingEquiv_algebraMap, d.map_algebraMap, inr_zero, add_zero,
            ← IsScalarTower.algebraMap_apply A B C, algebraMap_eq_inl'] }
    have hφ_fst : ∀ c : C, (φ c).fst = c := fun c ↦
      (fst_ofDerivationTwistRingEquiv d (s.toAlgHom c)).trans (s.π_toAlgHom c)
    let D : _root_.Derivation A C M :=
      _root_.Derivation.mk' (((sndHom C M).restrictScalars A).comp φ.toLinearMap) fun c₁ c₂ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, sndHom_apply,
          AlgHom.toLinearMap_apply, _root_.map_mul, snd_mul, op_smul_eq_smul, hφ_fst]
    refine ⟨D, ?_⟩; ext b
    have hb : φ (algebraMap B C b) = inl (algebraMap B C b) + inr (d b) := by
      change ofDerivationTwistRingEquiv C d (s.toAlgHom (algebraMap B C b)) = _
      rw [s.toAlgHom.commutes, ofDerivationTwistRingEquiv_algebraMap]
    simpa [D] using congrArg snd hb
  · rintro ⟨D, rfl⟩
    let d' : _root_.Derivation A B M := _root_.Derivation.compAlgebraMapL A B C M D
    let ψ : C →+* TrivSqZeroExt C M :=
      { toFun c := inl c + inr (D c)
        map_one' := by simp
        map_mul' c₁ c₂ := by ext <;> simp [op_smul_eq_smul]
        map_zero' := by simp
        map_add' c₁ c₂ := by ext <;> simp }
    exact ⟨{
      toAlgHom :=
        { toRingHom := ((ofDerivationTwistRingEquiv C d').symm : TrivSqZeroExt C M →+* _).comp ψ
          commutes' b := (ofDerivationTwistRingEquiv C d').injective <| by simp [ψ, d'] }
      π_toAlgHom c := by simp [ψ, d'] }⟩

/-- Exactness of `Der_A(B, M) → Exal_B(C, M) → Exal_A(C, M)` at `Exal_B(C, M)`: a `B`-extension
class of `C` by `M` splits over `A` if and only if it lies in the image of
`jacobiZariskiConnectingHom`. -/
theorem exact_jacobiZariskiConnectingHom_restrictScalars
    [IsScalarTower B Cᵐᵒᵖ M] [IsScalarTower A B M] :
    Function.Exact (jacobiZariskiConnectingHom (A := A) (B := B) (C := C) (M := M))
      (restrictScalarsLinearMap A) := by
  intro x; induction x using TauCeti.Exal.ind with | h E =>
  rw [restrictScalarsLinearMap_apply, restrictScalars_extensionClass, extensionClass_eq_zero_iff]
  constructor
  · rintro ⟨s⟩
    let lE : Lift (SquareZeroExtension.restrictScalars A E) B := structureMapLift A E
    let ls : Lift (SquareZeroExtension.restrictScalars A E) B :=
      ⟨s.toAlgHom.comp (IsScalarTower.toAlgHom A B C), fun b ↦ by simp⟩
    let d : _root_.Derivation A B M := lE -ᵥ ls
    let θ : TrivSqZeroExt C M →ₐ[A] (SquareZeroExtension.restrictScalars A E).Ring :=
      TrivSqZeroExt.lift s.toAlgHom
        { toFun := (SquareZeroExtension.restrictScalars A E).ι, map_add' := _root_.map_add _
          map_smul' a m := by
            rw [RingHom.id_apply, ← algebraMap_smul C a m,
              (SquareZeroExtension.restrictScalars A E).ι_algebraMap_smul] }
        (fun m n ↦ (SquareZeroExtension.restrictScalars A E).ι_mul_ι m n) (fun _ _ ↦ by simp)
        (fun _ _ ↦ by simp [mul_comm])
    refine ⟨d, ?_⟩
    rw [jacobiZariskiConnectingHom_apply, extensionClass_eq_extensionClass_iff]
    refine ⟨{
      toAlgHom :=
        { toRingHom := (restrictScalarsRingEquiv A E : _ →+* E.Ring).comp
            (θ.toRingHom.comp (ofDerivationTwistRingEquiv C d : _ →+* TrivSqZeroExt C M))
          commutes' b := by
            change restrictScalarsRingEquiv A E
                (θ (ofDerivationTwistRingEquiv C d (algebraMap B _ b))) = algebraMap B E.Ring b
            rw [ofDerivationTwistRingEquiv_algebraMap, show θ _ = _ from
              TrivSqZeroExt.lift_def _ _ _ _ _ _]
            simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add,
              LinearMap.coe_mk, AddHom.coe_mk]
            rw [Lift.ι_vsub_apply lE ls b,
              show s.toAlgHom (algebraMap B C b) = ls.toAlgHom b from rfl,
              add_sub_cancel, restrictScalarsRingEquiv_structureMapLift_apply] }
      π_toAlgHom z := by
        change E.π (restrictScalarsRingEquiv A E (θ (ofDerivationTwistRingEquiv C d z))) =
          (ofDerivationTwist C d).π z
        rw [π_restrictScalarsRingEquiv, show θ _ = _ from TrivSqZeroExt.lift_def _ _ _ _ _ _]; simp
      toAlgHom_ι m := by
        change restrictScalarsRingEquiv A E
          (θ (ofDerivationTwistRingEquiv C d ((ofDerivationTwist C d).ι m))) = E.ι m
        rw [ofDerivationTwistRingEquiv_ι, show θ _ = _ from TrivSqZeroExt.lift_def _ _ _ _ _ _]
        simp }⟩
  · rintro ⟨d, hd⟩
    rw [← extensionClass_eq_zero_iff, ← restrictScalars_extensionClass, ← hd,
      jacobiZariskiConnectingHom_apply, restrictScalars_extensionClass,
      extensionClass_eq_zero_iff]
    exact ⟨ofDerivationTwistRestrictScalarsSplitting C d⟩

end JacobiZariski

section JacobiZariskiPullback
variable {A : Type u} {B C : Type v} {M : Type t}
  [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [Algebra B C]
  [IsScalarTower A B C] [AddCommGroup M] [Module C M] [Module Cᵐᵒᵖ M] [IsCentralScalar C M]
  [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M]
  [IsScalarTower B C M] [IsScalarTower B Cᵐᵒᵖ M]
  [Module A M] [IsScalarTower A C M] [IsScalarTower A Cᵐᵒᵖ M]
  [IsScalarTower A B M] [IsScalarTower A Bᵐᵒᵖ M]

/-- Exactness of `Exal_B(C, M) → Exal_A(C, M) → Exal_A(B, M)` at `Exal_A(C, M)`: an `A`-extension
class of `C` by `M` pulls back to `0` over `B` if and only if it is the `A`-restriction of a
`B`-extension class of `C` by `M`. -/
theorem exact_restrictScalars_pullback :
    Function.Exact (restrictScalarsLinearMap A : Exal B C M →ₗ[C] Exal A C M)
      (pullbackLinearMap B C) := by
  intro y; induction y using TauCeti.Exal.ind with | h F =>
  rw [pullbackLinearMap_apply, pullback_extensionClass,
    ← nonempty_lift_iff_morphismObstruction_eq_zero F B]
  constructor
  · rintro ⟨l⟩
    exact ⟨(ofLift F l).extensionClass, by simp⟩
  · rintro ⟨x, hx⟩
    induction x using TauCeti.Exal.ind with | h E =>
    rw [restrictScalarsLinearMap_apply, restrictScalars_extensionClass,
      extensionClass_eq_extensionClass_iff] at hx
    obtain ⟨φ⟩ := hx
    exact ⟨(structureMapLift A E).map φ⟩

end JacobiZariskiPullback
end Exal

/-! ### 4. Étale base-change invariance and smooth top-algebra consequences -/

section EtaleAndSmooth

namespace Derivation
section Etale
variable (A : Type u) {B : Type v'} {C : Type v} {M : Type t}
  [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [Algebra B C]
  [IsScalarTower A B C] [AddCommGroup M] [Module A M] [Module B M] [Module C M]
  [IsScalarTower A B M] [IsScalarTower A C M] [IsScalarTower B C M]
  [_root_.Algebra.FormallyEtale A B]

/-- When `B` is formally étale over `A` in a tower `A → B → C`, base-ring restriction induces a
canonical `C`-linear isomorphism `Derivation B C M ≃ₗ[C] Derivation A C M`. -/
def restrictScalarsLinearEquivOfFormallyEtale :
    _root_.Derivation B C M ≃ₗ[C] _root_.Derivation A C M where
  toLinearMap := restrictScalarsLinearMap A
  invFun D :=
    { toLinearMap :=
        { toFun := D, map_add' := D.map_add
          map_smul' b c := by
            have : Subsingleton (_root_.Derivation A B M) := inferInstance
            have hb : D (algebraMap B C b) = 0 :=
              _root_.Derivation.congr_fun (Subsingleton.elim (D.compAlgebraMap B) 0) b
            rw [RingHom.id_apply, _root_.Algebra.smul_def, D.leibniz, hb, smul_zero, add_zero,
              algebraMap_smul] }
      map_one_eq_zero' := D.map_one_eq_zero, leibniz' := D.leibniz }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- The underlying linear map of `PaperLib.Derivation.restrictScalarsLinearEquivOfFormallyEtale A`
is `PaperLib.Derivation.restrictScalarsLinearMap A`. -/
theorem restrictScalarsLinearEquivOfFormallyEtale_def :
    (restrictScalarsLinearEquivOfFormallyEtale A :
      _root_.Derivation B C M ≃ₗ[C] _root_.Derivation A C M).toLinearMap =
      restrictScalarsLinearMap A := (rfl)

/-- Pointwise evaluation of `PaperLib.Derivation.restrictScalarsLinearEquivOfFormallyEtale A`. -/
@[simp, grind =] theorem restrictScalarsLinearEquivOfFormallyEtale_apply
    (D : _root_.Derivation B C M) :
    restrictScalarsLinearEquivOfFormallyEtale A D = D.restrictScalars A := (rfl)

/-- Pointwise evaluation of the inverse of
`PaperLib.Derivation.restrictScalarsLinearEquivOfFormallyEtale A`. -/
@[simp, grind =] theorem restrictScalarsLinearEquivOfFormallyEtale_symm_apply
    (D : _root_.Derivation A C M) (c : C) :
    (restrictScalarsLinearEquivOfFormallyEtale A (B := B)).symm D c = D c := (rfl)
end Etale

/-- When `C` is formally smooth over `B` in a tower `A → B → C`, every `A`-derivation `B → M`
extends along `algebraMap B C` to an `A`-derivation `C → M`. -/
theorem surjective_compAlgebraMap_of_formallySmooth
    {A : Type u} {B : Type v'} {C : Type v} {M : Type t}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [Algebra B C]
    [IsScalarTower A B C] [AddCommGroup M] [Module C M] [Module B M] [IsScalarTower B C M]
    [Module A M] [IsScalarTower A C M] [_root_.Algebra.FormallySmooth B C] :
    Function.Surjective
      (_root_.Derivation.compAlgebraMap B :
        _root_.Derivation A C M → _root_.Derivation A B M) := by
  let _ : Module Cᵐᵒᵖ M := SquareZeroExtension.symmModuleOp C M
  have _ : IsCentralScalar C M := SquareZeroExtension.isCentralScalar_symmModuleOp C M
  have _ : IsScalarTower A Cᵐᵒᵖ M := SquareZeroExtension.isScalarTower_symmModuleOp A C M
  have _ : IsScalarTower B Cᵐᵒᵖ M := SquareZeroExtension.isScalarTower_symmModuleOp B C M
  have : Subsingleton (Exal B C M) := inferInstance
  exact fun d ↦ (Exal.exact_compAlgebraMap_jacobiZariskiConnectingHom
    (A := A) (B := B) (C := C) (M := M) d).1 (Subsingleton.elim _ 0)

end Derivation

namespace Exal
open TauCeti.Exal SquareZeroExtension TauCeti.SquareZeroExtension

section Etale
variable (A : Type u) {B : Type v'} {C : Type v} {M : Type t}
  [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [Algebra B C]
  [IsScalarTower A B C] [AddCommGroup M] [Module C M] [Module Cᵐᵒᵖ M] [IsCentralScalar C M]
  [Module B M] [IsScalarTower B C M] [IsScalarTower B Cᵐᵒᵖ M]
  [Module A M] [IsScalarTower A C M] [IsScalarTower A Cᵐᵒᵖ M] [IsScalarTower A B M]
  [_root_.Algebra.FormallyEtale A B]

/-- When `B` is formally étale over `A` in a tower `A → B → C`, base-ring restriction induces a
canonical `C`-linear isomorphism `Exal B C M ≃ₗ[C] Exal A C M`. -/
noncomputable def restrictScalarsLinearEquivOfFormallyEtale : Exal B C M ≃ₗ[C] Exal A C M :=
  LinearEquiv.ofBijective (restrictScalarsLinearMap A)
    ⟨by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
      obtain ⟨d, rfl⟩ := (exact_jacobiZariskiConnectingHom_restrictScalars
        (A := A) (B := B) (C := C) (M := M) x).1 hx
      have : Subsingleton (_root_.Derivation A B M) := inferInstance
      rw [Subsingleton.elim d 0, _root_.map_zero]; rfl,
     TauCeti.Exal.ind fun F ↦ by
      have hnil : IsNilpotent (RingHom.ker (F.π : F.Ring →+* C)) := ⟨2, F.sq_ker_π⟩
      let l : Lift F B :=
        ⟨_root_.Algebra.FormallySmooth.liftOfSurjective (IsScalarTower.toAlgHom A B C) F.π
            F.π_surjective hnil,
          fun b ↦ AlgHom.congr_fun
            (_root_.Algebra.FormallySmooth.comp_liftOfSurjective _ F.π F.π_surjective hnil) b⟩
      exact ⟨(ofLift F l).extensionClass, by simp⟩⟩

/-- The underlying linear map of `PaperLib.Exal.restrictScalarsLinearEquivOfFormallyEtale A` is
`PaperLib.Exal.restrictScalarsLinearMap A`. -/
theorem restrictScalarsLinearEquivOfFormallyEtale_def :
    (restrictScalarsLinearEquivOfFormallyEtale A : Exal B C M ≃ₗ[C] Exal A C M).toLinearMap =
      restrictScalarsLinearMap A := (rfl)

/-- Pointwise evaluation of `PaperLib.Exal.restrictScalarsLinearEquivOfFormallyEtale A`. -/
@[simp, grind =] theorem restrictScalarsLinearEquivOfFormallyEtale_apply (x : Exal B C M) :
    restrictScalarsLinearEquivOfFormallyEtale A x = restrictScalars A x := (rfl)

/-- Right-inverse identity for `PaperLib.Exal.restrictScalarsLinearEquivOfFormallyEtale A`. -/
@[simp, grind =] theorem restrictScalars_restrictScalarsLinearEquivOfFormallyEtale_symm
    (y : Exal A C M) :
    restrictScalars A ((restrictScalarsLinearEquivOfFormallyEtale A (B := B)).symm y) = y :=
  (restrictScalarsLinearEquivOfFormallyEtale A).apply_symm_apply y
end Etale

/-- When `C` is formally smooth over `B` in a tower `A → B → C`, algebra pullback
`Exal.pullback B : Exal A C M → Exal A B M` is injective. -/
theorem injective_pullback_of_formallySmooth
    {A : Type u} {B C : Type v} {M : Type t}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [Algebra B C]
    [IsScalarTower A B C] [AddCommGroup M] [Module C M] [Module B M] [IsScalarTower B C M]
    [_root_.Algebra.FormallySmooth B C] :
    Function.Injective (pullback B : Exal A C M → Exal A B M) := by
  let _ : Module A M := Module.compHom M (algebraMap A C)
  have _ : IsScalarTower A C M := ⟨fun a c m ↦ by
    change (a • c) • m = algebraMap A C a • (c • m); rw [_root_.Algebra.smul_def, mul_smul]⟩
  have _ : IsScalarTower A B M := ⟨fun a b m ↦ by
    change (a • b) • m = algebraMap A C a • (b • m)
    rw [_root_.Algebra.smul_def, ← algebraMap_smul C, ← algebraMap_smul C b, map_mul,
      IsScalarTower.algebraMap_apply A B C, mul_smul]⟩
  let _ : Module Cᵐᵒᵖ M := SquareZeroExtension.symmModuleOp C M
  have _ : IsCentralScalar C M := SquareZeroExtension.isCentralScalar_symmModuleOp C M
  have _ : IsScalarTower B Cᵐᵒᵖ M := SquareZeroExtension.isScalarTower_symmModuleOp B C M
  have _ : IsScalarTower A Cᵐᵒᵖ M := SquareZeroExtension.isScalarTower_symmModuleOp A C M
  let _ : Module Bᵐᵒᵖ M := SquareZeroExtension.symmModuleOp B M
  have _ : IsCentralScalar B M := SquareZeroExtension.isCentralScalar_symmModuleOp B M
  have _ : IsScalarTower A Bᵐᵒᵖ M := SquareZeroExtension.isScalarTower_symmModuleOp A B M
  rw [← pullbackLinearMap_def B C, ← LinearMap.ker_eq_bot, eq_bot_iff]; intro y hy
  obtain ⟨x, rfl⟩ := (exact_restrictScalars_pullback (A := A) (B := B) (C := C) (M := M) y).1 hy
  have : Subsingleton (Exal B C M) := inferInstance
  rw [Subsingleton.elim x 0, _root_.map_zero]; rfl

end Exal
end EtaleAndSmooth

/-! ### 5. Augmentation-tower witness `ℤ → Polynomial ℤ → ℤ` -/

namespace Exal
section AugmentationWitness

/-- Evaluation-at-zero `Polynomial ℤ`-algebra structure on `ℤ` (`f ↦ f.eval 0`). -/
@[instance_reducible] noncomputable def intEvalZeroAlgebra : Algebra (Polynomial ℤ) ℤ :=
  (Polynomial.evalRingHom (0 : ℤ)).toAlgebra

attribute [local instance] intEvalZeroAlgebra
private theorem intEvalZero_smul (f : Polynomial ℤ) (n : ℤ) : f • n = f.eval 0 * n :=
  _root_.Algebra.smul_def f n

/-- Scalar tower `ℤ → Polynomial ℤ → ℤ` for evaluation at zero. -/
theorem intEvalZeroScalarTowerLeft : IsScalarTower ℤ (Polynomial ℤ) ℤ :=
  ⟨fun a f n ↦ by
    rw [intEvalZero_smul, Polynomial.eval_smul, smul_eq_mul, mul_assoc,
      ← intEvalZero_smul, smul_eq_mul]⟩

/-- Scalar tower `Polynomial ℤ → ℤ → ℤ` for evaluation at zero. -/
theorem intEvalZeroScalarTowerRight : IsScalarTower (Polynomial ℤ) ℤ ℤ :=
  ⟨fun f c m ↦ by rw [intEvalZero_smul, intEvalZero_smul, smul_eq_mul, smul_eq_mul, mul_assoc]⟩

/-- Opposite scalar tower `Polynomial ℤ → ℤᵐᵒᵖ → ℤ` for evaluation at zero. -/
theorem intEvalZeroScalarTowerRightOp : IsScalarTower (Polynomial ℤ) ℤᵐᵒᵖ ℤ :=
  ⟨fun f c m ↦ by
    rw [← MulOpposite.op_unop c, op_smul_eq_smul, ← MulOpposite.op_smul, op_smul_eq_smul,
      intEvalZero_smul, intEvalZero_smul, smul_eq_mul, smul_eq_mul, mul_assoc]⟩

attribute [local instance] intEvalZeroScalarTowerLeft intEvalZeroScalarTowerRight
  intEvalZeroScalarTowerRightOp

/-- Along the augmentation tower `ℤ → Polynomial ℤ → ℤ` (`f ↦ f.eval 0`) with `M = ℤ`, the
Jacobi–Zariski connecting map induces a `ℤ`-linear isomorphism
`Derivation ℤ (Polynomial ℤ) ℤ ≃ₗ[ℤ] Exal (Polynomial ℤ) ℤ ℤ`. -/
noncomputable def jacobiZariskiAugmentationEquiv :
    _root_.Derivation ℤ (Polynomial ℤ) ℤ ≃ₗ[ℤ] Exal (Polynomial ℤ) ℤ ℤ :=
  LinearEquiv.ofBijective
    (AddMonoidHom.toIntLinearMap
      (jacobiZariskiConnectingHom (A := ℤ) (B := Polynomial ℤ) (C := ℤ) (M := ℤ)).toAddMonoidHom)
    ⟨by
      intro d₁ d₂ h
      have h0 : jacobiZariskiConnectingHom (C := ℤ) (d₁ - d₂) = 0 := by
        rw [_root_.map_sub, sub_eq_zero]; exact h
      obtain ⟨D, hD⟩ := (exact_compAlgebraMap_jacobiZariskiConnectingHom
        (A := ℤ) (B := Polynomial ℤ) (C := ℤ) (M := ℤ) (d₁ - d₂)).1 h0
      have hD0 : D = 0 := by
        have : Subsingleton (_root_.Derivation ℤ ℤ ℤ) :=
          SquareZeroExtension.subsingleton_derivation_of_surjective Function.surjective_id
        exact Subsingleton.elim D 0
      rw [hD0, _root_.map_zero] at hD
      exact sub_eq_zero.1 hD.symm,
     fun x ↦
      (exact_jacobiZariskiConnectingHom_restrictScalars
        (A := ℤ) (B := Polynomial ℤ) (C := ℤ) (M := ℤ) x).1 (Subsingleton.elim _ 0)⟩

/-- Function-level formula for `jacobiZariskiAugmentationEquiv`. -/
theorem jacobiZariskiAugmentationEquiv_def :
    ⇑jacobiZariskiAugmentationEquiv =
      ⇑(jacobiZariskiConnectingHom (A := ℤ) (B := Polynomial ℤ) (C := ℤ) (M := ℤ)) := (rfl)

/-- Pointwise evaluation formula for `jacobiZariskiAugmentationEquiv`. -/
@[simp, grind =] theorem jacobiZariskiAugmentationEquiv_apply
    (d : _root_.Derivation ℤ (Polynomial ℤ) ℤ) :
    jacobiZariskiAugmentationEquiv d = jacobiZariskiConnectingHom (C := ℤ) d := (rfl)

/-- Right-inverse identity for `jacobiZariskiAugmentationEquiv` via `ofDerivationTwist`. -/
@[simp, grind =] theorem extensionClass_ofDerivationTwist_augmentationEquiv_symm
    (x : Exal (Polynomial ℤ) ℤ ℤ) :
    (SquareZeroExtension.ofDerivationTwist ℤ
      (jacobiZariskiAugmentationEquiv.symm x)).extensionClass = x :=
  jacobiZariskiAugmentationEquiv.apply_symm_apply x

/-- Evaluation of the formal derivative at `0`, `f ↦ (Polynomial.derivative f).eval 0`, as a
`ℤ`-derivation `Polynomial ℤ → ℤ` for the augmentation module action. -/
noncomputable def evalZeroDerivIntPolynomial : _root_.Derivation ℤ (Polynomial ℤ) ℤ :=
  (_root_.Algebra.linearMap (Polynomial ℤ) ℤ).compDer (Polynomial.derivative' (R := ℤ))

/-- Definitional formula for `evalZeroDerivIntPolynomial`. -/
theorem evalZeroDerivIntPolynomial_def :
    evalZeroDerivIntPolynomial =
      (_root_.Algebra.linearMap (Polynomial ℤ) ℤ).compDer
        (Polynomial.derivative' (R := ℤ)) := (rfl)

/-- Pointwise evaluation formula for `evalZeroDerivIntPolynomial`. -/
@[simp, grind =] theorem evalZeroDerivIntPolynomial_apply (f : Polynomial ℤ) :
    evalZeroDerivIntPolynomial f = (Polynomial.derivative f).eval 0 := (rfl)

/-- Concrete non-vacuity witness along `ℤ → Polynomial ℤ → ℤ`: `evalZeroDerivIntPolynomial ≠ 0`,
its Jacobi–Zariski image in `Exal (Polynomial ℤ) ℤ ℤ` is nonzero, and its base-ring restriction to
`Exal ℤ ℤ ℤ` vanishes. -/
theorem jacobiZariskiConnectingHom_evalZeroDeriv_ne_zero :
    Nontrivial (Polynomial ℤ) ∧ Nontrivial ℤ ∧
      evalZeroDerivIntPolynomial ≠ 0 ∧
      jacobiZariskiConnectingHom (C := ℤ) evalZeroDerivIntPolynomial ≠ 0 ∧
      restrictScalars ℤ (jacobiZariskiConnectingHom (C := ℤ) evalZeroDerivIntPolynomial) = 0 := by
  have hd : evalZeroDerivIntPolynomial ≠ 0 := by
    intro h; have hX := _root_.Derivation.congr_fun h Polynomial.X; simp at hX
  refine ⟨inferInstance, inferInstance, hd, ?_,
    (exact_jacobiZariskiConnectingHom_restrictScalars
      (A := ℤ) (B := Polynomial ℤ) (C := ℤ) (M := ℤ)).apply_apply_eq_zero _⟩
  rw [← jacobiZariskiAugmentationEquiv_apply]
  exact jacobiZariskiAugmentationEquiv.map_ne_zero_iff.2 hd

end AugmentationWitness
end Exal
end PaperLib
