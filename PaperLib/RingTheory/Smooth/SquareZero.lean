module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.Extension.SquareZero.Pullback

import TauCeti.Examples.RingTheory.Extension.SquareZero

/-!
# Square-Zero Extensions, Exal Vanishing, and Infinitesimal Lift Torsors

Let `R` be a commutative ring and `A` be a commutative `R`-algebra. This module connects
`Algebra.FormallySmooth R A`, `TauCeti.SquareZeroExtension`, `TauCeti.Exal`, and derivations into
square-zero ideals:

1. **Square-Zero Ideals and Infinitesimal Lift Fibers**:
   For an ideal `I ≤ B` with `I ^ 2 = ⊥`, `Ideal.cotangentEquivOfSqZero` gives
   `I ≃ₗ[B] I.Cotangent`, `Ideal.moduleQuotientOfSqZero` equips `I` with its `(B ⧸ I)`-module
   structure, and `TauCeti.SquareZeroExtension.ofSqZeroIdeal` builds `0 → I / I² → B → B / I → 0`.
   For `f : A →ₐ[R] B ⧸ I`, `AlgHom.liftSet` and `AlgHom.InfinitesimalLift` model the lift fiber.
2. **Exal Characterization of Formal Smoothness and Derivation Torsor**:
   When `Algebra.FormallySmooth R A` holds, every square-zero extension of `A` over `R` splits
   (`TauCeti.SquareZeroExtension.splittingOfFormallySmooth`), `TauCeti.Exal R A M` is a
   subsingleton (`TauCeti.Exal.subsingleton_of_formallySmooth`), and morphism obstructions vanish.
   Conversely, `Algebra.FormallySmooth.iff_forall_subsingleton_exal` and
   `Algebra.FormallySmooth.iff_forall_nonempty_splitting` characterize formal smoothness via
   `TauCeti.Exal R A M` and extension splittings. For `I ^ 2 = ⊥`, `Derivation R A I` acts freely
   and transitively on `f.InfinitesimalLift I` (`AlgHom.InfinitesimalLift.vadd`,
   `AlgHom.InfinitesimalLift.vsub`, `AlgHom.InfinitesimalLift.existsUnique_vadd_eq`), forming an
   `AddTorsor` whenever nonempty (`AlgHom.InfinitesimalLift.addTorsorOfFormallySmooth`).
3. **Non-Degenerate Witnesses**:
   The canonical non-split extension `TauCeti.SquareZeroExtension.zmodFour`
   (`0 → ZMod 2 → ZMod 4 → ZMod 2 → 0`, via
   `TauCeti.SquareZeroExtension.zmodFour_extensionClass_ne_zero`) witnesses
   `Nontrivial (TauCeti.Exal ℤ (ZMod 2) (ZMod 2))` and `¬ Algebra.FormallySmooth ℤ (ZMod 2)`, while
   `ℤ[X]` over `ℤ` has trivial `Exal` and an infinite (`Nontrivial`) lift fiber into
   `TrivSqZeroExt ℤ[X] ℤ[X]`.

## Main declarations

- `Ideal.cotangentEquivOfSqZero`, `Ideal.moduleQuotientOfSqZero`,
  `Ideal.isScalarTower_quotient_of_sqZero`, `Ideal.cotangentLinearEquivOfSqZero`: canonical
  `B`-linear and `(B ⧸ I)`-linear identifications `I ≃ I.Cotangent` when `I ^ 2 = ⊥`.
- `TauCeti.SquareZeroExtension.ofSqZeroIdeal`: canonical square-zero extension
  `0 → I.Cotangent → B → B ⧸ I → 0` associated to `I ≤ B` with `I ^ 2 = ⊥`.
- `AlgHom.liftSet`, `AlgHom.InfinitesimalLift`, `AlgHom.InfinitesimalLift.equivLiftSet`: set and
  bundled type of `R`-algebra lifts `g : A →ₐ[R] B` of `f : A →ₐ[R] B ⧸ I`.
- `TauCeti.SquareZeroExtension.splittingOfFormallySmooth`,
  `TauCeti.SquareZeroExtension.nonempty_splitting_of_formallySmooth`,
  `TauCeti.Exal.subsingleton_of_formallySmooth`, `TauCeti.Exal.eq_zero_of_formallySmooth`,
  `TauCeti.SquareZeroExtension.morphismObstruction_eq_zero_of_formallySmooth`,
  `TauCeti.SquareZeroExtension.exists_lift_of_formallySmooth`: splittings, `Exal` vanishing, and
  obstruction vanishing for formally smooth algebras.
- `Algebra.FormallySmooth.iff_forall_subsingleton_exal`,
  `Algebra.FormallySmooth.iff_forall_subsingleton_exal'`,
  `Algebra.FormallySmooth.iff_forall_nonempty_splitting`: `Exal` and splitting criteria for
  `Algebra.FormallySmooth R A`.
- `AlgHom.InfinitesimalLift.vadd`, `AlgHom.InfinitesimalLift.vsub`,
  `AlgHom.InfinitesimalLift.existsUnique_vadd_eq`, `AlgHom.InfinitesimalLift.addAction`,
  `AlgHom.InfinitesimalLift.addTorsorOfNonempty`,
  `AlgHom.InfinitesimalLift.addTorsorOfFormallySmooth`,
  `AlgHom.InfinitesimalLift.equivDerivationOfBase`,
  `AlgHom.InfinitesimalLift.equivKaehlerLinearMapOfBase`: derivation torsor and `Ω[A⁄R]` bridge on
  `f.InfinitesimalLift I`.
- `TauCeti.Exal.nontrivial_int_zmod_two`,
  `Algebra.nontrivial_exal_and_not_formallySmooth_int_zmod_two`,
  `TauCeti.Exal.subsingleton_int_polynomial`, `AlgHom.InfinitesimalLift.polyIntLiftOfPoly`,
  `AlgHom.InfinitesimalLift.infinite_polyIntBaseMap`,
  `AlgHom.InfinitesimalLift.nontrivial_polyIntBaseMap`: non-degenerate witnesses.
-/

@[expose] public section

open scoped Polynomial TensorProduct

/-! ### Square-Zero Ideals, Cotangent Identifications, and Canonical Extensions -/

namespace Ideal

section SqZeroCotangent

universe v

variable {B : Type v} [CommRing B] (I : Ideal B)

/-- When an ideal `I` of a commutative ring `B` satisfies `I ^ 2 = ⊥`, the quotient map
`I.toCotangent : I →ₗ[B] I.Cotangent` is a `B`-linear isomorphism with inverse induced by
`Ideal.Cotangent.lift`. -/
def cotangentEquivOfSqZero (hI : I ^ 2 = ⊥) : I ≃ₗ[B] I.Cotangent where
  toLinearMap := I.toCotangent
  invFun := Ideal.Cotangent.lift (LinearMap.id : I →ₗ[B] I) fun x y ↦
    Subtype.ext (Ideal.mem_bot.mp (hI ▸ pow_two I ▸ Ideal.mul_mem_mul x.property y.property))
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective x
    rfl

/-- Defining equation for `Ideal.cotangentEquivOfSqZero` as `I.toCotangent`. -/
theorem cotangentEquivOfSqZero_def (hI : I ^ 2 = ⊥) :
    (I.cotangentEquivOfSqZero hI).toLinearMap = I.toCotangent :=
  rfl

/-- `Ideal.cotangentEquivOfSqZero` evaluates on `x : I` as `I.toCotangent x`. -/
@[simp, grind =]
theorem cotangentEquivOfSqZero_apply (hI : I ^ 2 = ⊥) (x : I) :
    I.cotangentEquivOfSqZero hI x = I.toCotangent x :=
  rfl

/-- The inverse of `Ideal.cotangentEquivOfSqZero` sends `I.toCotangent x` back to `x`. -/
@[simp, grind =]
theorem cotangentEquivOfSqZero_symm_toCotangent (hI : I ^ 2 = ⊥) (x : I) :
    (I.cotangentEquivOfSqZero hI).symm (I.toCotangent x) = x :=
  rfl

/-- Applying `I.toCotangent` after `(I.cotangentEquivOfSqZero hI).symm` is the identity on
`I.Cotangent`. -/
@[simp, grind =]
theorem toCotangent_cotangentEquivOfSqZero_symm (hI : I ^ 2 = ⊥) (m : I.Cotangent) :
    I.toCotangent ((I.cotangentEquivOfSqZero hI).symm m) = m :=
  (I.cotangentEquivOfSqZero hI).apply_symm_apply m

/-- When `I ^ 2 = ⊥`, multiplication in `B` descends modulo `I` to equip `I` with a canonical
`(B ⧸ I)`-module structure. -/
@[instance_reducible]
def moduleQuotientOfSqZero (hI : I ^ 2 = ⊥) : Module (B ⧸ I) I :=
  Module.compHom I <| Ideal.Quotient.lift I (algebraMap B (Module.End B I)) fun b hb ↦ by
    ext x
    exact Ideal.mem_bot.mp (hI ▸ pow_two I ▸ Ideal.mul_mem_mul hb x.property)

/-- Under `Ideal.moduleQuotientOfSqZero`, `Ideal.Quotient.mk I b` acts on `x : I` by `b • x`. -/
theorem moduleQuotientOfSqZero_smul_mk (hI : I ^ 2 = ⊥) (b : B) (x : I) :
    let _ : Module (B ⧸ I) I := I.moduleQuotientOfSqZero hI
    (Ideal.Quotient.mk I b) • x = b • x :=
  rfl

/-- Compatibility of `Ideal.moduleQuotientOfSqZero` on `I` with the ambient `B`-action. -/
theorem isScalarTower_quotient_of_sqZero (hI : I ^ 2 = ⊥) :
    let _ : Module (B ⧸ I) I := I.moduleQuotientOfSqZero hI
    IsScalarTower B (B ⧸ I) I :=
  let _ : Module (B ⧸ I) I := I.moduleQuotientOfSqZero hI
  ⟨fun b q x ↦ by
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective q
    exact mul_smul b b' x⟩

/-- When `I ^ 2 = ⊥`, `I.toCotangent` upgrades to a `(B ⧸ I)`-linear isomorphism between `I`
(equipped with `Ideal.moduleQuotientOfSqZero`) and `I.Cotangent`. -/
def cotangentLinearEquivOfSqZero (hI : I ^ 2 = ⊥) :
    let _ : Module (B ⧸ I) I := I.moduleQuotientOfSqZero hI
    I ≃ₗ[B ⧸ I] I.Cotangent :=
  let _ : Module (B ⧸ I) I := I.moduleQuotientOfSqZero hI
  have _ : IsScalarTower B (B ⧸ I) I := I.isScalarTower_quotient_of_sqZero hI
  { I.cotangentEquivOfSqZero hI with
    map_smul' q x := by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      change I.toCotangent (b • x) = (algebraMap B (B ⧸ I) b) • I.toCotangent x
      rw [algebraMap_smul, map_smul] }

/-- `Ideal.cotangentLinearEquivOfSqZero` evaluates on `x : I` as `I.toCotangent x`. -/
@[simp, grind =]
theorem cotangentLinearEquivOfSqZero_apply (hI : I ^ 2 = ⊥) (x : I) :
    I.cotangentLinearEquivOfSqZero hI x = I.toCotangent x :=
  rfl

/-- The inverse of `Ideal.cotangentLinearEquivOfSqZero` sends `I.toCotangent x` back to `x`. -/
@[simp, grind =]
theorem cotangentLinearEquivOfSqZero_symm_toCotangent (hI : I ^ 2 = ⊥) (x : I) :
    (I.cotangentLinearEquivOfSqZero hI).symm (I.toCotangent x) = x :=
  rfl

end SqZeroCotangent

end Ideal

namespace TauCeti.SquareZeroExtension

section OfSqZeroIdeal

universe u v

variable (R : Type u) {B : Type v} [CommRing R] [CommRing B] [Algebra R B]

/-- The canonical square-zero extension `0 → I / I² → B → B / I → 0` of `B ⧸ I` by `I.Cotangent`
over `R` associated to an ideal `I ≤ B` satisfying `I ^ 2 = ⊥`. -/
def ofSqZeroIdeal (I : Ideal B) (hI : I ^ 2 = ⊥) :
    TauCeti.SquareZeroExtension.{v} R (B ⧸ I) I.Cotangent where
  Ring := B
  π := Ideal.Quotient.mkₐ R I
  π_surjective := Ideal.Quotient.mk_surjective
  ι := (I.subtype.comp (I.cotangentEquivOfSqZero hI).symm.toLinearMap).toAddMonoidHom
  ι_injective := Subtype.val_injective.comp (I.cotangentEquivOfSqZero hI).symm.injective
  exact x := by
    constructor
    · intro hx
      exact ⟨I.toCotangent ⟨x, Ideal.Quotient.eq_zero_iff_mem.mp hx⟩, rfl⟩
    · rintro ⟨m, rfl⟩
      obtain ⟨y, rfl⟩ := I.toCotangent_surjective m
      exact Ideal.Quotient.eq_zero_iff_mem.mpr y.property
  mul_ι x m := by
    obtain ⟨y, rfl⟩ := I.toCotangent_surjective m
    have hxy : Ideal.Quotient.mk I x • I.toCotangent y = I.toCotangent (x • y) := by
      change algebraMap B (B ⧸ I) x • I.toCotangent y = I.toCotangent (x • y)
      rw [algebraMap_smul, map_smul]
    change x * ((I.cotangentEquivOfSqZero hI).symm (I.toCotangent y) : B) =
      ((I.cotangentEquivOfSqZero hI).symm (Ideal.Quotient.mk I x • I.toCotangent y) : B)
    rw [hxy]
    rfl

/-- The underlying ring of `ofSqZeroIdeal R I hI` is `B`. -/
theorem ofSqZeroIdeal_ring (I : Ideal B) (hI : I ^ 2 = ⊥) :
    (ofSqZeroIdeal R I hI).Ring = B :=
  rfl

/-- The projection of `ofSqZeroIdeal R I hI` is `Ideal.Quotient.mkₐ R I`. -/
theorem ofSqZeroIdeal_def_π (I : Ideal B) (hI : I ^ 2 = ⊥) :
    (ofSqZeroIdeal R I hI).π = Ideal.Quotient.mkₐ R I :=
  rfl

/-- Pointwise evaluation of the projection `(ofSqZeroIdeal R I hI).π` at `b : B`. -/
@[simp, grind =]
theorem ofSqZeroIdeal_π_apply (I : Ideal B) (hI : I ^ 2 = ⊥) (b : B) :
    (ofSqZeroIdeal R I hI).π b = Ideal.Quotient.mk I b :=
  rfl

/-- Pointwise evaluation of the inclusion `(ofSqZeroIdeal R I hI).ι` at `m : I.Cotangent`. -/
@[simp, grind =]
theorem ofSqZeroIdeal_ι_apply (I : Ideal B) (hI : I ^ 2 = ⊥) (m : I.Cotangent) :
    (ofSqZeroIdeal R I hI).ι m = ((I.cotangentEquivOfSqZero hI).symm m : B) :=
  rfl

/-- The inclusion `(ofSqZeroIdeal R I hI).ι` sends `I.toCotangent x` to `(x : B)`. -/
@[simp, grind =]
theorem ofSqZeroIdeal_ι_toCotangent (I : Ideal B) (hI : I ^ 2 = ⊥) (x : I) :
    (ofSqZeroIdeal R I hI).ι (I.toCotangent x) = (x : B) :=
  rfl

end OfSqZeroIdeal

end TauCeti.SquareZeroExtension

/-! ### Infinitesimal Lift Fibers -/

namespace AlgHom

section InfinitesimalLiftFiber

universe u v w

variable {R : Type u} {A : Type v} {B : Type w}
  [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- The set `{g : A →ₐ[R] B | (Ideal.Quotient.mkₐ R I).comp g = f}` of `R`-algebra homomorphisms
lifting `f : A →ₐ[R] B ⧸ I` modulo an ideal `I ≤ B`. -/
def liftSet (I : Ideal B) (f : A →ₐ[R] B ⧸ I) : Set (A →ₐ[R] B) :=
  {g | (Ideal.Quotient.mkₐ R I).comp g = f}

/-- Defining equation for `AlgHom.liftSet`. -/
theorem liftSet_def (I : Ideal B) (f : A →ₐ[R] B ⧸ I) :
    f.liftSet I = {g | (Ideal.Quotient.mkₐ R I).comp g = f} :=
  rfl

/-- Membership characterization for `AlgHom.liftSet`. -/
@[simp, grind =]
theorem mem_liftSet_iff {I : Ideal B} {f : A →ₐ[R] B ⧸ I} {g : A →ₐ[R] B} :
    g ∈ f.liftSet I ↔ (Ideal.Quotient.mkₐ R I).comp g = f :=
  Iff.rfl

/-- An *infinitesimal lift* of an `R`-algebra homomorphism `f : A →ₐ[R] B ⧸ I` modulo `I ≤ B` is an
`R`-algebra homomorphism `toAlgHom : A →ₐ[R] B` whose composition with `Ideal.Quotient.mkₐ R I`
equals `f`. -/
structure InfinitesimalLift (I : Ideal B) (f : A →ₐ[R] B ⧸ I) where
  /-- The underlying `R`-algebra homomorphism `A →ₐ[R] B`. -/
  toAlgHom : A →ₐ[R] B
  /-- Compatibility `(Ideal.Quotient.mkₐ R I).comp toAlgHom = f` with the quotient projection. -/
  comp_mkₐ : (Ideal.Quotient.mkₐ R I).comp toAlgHom = f

attribute [simp] InfinitesimalLift.comp_mkₐ

namespace InfinitesimalLift

variable {I : Ideal B} {f : A →ₐ[R] B ⧸ I}

/-- Two infinitesimal lifts in `f.InfinitesimalLift I` are equal if their underlying `R`-algebra
homomorphisms agree pointwise. -/
@[ext]
theorem ext {g₁ g₂ : f.InfinitesimalLift I} (h : ∀ a, g₁.toAlgHom a = g₂.toAlgHom a) :
    g₁ = g₂ := by
  cases g₁
  cases g₂
  congr
  exact AlgHom.ext h

/-- Coercion from `f.InfinitesimalLift I` to `A →ₐ[R] B` is injective. -/
theorem toAlgHom_injective :
    Function.Injective (toAlgHom : f.InfinitesimalLift I → A →ₐ[R] B) := fun _ _ h ↦
  ext (AlgHom.congr_fun h)

/-- `f.InfinitesimalLift I` coerces to functions `A → B` via `toAlgHom`. -/
instance instFunLike : FunLike (f.InfinitesimalLift I) A B where
  coe g := g.toAlgHom
  coe_injective _ _ h := ext (congrFun h)

/-- `f.InfinitesimalLift I` is an `R`-algebra homomorphism class from `A` to `B`. -/
instance instAlgHomClass : AlgHomClass (f.InfinitesimalLift I) R A B where
  map_mul g := map_mul g.toAlgHom
  map_one g := map_one g.toAlgHom
  map_add g := map_add g.toAlgHom
  map_zero g := map_zero g.toAlgHom
  commutes g := g.toAlgHom.commutes

/-- Function coercion of `g.toAlgHom` agrees with the `FunLike` coercion of `g`. -/
@[simp, grind =]
theorem coe_toAlgHom (g : f.InfinitesimalLift I) : (g.toAlgHom : A → B) = g :=
  rfl

/-- Evaluating `g.toAlgHom` at `a : A` agrees with applying `g` via `FunLike`. -/
@[simp, grind =]
theorem toAlgHom_apply (g : f.InfinitesimalLift I) (a : A) : g.toAlgHom a = g a :=
  rfl

/-- Function coercion of a constructed infinitesimal lift `⟨g, hg⟩` is `g`. -/
@[simp, grind =]
theorem coe_mk (g : A →ₐ[R] B) (hg : (Ideal.Quotient.mkₐ R I).comp g = f) :
    ((⟨g, hg⟩ : f.InfinitesimalLift I) : A → B) = g :=
  rfl

/-- Reducing `g a` modulo `I` recovers `f a`. -/
@[simp, grind =]
theorem mk_apply (g : f.InfinitesimalLift I) (a : A) :
    Ideal.Quotient.mk I (g a) = f a :=
  AlgHom.congr_fun g.comp_mkₐ a

/-- The underlying `R`-algebra homomorphism of `g : f.InfinitesimalLift I` belongs to
`f.liftSet I`. -/
theorem toAlgHom_mem_liftSet (g : f.InfinitesimalLift I) : g.toAlgHom ∈ f.liftSet I :=
  g.comp_mkₐ

/-- Canonical equivalence between `f.InfinitesimalLift I` and `f.liftSet I`. -/
def equivLiftSet (I : Ideal B) (f : A →ₐ[R] B ⧸ I) :
    f.InfinitesimalLift I ≃ f.liftSet I where
  toFun g := ⟨g.toAlgHom, g.comp_mkₐ⟩
  invFun g := ⟨g.val, g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The underlying `R`-algebra homomorphism of `equivLiftSet I f g` is `g.toAlgHom`. -/
@[simp, grind =]
theorem coe_equivLiftSet_apply (g : f.InfinitesimalLift I) :
    ((equivLiftSet I f g : f.liftSet I) : A →ₐ[R] B) = g.toAlgHom :=
  rfl

/-- The underlying `R`-algebra homomorphism of `(equivLiftSet I f).symm g` is `g.1`. -/
@[simp, grind =]
theorem equivLiftSet_symm_toAlgHom (g : f.liftSet I) :
    ((equivLiftSet I f).symm g).toAlgHom = g.val :=
  rfl

/-- Two lifts in `f.InfinitesimalLift I` differ pointwise by elements of `I`. -/
theorem sub_mem_ideal (g₁ g₂ : f.InfinitesimalLift I) (a : A) :
    g₁ a - g₂ a ∈ I := by
  rw [← Ideal.Quotient.eq, mk_apply, mk_apply]

/-- When `Algebra.FormallySmooth R A` and `I` is nilpotent, `f.InfinitesimalLift I` has a canonical
witness given by `Algebra.FormallySmooth.lift`. -/
noncomputable def ofFormallySmooth [Algebra.FormallySmooth R A] (hI : IsNilpotent I)
    (f : A →ₐ[R] B ⧸ I) : f.InfinitesimalLift I where
  toAlgHom := Algebra.FormallySmooth.lift I hI f
  comp_mkₐ := Algebra.FormallySmooth.comp_lift I hI f

/-- When `Algebra.FormallySmooth R A` and `I` is nilpotent, `f.InfinitesimalLift I` is nonempty. -/
theorem nonempty_of_formallySmooth [Algebra.FormallySmooth R A] (hI : IsNilpotent I)
    (f : A →ₐ[R] B ⧸ I) : Nonempty (f.InfinitesimalLift I) :=
  ⟨ofFormallySmooth hI f⟩

end InfinitesimalLift

end InfinitesimalLiftFiber

end AlgHom

/-! ### Exal Characterization of Formal Smoothness -/

namespace TauCeti

section FormallySmoothSplitting

universe w w' u v t c n

variable {R : Type u} {A : Type v} {M : Type t}
  [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]

namespace SquareZeroExtension

/-- Every square-zero extension `E` of a formally smooth `R`-algebra `A` by an `A`-module `M`
admits an `R`-algebra splitting lifting `AlgHom.id R A` along `E.π`. -/
noncomputable def splittingOfFormallySmooth (E : SquareZeroExtension.{w} R A M)
    [Algebra.FormallySmooth R A] : E.Splitting where
  toAlgHom := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R A) E.π E.π_surjective
    ⟨2, E.sq_ker_π⟩
  π_toAlgHom := Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R A) E.π
    E.π_surjective ⟨2, E.sq_ker_π⟩

/-- Defining equation for `TauCeti.SquareZeroExtension.splittingOfFormallySmooth`. -/
theorem splittingOfFormallySmooth_def (E : SquareZeroExtension.{w} R A M)
    [Algebra.FormallySmooth R A] :
    E.splittingOfFormallySmooth.toAlgHom =
      Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R A) E.π E.π_surjective
        ⟨2, E.sq_ker_π⟩ :=
  rfl

/-- Every square-zero extension of a formally smooth `R`-algebra `A` has a nonempty type of
`R`-algebra splittings. -/
theorem nonempty_splitting_of_formallySmooth (E : SquareZeroExtension.{w} R A M)
    [Algebra.FormallySmooth R A] : Nonempty E.Splitting :=
  ⟨E.splittingOfFormallySmooth⟩

/-- If `A` is formally smooth over `R`, any `R`-algebra homomorphism `ψ : A →ₐ[R] C` lifts along
the projection `F.π : F.Ring →ₐ[R] C` of any square-zero extension `F` of `C` over `R`. -/
theorem exists_lift_of_formallySmooth {C : Type c} {N : Type n}
    [CommRing C] [Algebra R C] [AddCommGroup N] [Module C N]
    (F : SquareZeroExtension.{w'} R C N) (ψ : A →ₐ[R] C) [Algebra.FormallySmooth R A] :
    ∃ g : A →ₐ[R] F.Ring, F.π.comp g = ψ :=
  ⟨Algebra.FormallySmooth.liftOfSurjective ψ F.π F.π_surjective ⟨2, F.sq_ker_π⟩,
    Algebra.FormallySmooth.comp_liftOfSurjective ψ F.π F.π_surjective ⟨2, F.sq_ker_π⟩⟩

end SquareZeroExtension

namespace Exal

/-- Helper equipping an `A`-module `M` (over a commutative `R`-algebra `A`) with its canonical
symmetric `(R, A)`-bimodule structure so that `0 : Exal R A M` is available locally without
polluting public theorem signatures. -/
private theorem exists_trivial_extensionClass_iff :
    ∃ x₀ : Exal R A M, ∀ E : SquareZeroExtension.{max v t} R A M,
      E.extensionClass = x₀ ↔ Nonempty E.Splitting := by
  let _ : Module R M := Module.compHom M (algebraMap R A)
  have hrm (r : R) (m : M) : r • m = algebraMap R A r • m :=
    MulAction.compHom_smul_def (algebraMap R A).toMonoidHom r m
  have _ : IsScalarTower R A M :=
    ⟨fun r a m ↦ by rw [hrm, Algebra.smul_def, mul_smul]⟩
  let _ : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
  have _ : IsCentralScalar A M := ⟨fun _ _ ↦ rfl⟩
  have _ : IsScalarTower R Aᵐᵒᵖ M :=
    ⟨fun r b m ↦ by
      rw [← MulOpposite.op_unop b, op_smul_eq_smul, ← MulOpposite.op_smul, op_smul_eq_smul]
      exact smul_assoc r b.unop m⟩
  exact ⟨0, fun E ↦ E.extensionClass_eq_zero_iff⟩

private theorem subsingleton_of_forall_splitting_aux
    (h : ∀ E : SquareZeroExtension.{max v t} R A M, Nonempty E.Splitting) :
    Subsingleton (Exal R A M) := by
  obtain ⟨x₀, hx₀⟩ := exists_trivial_extensionClass_iff (R := R) (A := A) (M := M)
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨E, rfl⟩ := SquareZeroExtension.extensionClass_surjective x
  obtain ⟨F, rfl⟩ := SquareZeroExtension.extensionClass_surjective y
  rw [(hx₀ E).mpr (h E), (hx₀ F).mpr (h F)]

private theorem nonempty_splitting_of_subsingleton_aux
    (E : SquareZeroExtension.{max v t} R A M) [Subsingleton (Exal R A M)] :
    Nonempty E.Splitting := by
  obtain ⟨x₀, hx₀⟩ := exists_trivial_extensionClass_iff (R := R) (A := A) (M := M)
  exact (hx₀ E).mp (Subsingleton.elim E.extensionClass x₀)

/-- When `A` is formally smooth over `R`, `TauCeti.Exal R A M` is a subsingleton for every
`A`-module `M`. -/
instance subsingleton_of_formallySmooth [Algebra.FormallySmooth R A] :
    Subsingleton (Exal R A M) :=
  subsingleton_of_forall_splitting_aux fun E ↦ E.nonempty_splitting_of_formallySmooth

/-- Every element of `TauCeti.Exal R A M` equals `0` when `Algebra.FormallySmooth R A`. -/
theorem eq_zero_of_formallySmooth [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module R M]
    [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [Algebra.FormallySmooth R A]
    (x : Exal R A M) : x = 0 :=
  Subsingleton.elim x 0

end Exal

namespace SquareZeroExtension

/-- When `A` is formally smooth over `R`, the morphism obstruction class
`F.morphismObstruction A ∈ Exal R A N` of an `R`-algebra map `A → C` along any square-zero
extension `F` of `C` by `N` vanishes. -/
theorem morphismObstruction_eq_zero_of_formallySmooth {C : Type v} [CommRing C] [Algebra R C]
    {N : Type t} [AddCommGroup N] [Module C N] (F : SquareZeroExtension.{max v t} R C N)
    [Algebra A C] [IsScalarTower R A C] [Module A N] [IsScalarTower A C N]
    [Module Aᵐᵒᵖ N] [IsCentralScalar A N] [Module R N] [IsScalarTower R A N]
    [IsScalarTower R Aᵐᵒᵖ N] [Algebra.FormallySmooth R A] :
    F.morphismObstruction A = 0 :=
  Exal.eq_zero_of_formallySmooth (F.morphismObstruction A)

end SquareZeroExtension

end FormallySmoothSplitting

end TauCeti

namespace Algebra.FormallySmooth

section ExalCriterion

universe u v

/-- `A` is formally smooth over `R` if and only if `TauCeti.Exal R A M` is a subsingleton for every
`A`-module `M` in `Type (max u v)`. -/
theorem iff_forall_subsingleton_exal {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] :
    Algebra.FormallySmooth R A ↔
      ∀ (M : Type (max u v)) [AddCommGroup M] [Module A M],
        Subsingleton (TauCeti.Exal R A M) := by
  refine ⟨fun _ _ _ _ ↦ inferInstance, fun hExal ↦ ?_⟩
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f ↦ ?_
  let _ : Algebra A (B ⧸ I) := f.toRingHom.toAlgebra
  have _ : IsScalarTower R A (B ⧸ I) := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let _ : Module A I.Cotangent := Module.compHom I.Cotangent f.toRingHom
  have _ : IsScalarTower A (B ⧸ I) I.Cotangent :=
    ⟨fun a q m ↦ by
      change (f a * q) • m = f a • (q • m)
      exact mul_smul (f a) q m⟩
  let E : TauCeti.SquareZeroExtension.{max u v} R (B ⧸ I) I.Cotangent :=
    TauCeti.SquareZeroExtension.ofSqZeroIdeal R I hI
  have _ : Subsingleton (TauCeti.Exal R A I.Cotangent) := hExal I.Cotangent
  obtain ⟨s⟩ := TauCeti.Exal.nonempty_splitting_of_subsingleton_aux (E.pullback A)
  obtain ⟨g, hg⟩ := E.splittingPullbackEquiv A s
  exact ⟨g, hg⟩

/-- Single-universe specialization of `iff_forall_subsingleton_exal`: for `{R A : Type u}`, `A` is
formally smooth over `R` if and only if `TauCeti.Exal R A M` is a subsingleton for every `A`-module
`M : Type u`. -/
theorem iff_forall_subsingleton_exal' {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] :
    Algebra.FormallySmooth R A ↔
      ∀ (M : Type u) [AddCommGroup M] [Module A M], Subsingleton (TauCeti.Exal R A M) :=
  iff_forall_subsingleton_exal

/-- `A` is formally smooth over `R` if and only if every square-zero extension of `A` by an
`A`-module `M : Type (max u v)` over `R` admits an `R`-algebra splitting. -/
theorem iff_forall_nonempty_splitting {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] :
    Algebra.FormallySmooth R A ↔
      ∀ (M : Type (max u v)) [AddCommGroup M] [Module A M]
        (E : TauCeti.SquareZeroExtension.{max u v} R A M), Nonempty E.Splitting := by
  rw [iff_forall_subsingleton_exal]
  refine ⟨fun h M _ _ E ↦ ?_, fun h M _ _ ↦
    TauCeti.Exal.subsingleton_of_forall_splitting_aux (h M)⟩
  have _ : Subsingleton (TauCeti.Exal R A M) := h M
  exact TauCeti.Exal.nonempty_splitting_of_subsingleton_aux E

end ExalCriterion

end Algebra.FormallySmooth

/-! ### Affine Torsor Structure of Infinitesimal Lifts under Derivations -/

namespace AlgHom.InfinitesimalLift

section DerivationTorsor

universe u v w

variable {R : Type u} {A : Type v} {B : Type w}
  [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

section TowerBaseLift

variable {I : Ideal B} [Algebra A B] [IsScalarTower R A B]

/-- In an algebra tower `R → A → B`, `IsScalarTower.toAlgHom R A B` is the canonical basepoint in
`(IsScalarTower.toAlgHom R A (B ⧸ I)).InfinitesimalLift I`. -/
def baseLift (I : Ideal B) :
    (IsScalarTower.toAlgHom R A (B ⧸ I)).InfinitesimalLift I where
  toAlgHom := IsScalarTower.toAlgHom R A B
  comp_mkₐ := AlgHom.ext fun _ ↦ rfl

/-- `baseLift I` evaluates at `a : A` as `algebraMap A B a`. -/
@[simp, grind =]
theorem baseLift_apply (a : A) : baseLift (R := R) I a = algebraMap A B a :=
  rfl

/-- Bridge from Mathlib's `derivationToSquareZeroEquivLift`: in an algebra tower `R → A → B` with
`I ^ 2 = ⊥`, `Derivation R A I` corresponds bijectively to
`(IsScalarTower.toAlgHom R A (B ⧸ I)).InfinitesimalLift I`. -/
def equivDerivationOfBase (hI : I ^ 2 = ⊥) :
    (IsScalarTower.toAlgHom R A (B ⧸ I)).InfinitesimalLift I ≃ Derivation R A I :=
  (equivLiftSet I (IsScalarTower.toAlgHom R A (B ⧸ I))).trans
    (derivationToSquareZeroEquivLift I hI).symm

/-- Pointwise evaluation in `B` of the derivation `equivDerivationOfBase hI g`. -/
@[simp, grind =]
theorem coe_equivDerivationOfBase_apply (hI : I ^ 2 = ⊥)
    (g : (IsScalarTower.toAlgHom R A (B ⧸ I)).InfinitesimalLift I) (a : A) :
    (equivDerivationOfBase hI g a : B) = g a - algebraMap A B a :=
  rfl

/-- Pointwise evaluation of the lift `(equivDerivationOfBase hI).symm D`. -/
@[simp, grind =]
theorem equivDerivationOfBase_symm_apply (hI : I ^ 2 = ⊥)
    (D : Derivation R A I) (a : A) :
    (equivDerivationOfBase hI).symm D a = (D a : B) + algebraMap A B a :=
  rfl

end TowerBaseLift

section GeneralFiberTorsor

variable {I : Ideal B} {f : A →ₐ[R] B ⧸ I}
  [Algebra A (B ⧸ I)] [IsScalarTower R A (B ⧸ I)]
  [Module (B ⧸ I) I] [IsScalarTower B (B ⧸ I) I]
  [Module A I] [IsScalarTower A (B ⧸ I) I]

/-- When `f = IsScalarTower.toAlgHom R A (B ⧸ I)` and `I` carries a compatible `(B ⧸ I)`-module
structure, any `g : f.InfinitesimalLift I` computes `a • x` on `x : I` as `g a * x` in `B`. -/
theorem smul_ideal_eq_mul (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I))
    (g : f.InfinitesimalLift I) (a : A) (x : I) :
    (a • x : I).val = g a * x.val := by
  have ha : Ideal.Quotient.mk I (g a) = algebraMap A (B ⧸ I) a := by
    rw [g.mk_apply, hf, IsScalarTower.toAlgHom_apply]
  have h1 : a • x = (Ideal.Quotient.mk I (g a)) • x := by
    rw [← algebraMap_smul (B ⧸ I) a x, ha]
  have h2 : (Ideal.Quotient.mk I (g a)) • x = g a • x := by
    change (algebraMap B (B ⧸ I) (g a)) • x = g a • x
    exact algebraMap_smul (B ⧸ I) (g a) x
  rw [h1, h2]
  rfl

/-- Translation `D +_{\mathrm{lift}} g` of an infinitesimal lift `g : f.InfinitesimalLift I` by an
`R`-derivation `D : Derivation R A I` when `I ^ 2 = ⊥`. -/
def vadd (hI : I ^ 2 = ⊥) (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I))
    (D : Derivation R A I) (g : f.InfinitesimalLift I) : f.InfinitesimalLift I where
  toAlgHom :=
    { toFun := fun a ↦ (D a : B) + g a
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [add_add_add_comm]
      map_mul' := fun x y ↦ by
        have hmul : (D x : B) * (D y : B) = 0 :=
          Ideal.mem_bot.mp (hI ▸ pow_two I ▸ Ideal.mul_mem_mul (D x).property (D y).property)
        have hleb := congrArg Subtype.val (D.leibniz x y)
        rw [Submodule.coe_add, smul_ideal_eq_mul hf g x (D y),
          smul_ideal_eq_mul hf g y (D x)] at hleb
        calc
          (D (x * y) : B) + g (x * y)
              = (g x * (D y : B) + g y * (D x : B)) + g x * g y := by rw [hleb, map_mul]
          _ = ((D x : B) + g x) * ((D y : B) + g y) := by
              rw [add_mul, mul_add, mul_add, hmul, zero_add]
              ring
      commutes' := fun r ↦ by simp [AlgHomClass.commutes] }
  comp_mkₐ := by
    ext a
    change Ideal.Quotient.mk I ((D a : B) + g a) = f a
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (D a).property, zero_add, g.mk_apply]

/-- Pointwise evaluation of the translated lift `vadd hI hf D g`. -/
@[simp, grind =]
theorem vadd_apply (hI : I ^ 2 = ⊥) (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I))
    (D : Derivation R A I) (g : f.InfinitesimalLift I) (a : A) :
    vadd hI hf D g a = (D a : B) + g a :=
  rfl

/-- Difference derivation `g₁ -_{\mathrm{lift}} g₂ : Derivation R A I` between two infinitesimal
lifts `g₁, g₂ : f.InfinitesimalLift I` modulo `I ^ 2 = ⊥`, extending
`diffToIdealOfQuotientCompEq`. -/
def vsub (hI : I ^ 2 = ⊥) (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I))
    (g₁ g₂ : f.InfinitesimalLift I) : Derivation R A I where
  toLinearMap := diffToIdealOfQuotientCompEq I g₁.toAlgHom g₂.toAlgHom
    (g₁.comp_mkₐ.trans g₂.comp_mkₐ.symm)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' x y := Subtype.ext <| by
    let δ := diffToIdealOfQuotientCompEq I g₁.toAlgHom g₂.toAlgHom
      (g₁.comp_mkₐ.trans g₂.comp_mkₐ.symm)
    have hmul : (δ x : B) * (δ y : B) = 0 :=
      Ideal.mem_bot.mp (hI ▸ pow_two I ▸ Ideal.mul_mem_mul (δ x).property (δ y).property)
    have hdx : (δ x : B) = g₁ x - g₂ x := rfl
    have hdy : (δ y : B) = g₁ y - g₂ y := rfl
    have hdxy : (δ (x * y) : B) = g₁ (x * y) - g₂ (x * y) := rfl
    rw [hdx, hdy] at hmul
    change (δ (x * y) : B) = (x • δ y + y • δ x : I).val
    rw [Submodule.coe_add, smul_ideal_eq_mul hf g₂ x (δ y), smul_ideal_eq_mul hf g₂ y (δ x),
      hdxy, hdx, hdy, map_mul, map_mul]
    linear_combination hmul

/-- The underlying linear map of `AlgHom.InfinitesimalLift.vsub` is
`diffToIdealOfQuotientCompEq`. -/
theorem vsub_toLinearMap (hI : I ^ 2 = ⊥) (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I))
    (g₁ g₂ : f.InfinitesimalLift I) :
    (vsub hI hf g₁ g₂).toLinearMap =
      diffToIdealOfQuotientCompEq I g₁.toAlgHom g₂.toAlgHom
        (g₁.comp_mkₐ.trans g₂.comp_mkₐ.symm) :=
  rfl

/-- Pointwise evaluation in `B` of the difference derivation `vsub hI hf g₁ g₂`. -/
@[simp, grind =]
theorem coe_vsub_apply (hI : I ^ 2 = ⊥) (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I))
    (g₁ g₂ : f.InfinitesimalLift I) (a : A) :
    (vsub hI hf g₁ g₂ a : B) = g₁ a - g₂ a :=
  rfl

/-- Translating an infinitesimal lift by the zero derivation fixes it. -/
@[simp]
theorem zero_vadd_eq (hI : I ^ 2 = ⊥) (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I))
    (g : f.InfinitesimalLift I) :
    vadd hI hf 0 g = g :=
  ext fun a ↦ by simp

/-- Associativity of translation by derivations on `f.InfinitesimalLift I`. -/
@[simp]
theorem add_vadd_eq (hI : I ^ 2 = ⊥) (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I))
    (D₁ D₂ : Derivation R A I) (g : f.InfinitesimalLift I) :
    vadd hI hf (D₁ + D₂) g = vadd hI hf D₁ (vadd hI hf D₂ g) :=
  ext fun a ↦ by simp [add_assoc]

/-- Translating `g₂` by the difference derivation `vsub hI hf g₁ g₂` recovers `g₁`. -/
@[simp]
theorem vsub_vadd_eq (hI : I ^ 2 = ⊥) (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I))
    (g₁ g₂ : f.InfinitesimalLift I) :
    vadd hI hf (vsub hI hf g₁ g₂) g₂ = g₁ :=
  ext fun a ↦ by simp

/-- The difference derivation between `vadd hI hf D g` and `g` recovers `D`. -/
@[simp]
theorem vadd_vsub_eq (hI : I ^ 2 = ⊥) (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I))
    (D : Derivation R A I) (g : f.InfinitesimalLift I) :
    vsub hI hf (vadd hI hf D g) g = D :=
  Derivation.ext fun a ↦ Subtype.ext (by simp)

/-- Free and transitive action property: for `g₁, g₂ : f.InfinitesimalLift I` modulo `I ^ 2 = ⊥`,
`vsub hI hf g₁ g₂` is the unique `D : Derivation R A I` with `vadd hI hf D g₂ = g₁`. -/
theorem vadd_eq_iff_eq_vsub (hI : I ^ 2 = ⊥) (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I))
    {D : Derivation R A I} {g₁ g₂ : f.InfinitesimalLift I} :
    vadd hI hf D g₂ = g₁ ↔ D = vsub hI hf g₁ g₂ :=
  ⟨fun h ↦ h ▸ (vadd_vsub_eq hI hf D g₂).symm, fun h ↦ h ▸ vsub_vadd_eq hI hf g₁ g₂⟩

/-- Existence and uniqueness of the translating derivation between any two infinitesimal lifts
modulo a square-zero ideal `I`. -/
theorem existsUnique_vadd_eq (hI : I ^ 2 = ⊥) (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I))
    (g₁ g₂ : f.InfinitesimalLift I) :
    ∃! D : Derivation R A I, vadd hI hf D g₂ = g₁ :=
  ⟨vsub hI hf g₁ g₂, vsub_vadd_eq hI hf g₁ g₂, fun _ hD ↦ (vadd_eq_iff_eq_vsub hI hf).mp hD⟩

/-- Additive group action of `Derivation R A I` on `f.InfinitesimalLift I` when `I ^ 2 = ⊥`. -/
@[instance_reducible]
def addAction (hI : I ^ 2 = ⊥) (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I)) :
    AddAction (Derivation R A I) (f.InfinitesimalLift I) where
  vadd := vadd hI hf
  zero_vadd := zero_vadd_eq hI hf
  add_vadd := add_vadd_eq hI hf

/-- When `f.InfinitesimalLift I` is nonempty and `I ^ 2 = ⊥`, `f.InfinitesimalLift I` is an affine
torsor (`AddTorsor`) over `Derivation R A I`. -/
@[instance_reducible]
def addTorsorOfNonempty (hI : I ^ 2 = ⊥) (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I))
    [Nonempty (f.InfinitesimalLift I)] :
    AddTorsor (Derivation R A I) (f.InfinitesimalLift I) :=
  let instAct : AddAction (Derivation R A I) (f.InfinitesimalLift I) := addAction hI hf
  { instAct with
    vsub := vsub hI hf
    vsub_vadd' := vsub_vadd_eq hI hf
    vadd_vsub' := vadd_vsub_eq hI hf }

/-- When `Algebra.FormallySmooth R A` and `I ^ 2 = ⊥`, `f.InfinitesimalLift I` is nonempty and
carries a canonical `AddTorsor (Derivation R A I)` structure. -/
@[instance_reducible]
noncomputable def addTorsorOfFormallySmooth [Algebra.FormallySmooth R A]
    (hI : I ^ 2 = ⊥) (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I)) :
    AddTorsor (Derivation R A I) (f.InfinitesimalLift I) :=
  have _ : Nonempty (f.InfinitesimalLift I) := nonempty_of_formallySmooth ⟨2, hI⟩ f
  addTorsorOfNonempty hI hf

/-- Explicit basepoint trivialization identifying `f.InfinitesimalLift I` with `Derivation R A I`
around a chosen lift `g₀`. -/
def equivDerivationOfBasepoint (hI : I ^ 2 = ⊥) (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I))
    (g₀ : f.InfinitesimalLift I) :
    f.InfinitesimalLift I ≃ Derivation R A I where
  toFun g := vsub hI hf g g₀
  invFun D := vadd hI hf D g₀
  left_inv g := vsub_vadd_eq hI hf g g₀
  right_inv D := vadd_vsub_eq hI hf D g₀

/-- `equivDerivationOfBasepoint hI hf g₀` sends `g` to `vsub hI hf g g₀`. -/
@[simp, grind =]
theorem equivDerivationOfBasepoint_apply (hI : I ^ 2 = ⊥)
    (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I)) (g₀ g : f.InfinitesimalLift I) :
    equivDerivationOfBasepoint hI hf g₀ g = vsub hI hf g g₀ :=
  rfl

/-- The inverse of `equivDerivationOfBasepoint hI hf g₀` sends `D` to `vadd hI hf D g₀`. -/
@[simp, grind =]
theorem equivDerivationOfBasepoint_symm_apply (hI : I ^ 2 = ⊥)
    (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I)) (g₀ : f.InfinitesimalLift I)
    (D : Derivation R A I) :
    (equivDerivationOfBasepoint hI hf g₀).symm D = vadd hI hf D g₀ :=
  rfl

/-- Kähler differential bridge: around `g₀ : f.InfinitesimalLift I` modulo `I ^ 2 = ⊥`,
`f.InfinitesimalLift I` corresponds bijectively to `Ω[A⁄R] →ₗ[A] I` via
`KaehlerDifferential.linearMapEquivDerivation`. -/
noncomputable def equivKaehlerLinearMapOfBase [IsScalarTower R A I] (hI : I ^ 2 = ⊥)
    (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I)) (g₀ : f.InfinitesimalLift I) :
    f.InfinitesimalLift I ≃ (Ω[A⁄R] →ₗ[A] I) :=
  (equivDerivationOfBasepoint hI hf g₀).trans
    (KaehlerDifferential.linearMapEquivDerivation R A).symm.toEquiv

/-- Evaluating `equivKaehlerLinearMapOfBase hI hf g₀ g` on `KaehlerDifferential.D R A a` gives
`g a - g₀ a` in `B`. -/
@[simp]
theorem equivKaehlerLinearMapOfBase_D_apply [IsScalarTower R A I] (hI : I ^ 2 = ⊥)
    (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I)) (g₀ g : f.InfinitesimalLift I) (a : A) :
    (equivKaehlerLinearMapOfBase hI hf g₀ g (KaehlerDifferential.D R A a) : B) = g a - g₀ a := by
  simp [equivKaehlerLinearMapOfBase]

/-- Evaluating the inverse lift `(equivKaehlerLinearMapOfBase hI hf g₀).symm φ` at `a : A` gives
`(φ (KaehlerDifferential.D R A a) : B) + g₀ a`. -/
@[simp]
theorem equivKaehlerLinearMapOfBase_symm_apply [IsScalarTower R A I] (hI : I ^ 2 = ⊥)
    (hf : f = IsScalarTower.toAlgHom R A (B ⧸ I)) (g₀ : f.InfinitesimalLift I)
    (φ : Ω[A⁄R] →ₗ[A] I) (a : A) :
    (equivKaehlerLinearMapOfBase hI hf g₀).symm φ a =
      (φ (KaehlerDifferential.D R A a) : B) + g₀ a :=
  rfl

end GeneralFiberTorsor

end DerivationTorsor

end AlgHom.InfinitesimalLift

/-! ### Non-Degenerate Witnesses -/

namespace TauCeti.Exal

/-- `TauCeti.Exal ℤ (ZMod 2) (ZMod 2)` is nontrivial, witnessed by the non-zero class of
`TauCeti.SquareZeroExtension.zmodFour`. -/
scoped instance nontrivial_int_zmod_two : Nontrivial (TauCeti.Exal ℤ (ZMod 2) (ZMod 2)) :=
  ⟨⟨TauCeti.SquareZeroExtension.zmodFour.extensionClass, 0,
    TauCeti.SquareZeroExtension.zmodFour_extensionClass_ne_zero⟩⟩

/-- Because `ℤ[X]` is formally smooth over `ℤ`, `TauCeti.Exal ℤ ℤ[X] M` vanishes for every
`ℤ[X]`-module `M`. -/
theorem subsingleton_int_polynomial (M : Type*) [AddCommGroup M] [Module ℤ[X] M] :
    Subsingleton (TauCeti.Exal ℤ ℤ[X] M) :=
  inferInstance

end TauCeti.Exal

namespace Algebra

/-- `ZMod 2` has nontrivial obstruction group `TauCeti.Exal ℤ (ZMod 2) (ZMod 2)` and is therefore
not formally smooth over `ℤ`. -/
theorem nontrivial_exal_and_not_formallySmooth_int_zmod_two :
    Nontrivial (TauCeti.Exal ℤ (ZMod 2) (ZMod 2)) ∧ ¬ Algebra.FormallySmooth ℤ (ZMod 2) :=
  ⟨TauCeti.Exal.nontrivial_int_zmod_two, fun h ↦
    @false_of_nontrivial_of_subsingleton (TauCeti.Exal ℤ (ZMod 2) (ZMod 2))
      TauCeti.Exal.nontrivial_int_zmod_two (@TauCeti.Exal.subsingleton_of_formallySmooth _ _ _ _ _ _
        _ _ h)⟩

end Algebra

namespace AlgHom.InfinitesimalLift

/-- The square-zero augmentation ideal `TrivSqZeroExt.kerIdeal ℤ[X] ℤ[X]` of the dual-number ring
`ℤ[X][ε] = TrivSqZeroExt ℤ[X] ℤ[X]`. -/
noncomputable def polyIntAugIdeal : Ideal (TrivSqZeroExt ℤ[X] ℤ[X]) :=
  TrivSqZeroExt.kerIdeal ℤ[X] ℤ[X]

/-- Defining equation for `polyIntAugIdeal`. -/
theorem polyIntAugIdeal_def : polyIntAugIdeal = TrivSqZeroExt.kerIdeal ℤ[X] ℤ[X] :=
  rfl

/-- `polyIntAugIdeal` has square zero. -/
@[simp]
theorem polyIntAugIdeal_sq : polyIntAugIdeal ^ 2 = ⊥ :=
  TrivSqZeroExt.kerIdeal_sq ℤ[X] ℤ[X]

/-- Canonical `ℤ`-algebra inclusion `ℤ[X] →ₐ[ℤ] TrivSqZeroExt ℤ[X] ℤ[X] ⧸ polyIntAugIdeal`
identifying `ℤ[X]` with the residue algebra modulo `(ε)`. -/
noncomputable def polyIntBaseMap :
    ℤ[X] →ₐ[ℤ] TrivSqZeroExt ℤ[X] ℤ[X] ⧸ polyIntAugIdeal :=
  (Ideal.Quotient.mkₐ ℤ polyIntAugIdeal).comp (TrivSqZeroExt.inlAlgHom ℤ ℤ[X] ℤ[X])

/-- Defining equation for `polyIntBaseMap`. -/
theorem polyIntBaseMap_def :
    polyIntBaseMap =
      (Ideal.Quotient.mkₐ ℤ polyIntAugIdeal).comp (TrivSqZeroExt.inlAlgHom ℤ ℤ[X] ℤ[X]) :=
  rfl

/-- Pointwise evaluation of `polyIntBaseMap` on `f : ℤ[X]`. -/
@[simp]
theorem polyIntBaseMap_apply (f : ℤ[X]) :
    polyIntBaseMap f = Ideal.Quotient.mk polyIntAugIdeal (TrivSqZeroExt.inl f) :=
  rfl

/-- Explicit family of infinitesimal lifts of `polyIntBaseMap` indexed by `p ∈ ℤ[X]`, sending `X` to
`inl X + inr p` (`X + p ε`). -/
noncomputable def polyIntLiftOfPoly (p : ℤ[X]) :
    polyIntBaseMap.InfinitesimalLift polyIntAugIdeal where
  toAlgHom := Polynomial.aeval (TrivSqZeroExt.inl Polynomial.X + TrivSqZeroExt.inr p)
  comp_mkₐ := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, Polynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk, map_add,
      polyIntBaseMap_apply]
    have hp : Ideal.Quotient.mk polyIntAugIdeal (TrivSqZeroExt.inr p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        ((TrivSqZeroExt.mem_kerIdeal_iff_inr ℤ[X] ℤ[X] _).mpr rfl)
    rw [hp, add_zero]

/-- Evaluating `polyIntLiftOfPoly p` at `Polynomial.X` yields `inl X + inr p`. -/
@[simp]
theorem polyIntLiftOfPoly_X (p : ℤ[X]) :
    polyIntLiftOfPoly p Polynomial.X =
      TrivSqZeroExt.inl Polynomial.X + TrivSqZeroExt.inr p :=
  Polynomial.aeval_X _

/-- Distinct polynomials `p : ℤ[X]` determine distinct infinitesimal lifts of `polyIntBaseMap`. -/
theorem polyIntLiftOfPoly_injective : Function.Injective polyIntLiftOfPoly := by
  intro p q hpq
  have hX : polyIntLiftOfPoly p Polynomial.X = polyIntLiftOfPoly q Polynomial.X :=
    congrArg (fun g ↦ g Polynomial.X) hpq
  rw [polyIntLiftOfPoly_X, polyIntLiftOfPoly_X] at hX
  simpa using congrArg TrivSqZeroExt.snd hX

/-- The infinitesimal lift fiber `polyIntBaseMap.InfinitesimalLift polyIntAugIdeal` over `ℤ[X]` is
infinite. -/
instance infinite_polyIntBaseMap :
    Infinite (polyIntBaseMap.InfinitesimalLift polyIntAugIdeal) :=
  Infinite.of_injective polyIntLiftOfPoly polyIntLiftOfPoly_injective

/-- In particular, `polyIntBaseMap.InfinitesimalLift polyIntAugIdeal` is nontrivial (contains
distinct lifts, e.g. `X ↦ X` and `X ↦ X + ε`). -/
instance nontrivial_polyIntBaseMap :
    Nontrivial (polyIntBaseMap.InfinitesimalLift polyIntAugIdeal) :=
  inferInstance

end AlgHom.InfinitesimalLift

end
