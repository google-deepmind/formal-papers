module

public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import PaperLib.Algebra.HopfAlgebra.HopfModule
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode
import PaperLib.RingTheory.KrullSchmidt.PowerCancellation
import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.Algebra.HopfAlgebra.Frobenius
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Length

/-!
# Linear Monoidal Module Categories, Characters, Hopf Tensor Isomorphisms, and Power Cancellation

This module develops the `R`-linear monoidal category `Bialgebra.FDModCat R H` of finite-`R`-module
left modules over an `R`-algebra, bialgebra, or Hopf algebra `H`, scalar restriction functors and
monoidal equivalences (`comapAlgHom`, `comapBialgEquiv`), trace characters (`character`), the left
regular object (`regular`), Hopf-module tensor isomorphisms (`HopfAlgebra.regularTensorIsoPiConst`,
`HopfAlgebra.tensorRegularIsoPiConst`), and finite-length Krull–Schmidt power cancellation.

## Main declarations
- `Bialgebra.FDModCat`, `Bialgebra.FDModCat.Hom`, `Bialgebra.FDModCat.isoEquivLinearEquiv`,
  `Bialgebra.FDModCat.piObj`, `Bialgebra.FDModCat.piConst`, `Bialgebra.FDModCat.mapPiObjIso`,
  `Bialgebra.FDModCat.mapPiConstIso`, `Bialgebra.FDModCat.instMonoidalCategory`,
  `Bialgebra.FDModCat.comapAlgHom`, `Bialgebra.FDModCat.comapBialgEquiv`,
  `Bialgebra.FDModCat.character`, `Bialgebra.FDModCat.regular`,
  `Bialgebra.FDModCat.regularHomEquiv`, `Bialgebra.FDModCat.regularEndMulEquiv`,
  `HopfAlgebra.regularTensorIsoPiConst`, `HopfAlgebra.tensorRegularIsoPiConst`,
  `Bialgebra.FDModCat.nonempty_iso_of_piConst_iso`.

## Formalization notes
None.

## References

* Zhihua Wang, Gongxiang Liu, Libin Li, *Invariants from the Sweedler power maps on integrals*,
  arXiv:2201.10710 (2022) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct Coalgebra BigOperators
universe u v u' v' w w'

namespace Bialgebra

local instance instIsScalarTowerULiftBialg {R₀ : Type*} {H₀ : Type*} {M₀ : Type*} [SMul R₀ H₀]
    [SMul H₀ M₀] [SMul R₀ M₀] [IsScalarTower R₀ H₀ M₀] : IsScalarTower R₀ H₀ (ULift.{w'} M₀) :=
  ⟨fun r h x ↦ ULift.ext (smul_assoc r h x.down)⟩

local instance instModuleFiniteULiftBialg {R₀ : Type*} {M₀ : Type*} [Semiring R₀]
    [AddCommMonoid M₀] [Module R₀ M₀] [Module.Finite R₀ M₀] : Module.Finite R₀ (ULift.{w'} M₀) :=
  Module.Finite.of_surjective (ULift.moduleEquiv : ULift.{w'} M₀ ≃ₗ[R₀] M₀).symm.toLinearMap
    (ULift.moduleEquiv : ULift.{w'} M₀ ≃ₗ[R₀] M₀).symm.surjective

/-! ### 1. Category `Bialgebra.FDModCat` of Finite Left Modules -/

/-- Category of left `H`-modules that are finitely generated over `R` (`IsScalarTower R H`). -/
structure FDModCat (R : Type u) (H : Type v) [CommRing R] [Ring H] [Algebra R H] where
  /-- Underlying `Type (max u v)` carrier. -/ carrier : Type (max u v)
  /-- Additive group structure on `carrier`. -/ [isAddCommGroup : AddCommGroup carrier]
  /-- Base `R`-module structure on `carrier`. -/ [isModuleR : Module R carrier]
  /-- Module-finiteness of `carrier` over `R`. -/ [isFiniteR : Module.Finite R carrier]
  /-- Left `H`-module structure on `carrier`. -/ [isModuleH : Module H carrier]
  /-- Scalar-tower compatibility on `carrier`. -/ [isScalarTower : IsScalarTower R H carrier]
attribute [instance] FDModCat.isAddCommGroup FDModCat.isModuleR FDModCat.isFiniteR
  FDModCat.isModuleH FDModCat.isScalarTower

namespace FDModCat
section CategoryAndLinear
variable {R : Type u} {H : Type v} [CommRing R] [Ring H] [Algebra R H]

/-- Coercion from an object of `Bialgebra.FDModCat R H` to its underlying carrier type. -/
instance instCoeSort : CoeSort (FDModCat R H) (Type (max u v)) := ⟨FDModCat.carrier⟩
attribute [coe] FDModCat.carrier
variable (R H) in
/-- Bundles a finite `R`-module equipped with a compatible left `H`-action into `FDModCat R H`. -/
@[expose] def of (X : Type (max u v)) [AddCommGroup X] [Module R X] [Module.Finite R X]
    [Module H X] [IsScalarTower R H X] : FDModCat R H := ⟨X⟩

@[simp] theorem of_coe (V : FDModCat R H) : of R H V = V := rfl

/-- Wrapped `H`-linear morphism between objects of `Bialgebra.FDModCat R H`. -/
@[ext] structure Hom (V W : FDModCat R H) where
  /-- Underlying `H`-linear map `V →ₗ[H] W`. -/ hom : V →ₗ[H] W

/-- Large category structure on `Bialgebra.FDModCat R H`. -/
instance instCategory : LargeCategory (FDModCat R H) where
  Hom := Hom; id _ := ⟨LinearMap.id⟩; comp f g := ⟨g.hom.comp f.hom⟩

/-- Wraps an `H`-linear map `V →ₗ[H] W` as a morphism `V ⟶ W` in `FDModCat R H`. -/
@[expose] def ofHom {V W : FDModCat R H} (f : V →ₗ[H] W) : V ⟶ W := ⟨f⟩

/-- Extensionality of morphisms in `FDModCat R H` via their underlying `H`-linear maps. -/
@[ext] theorem hom_ext {V W : FDModCat R H} {f g : V ⟶ W} (h : f.hom = g.hom) : f = g := Hom.ext h

/-- Pointwise extensionality of morphisms in `FDModCat R H`. -/
theorem hom_ext' {V W : FDModCat R H} {f g : V ⟶ W} (h : ∀ v : V, f.hom v = g.hom v) : f = g :=
  hom_ext (LinearMap.ext h)

@[simp, grind =] theorem hom_id (V : FDModCat R H) : (𝟙 V : V ⟶ V).hom = LinearMap.id := rfl

@[simp, grind =] theorem hom_comp {U V W : FDModCat R H} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp, grind =] theorem hom_ofHom {V W : FDModCat R H} (f : V →ₗ[H] W) : (ofHom f).hom = f := rfl

@[simp, grind =] theorem ofHom_hom {V W : FDModCat R H} (f : V ⟶ W) : ofHom f.hom = f := rfl

/-- Injectivity of `Hom.hom : (V ⟶ W) → (V →ₗ[H] W)`. -/
theorem hom_injective {V W : FDModCat R H} :
    Function.Injective (Hom.hom : (V ⟶ W) → (V →ₗ[H] W)) := fun _ _ h ↦ hom_ext h

/-- Zero morphism in `FDModCat R H`. -/
instance instZeroHom {V W : FDModCat R H} : Zero (V ⟶ W) := ⟨⟨0⟩⟩

/-- Addition of morphisms in `FDModCat R H`. -/
instance instAddHom {V W : FDModCat R H} : Add (V ⟶ W) := ⟨fun f g ↦ ⟨f.hom + g.hom⟩⟩

/-- Negation of morphisms in `FDModCat R H`. -/
instance instNegHom {V W : FDModCat R H} : Neg (V ⟶ W) := ⟨fun f ↦ ⟨-f.hom⟩⟩

/-- Subtraction of morphisms in `FDModCat R H`. -/
instance instSubHom {V W : FDModCat R H} : Sub (V ⟶ W) := ⟨fun f g ↦ ⟨f.hom - g.hom⟩⟩

/-- Natural scalar multiplication on morphisms in `FDModCat R H`. -/
instance instNSMulHom {V W : FDModCat R H} : SMul ℕ (V ⟶ W) := ⟨fun n f ↦ ⟨n • f.hom⟩⟩

/-- Integer scalar multiplication on morphisms in `FDModCat R H`. -/
instance instZSMulHom {V W : FDModCat R H} : SMul ℤ (V ⟶ W) := ⟨fun z f ↦ ⟨z • f.hom⟩⟩

@[simp, grind =] theorem hom_zero {V W : FDModCat R H} : (0 : V ⟶ W).hom = 0 := rfl

@[simp, grind =] theorem hom_add {V W : FDModCat R H} (f g : V ⟶ W) :
    (f + g).hom = f.hom + g.hom := rfl

@[simp, grind =] theorem hom_neg {V W : FDModCat R H} (f : V ⟶ W) : (-f).hom = -f.hom := rfl

@[simp, grind =] theorem hom_sub {V W : FDModCat R H} (f g : V ⟶ W) :
    (f - g).hom = f.hom - g.hom := rfl

@[simp, grind =] theorem hom_nsmul {V W : FDModCat R H} (n : ℕ) (f : V ⟶ W) :
    (n • f).hom = n • f.hom := rfl

@[simp, grind =] theorem hom_zsmul {V W : FDModCat R H} (z : ℤ) (f : V ⟶ W) :
    (z • f).hom = z • f.hom := rfl

/-- Additive commutative group structure on `V ⟶ W` in `FDModCat R H`. -/
instance instAddCommGroupHom {V W : FDModCat R H} : AddCommGroup (V ⟶ W) :=
  hom_injective.addCommGroup Hom.hom rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem hom_sum {ι : Type*} {V W : FDModCat R H} (s : Finset ι) (f : ι → (V ⟶ W)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  map_sum (⟨⟨Hom.hom, rfl⟩, fun _ _ ↦ rfl⟩ : (V ⟶ W) →+ (V →ₗ[H] W)) f s

/-- Base `R`-scalar multiplication on morphisms in `FDModCat R H`. -/
instance instSMulHom {V W : FDModCat R H} : SMul R (V ⟶ W) where
  smul r f := ⟨{ toFun := fun v ↦ r • f.hom v, map_add' := fun x y ↦ by rw [map_add, smul_add]
                 map_smul' := fun h x ↦ by
                   rw [map_smul, ← IsScalarTower.algebraMap_smul H r, ← mul_smul,
                     Algebra.commutes, mul_smul, IsScalarTower.algebraMap_smul]; rfl }⟩

@[simp, grind =] theorem hom_smul_apply {V W : FDModCat R H} (r : R) (f : V ⟶ W) (v : V) :
    (r • f).hom v = r • f.hom v := rfl

/-- `R`-module structure on morphism spaces `V ⟶ W` in `FDModCat R H`. -/
instance instModuleHom {V W : FDModCat R H} : Module R (V ⟶ W) where
  one_smul f := hom_ext' fun v ↦ one_smul R (f.hom v)
  mul_smul r s f := hom_ext' fun v ↦ mul_smul r s (f.hom v)
  smul_zero r := hom_ext' fun _ ↦ smul_zero r
  smul_add r f g := hom_ext' fun v ↦ smul_add r (f.hom v) (g.hom v)
  add_smul r s f := hom_ext' fun v ↦ add_smul r s (f.hom v)
  zero_smul f := hom_ext' fun v ↦ zero_smul R (f.hom v)

/-- Preadditive category structure on `Bialgebra.FDModCat R H`. -/
instance instPreadditive : Preadditive (FDModCat R H) where
  add_comp _ _ _ f f' g := hom_ext' fun v ↦ map_add g.hom (f.hom v) (f'.hom v)
  comp_add _ _ _ _ _ _ := rfl

/-- `R`-linear category structure on `Bialgebra.FDModCat R H`. -/
instance instLinear : CategoryTheory.Linear R (FDModCat R H) where
  smul_comp _ _ _ r f g := hom_ext' fun v ↦ by
    change g.hom (r • f.hom v) = r • g.hom (f.hom v)
    rw [← IsScalarTower.algebraMap_smul H r, g.hom.map_smul, IsScalarTower.algebraMap_smul]
  comp_smul _ _ _ _ _ _ := rfl

variable (R H) in
/-- Explicit zero object `PUnit` in `Bialgebra.FDModCat R H`. -/
@[expose] def zeroObj : FDModCat R H := of R H PUnit.{max u v + 1}

/-- Subsingleton instance on `FDModCat.zeroObj R H`. -/
instance instSubsingletonZeroObj : Subsingleton (zeroObj R H) :=
  inferInstanceAs (Subsingleton PUnit.{max u v + 1})

/-- Every subsingleton object in `FDModCat R H` is a categorical zero object. -/
theorem isZero_of_subsingleton (V : FDModCat R H) [Subsingleton V] : IsZero V where
  unique_to _ := ⟨{ toInhabited := ⟨0⟩, uniq := fun f ↦ hom_ext' fun v ↦
    (congrArg f.hom (Subsingleton.elim v 0)).trans (map_zero f.hom) }⟩
  unique_from _ := ⟨{ toInhabited := ⟨0⟩, uniq := fun _ ↦ hom_ext' fun _ ↦ Subsingleton.elim _ _ }⟩

/-- An object of `FDModCat R H` is a zero object iff its underlying carrier is a subsingleton. -/
theorem isZero_iff_subsingleton (V : FDModCat R H) : IsZero V ↔ Subsingleton V :=
  ⟨fun h ↦ ⟨fun x y ↦ by
      have hid := (IsZero.iff_id_eq_zero V).mp h
      exact (by simpa using congrArg (fun f : V ⟶ V ↦ f.hom x) hid : x = 0).trans
        (by simpa using congrArg (fun f : V ⟶ V ↦ f.hom y) hid : y = 0).symm⟩,
   fun _ ↦ isZero_of_subsingleton V⟩

/-- `FDModCat R H` has a zero object. -/
instance instHasZeroObject : HasZeroObject (FDModCat R H) :=
  ⟨⟨zeroObj R H, isZero_of_subsingleton (zeroObj R H)⟩⟩

/-- Default `Inhabited` instance on `FDModCat R H` given by `zeroObj R H`. -/
instance instInhabited : Inhabited (FDModCat R H) := ⟨zeroObj R H⟩

/-- Constructs an isomorphism in `FDModCat R H` from an `H`-linear equivalence `V ≃ₗ[H] W`. -/
@[expose] def isoOfLinearEquiv {V W : FDModCat R H} (e : V ≃ₗ[H] W) : V ≅ W :=
  ⟨ofHom e.toLinearMap, ofHom e.symm.toLinearMap,
   hom_ext' e.symm_apply_apply, hom_ext' e.apply_symm_apply⟩

@[simp, grind =] theorem isoOfLinearEquiv_hom {V W : FDModCat R H} (e : V ≃ₗ[H] W) :
    (isoOfLinearEquiv e).hom = ofHom e.toLinearMap := rfl

@[simp, grind =] theorem isoOfLinearEquiv_inv {V W : FDModCat R H} (e : V ≃ₗ[H] W) :
    (isoOfLinearEquiv e).inv = ofHom e.symm.toLinearMap := rfl

/-- Equivalence `(V ≅ W) ≃ (V ≃ₗ[H] W)` between categorical isomorphisms and `H`-linear equivs. -/
@[expose] def isoEquivLinearEquiv {V W : FDModCat R H} : (V ≅ W) ≃ (V ≃ₗ[H] W) :=
  ⟨fun i ↦ LinearEquiv.ofLinearMap i.hom.hom i.inv.hom
      (by rw [← hom_comp, i.inv_hom_id, hom_id]) (by rw [← hom_comp, i.hom_inv_id, hom_id]),
   isoOfLinearEquiv, fun _ ↦ Iso.ext rfl, fun _ ↦ LinearEquiv.ext fun _ ↦ rfl⟩

@[simp, grind =] theorem isoEquivLinearEquiv_apply {V W : FDModCat R H} (i : V ≅ W) (v : V) :
    isoEquivLinearEquiv i v = i.hom.hom v := rfl

@[simp, grind =] theorem isoEquivLinearEquiv_symm_apply_apply {V W : FDModCat R H} (i : V ≅ W)
    (w : W) : (isoEquivLinearEquiv i).symm w = i.inv.hom w := rfl

/-- Underlying `R`-linear equivalence `V ≃ₗ[R] W` extracted from `i : V ≅ W` in `FDModCat R H`. -/
@[expose] def rLinearEquivOfIso {V W : FDModCat R H} (i : V ≅ W) : V ≃ₗ[R] W :=
  (isoEquivLinearEquiv i).restrictScalars R

@[simp, grind =] theorem rLinearEquivOfIso_apply {V W : FDModCat R H} (i : V ≅ W) (v : V) :
    rLinearEquivOfIso i v = i.hom.hom v := rfl

@[simp, grind =] theorem rLinearEquivOfIso_symm_apply {V W : FDModCat R H} (i : V ≅ W) (w : W) :
    (rLinearEquivOfIso i).symm w = i.inv.hom w := rfl

/-- Finite direct product `∀ i : Fin n, X i` as an object of `FDModCat R H`. -/
@[expose] def piObj {n : ℕ} (X : Fin n → FDModCat R H) : FDModCat R H := of R H (∀ i : Fin n, X i)

/-- Coordinate projection `piObj X ⟶ X i` at `i : Fin n`. -/
@[expose] def piProj {n : ℕ} (X : Fin n → FDModCat R H) (i : Fin n) : piObj X ⟶ X i :=
  ofHom (LinearMap.proj i)

/-- Coordinate inclusion `X i ⟶ piObj X` at `i : Fin n`. -/
@[expose] def piSingle {n : ℕ} (X : Fin n → FDModCat R H) (i : Fin n) : X i ⟶ piObj X :=
  ofHom (LinearMap.single H (fun j ↦ (X j : Type (max u v))) i)

@[simp, grind =] theorem piProj_hom_apply {n : ℕ} (X : Fin n → FDModCat R H) (i : Fin n)
    (f : piObj X) : (piProj X i).hom f = f i := rfl

@[simp] theorem piSingle_comp_piProj_same {n : ℕ} (X : Fin n → FDModCat R H) (i : Fin n) :
    piSingle X i ≫ piProj X i = 𝟙 (X i) :=
  hom_ext' fun x ↦ Pi.single_eq_same (M := fun j ↦ (X j : Type (max u v))) i x

theorem piSingle_comp_piProj_of_ne {n : ℕ} (X : Fin n → FDModCat R H) {i j : Fin n} (hij : i ≠ j) :
    piSingle X i ≫ piProj X j = 0 :=
  hom_ext' fun x ↦ Pi.single_eq_of_ne (M := fun k ↦ (X k : Type (max u v))) (Ne.symm hij) x

/-- Partition of the identity on `FDModCat.piObj X` into orthogonal projections. -/
theorem sum_piProj_comp_piSingle {n : ℕ} (X : Fin n → FDModCat R H) :
    ∑ i : Fin n, piProj X i ≫ piSingle X i = 𝟙 (piObj X) := by
  refine hom_ext' fun f ↦ funext fun j ↦ ?_
  let ev : (piObj X →ₗ[H] piObj X) →+ X j := ⟨⟨fun φ ↦ φ f j, rfl⟩, fun _ _ ↦ rfl⟩
  rw [hom_sum, show (∑ i, (piProj X i ≫ piSingle X i).hom) f j =
      ∑ i, ev (piProj X i ≫ piSingle X i).hom from map_sum ev _ _, Finset.sum_eq_single j]
  · exact Pi.single_eq_same (M := fun k ↦ (X k : Type (max u v))) j (f j)
  · intro i _ hij; exact Pi.single_eq_of_ne (M := fun k ↦ (X k : Type (max u v))) (Ne.symm hij) _
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Constant `n`-fold finite direct sum/product `Fin n → V` in `FDModCat R H`. -/
@[expose] def piConst (n : ℕ) (V : FDModCat R H) : FDModCat R H := piObj (fun _ : Fin n ↦ V)

/-- Every additive functor out of `FDModCat R H` into `FDModCat R' H'` preserves `piObj`. -/
def mapPiObjIso {R' : Type u'} {H' : Type v'} [CommRing R'] [Ring H'] [Algebra R' H']
    (F : FDModCat R H ⥤ FDModCat R' H') [F.Additive] {n : ℕ} (X : Fin n → FDModCat R H) :
    F.obj (piObj X) ≅ piObj (fun i ↦ F.obj (X i)) where
  hom := ∑ i : Fin n, F.map (piProj X i) ≫ piSingle (fun k ↦ F.obj (X k)) i
  inv := ∑ j : Fin n, piProj (fun k ↦ F.obj (X k)) j ≫ F.map (piSingle X j)
  hom_inv_id := by
    rw [Preadditive.sum_comp, Finset.sum_congr rfl fun i _ ↦ ?_, ← F.map_sum,
      sum_piProj_comp_piSingle, F.map_id]
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · simp only [Category.assoc]; rw [← Category.assoc (piSingle _ i), piSingle_comp_piProj_same,
        Category.id_comp, ← F.map_comp]
    · intro j _ hji; simp only [Category.assoc]; rw [← Category.assoc (piSingle _ i),
        piSingle_comp_piProj_of_ne _ hji.symm, Limits.zero_comp, Limits.comp_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  inv_hom_id := by
    rw [Preadditive.sum_comp, Finset.sum_congr rfl fun j _ ↦ ?_, sum_piProj_comp_piSingle]
    rw [Preadditive.comp_sum, Finset.sum_eq_single j]
    · simp only [Category.assoc]; rw [← Category.assoc (F.map (piSingle X j)), ← F.map_comp,
        piSingle_comp_piProj_same, F.map_id, Category.id_comp]
    · intro i _ hij; simp only [Category.assoc]; rw [← Category.assoc (F.map (piSingle X j)),
        ← F.map_comp, piSingle_comp_piProj_of_ne _ hij.symm, F.map_zero, Limits.zero_comp,
        Limits.comp_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Every additive functor between finite module categories preserves `FDModCat.piConst`. -/
def mapPiConstIso {R' : Type u'} {H' : Type v'} [CommRing R'] [Ring H'] [Algebra R' H']
    (F : FDModCat R H ⥤ FDModCat R' H') [F.Additive] (n : ℕ) (V : FDModCat R H) :
    F.obj (piConst n V) ≅ piConst n (F.obj V) := mapPiObjIso F (fun _ ↦ V)
end CategoryAndLinear

/-! ### 2. Monoidal Structure on `FDModCat R H` via `TauCeti.BialgebraModule` -/

section Monoidal
variable {R : Type u} {H : Type v} [CommRing R] [Ring H] [Bialgebra R H]

/-- Monoidal category data on `Bialgebra.FDModCat R H` via `TauCeti.BialgebraModule`. -/
noncomputable instance instMonoidalCategoryStruct : MonoidalCategoryStruct (FDModCat R H) where
  tensorObj V W := of R H (TauCeti.BialgebraModule.Tensor R H V W)
  whiskerLeft _ {_ _} g := ofHom (TauCeti.BialgebraModule.tensorMap R H LinearMap.id g.hom)
  whiskerRight {_ _} f _ := ofHom (TauCeti.BialgebraModule.tensorMap R H f.hom LinearMap.id)
  tensorHom f g := ofHom (TauCeti.BialgebraModule.tensorMap R H f.hom g.hom)
  tensorUnit := of R H (ULift.{v} (TauCeti.BialgebraModule.Trivial R H))
  associator U V W := isoOfLinearEquiv (TauCeti.BialgebraModule.assoc R H U V W)
  leftUnitor V := isoOfLinearEquiv ((TauCeti.BialgebraModule.tensorCongr R H
    (ULift.moduleEquiv : ULift.{v} (TauCeti.BialgebraModule.Trivial R H) ≃ₗ[H] _)
    (LinearEquiv.refl H V)).trans (TauCeti.BialgebraModule.lid R H V))
  rightUnitor V := isoOfLinearEquiv ((TauCeti.BialgebraModule.tensorCongr R H (LinearEquiv.refl H V)
    (ULift.moduleEquiv : ULift.{v} (TauCeti.BialgebraModule.Trivial R H) ≃ₗ[H] _)).trans
    (TauCeti.BialgebraModule.rid R H V))

/-- Underlying `R`-linear identification `↑(V ⊗ W) ≃ₗ[R] (V ⊗[R] W)`. -/
noncomputable def tensorRLinearEquiv (V W : FDModCat R H) : ↑(V ⊗ W) ≃ₗ[R] (V ⊗[R] W) :=
  TauCeti.BialgebraModule.tensorEquiv R H V W

/-- Pure tensor constructor in `↑(V ⊗ W)` for `V W : FDModCat R H`. -/
noncomputable def tmul {V W : FDModCat R H} (v : V) (w : W) : ↑(V ⊗ W) :=
  TauCeti.BialgebraModule.tmul R H v w

@[simp, grind =] theorem tensorRLinearEquiv_tmul {V W : FDModCat R H} (v : V) (w : W) :
    tensorRLinearEquiv V W (tmul v w) = v ⊗ₜ[R] w :=
  TauCeti.BialgebraModule.tensorEquiv_tmul R H v w

@[simp, grind =] theorem tensorRLinearEquiv_symm_tmul {V W : FDModCat R H} (v : V) (w : W) :
    (tensorRLinearEquiv V W).symm (v ⊗ₜ[R] w) = tmul v w :=
  TauCeti.BialgebraModule.tensorEquiv_symm_tmul R H v w

@[simp] theorem tensorRLinearEquiv_smul {V W : FDModCat R H} (h : H) (x : ↑(V ⊗ W)) :
    tensorRLinearEquiv V W (h • x) =
      TauCeti.BialgebraModule.tensorAction R H V W h (tensorRLinearEquiv V W x) :=
  TauCeti.BialgebraModule.tensorEquiv_smul R H V W h x

/-- Sweedler expansion of the `H`-action on a pure tensor `tmul v w` in `↑(V ⊗ W)`. -/
theorem smul_tmul_repr {V W : FDModCat R H} {h : H} {ι : Type*} (r : Coalgebra.Repr R h ι)
    (v : V) (w : W) : h • tmul v w = ∑ i ∈ r.index, tmul (r.left i • v) (r.right i • w) :=
  (tensorRLinearEquiv V W).injective <| by
    rw [tensorRLinearEquiv_smul, tensorRLinearEquiv_tmul,
      TauCeti.BialgebraModule.tensorAction_apply, ← r.eq, map_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Underlying `R`-linear identification `↑(𝟙_ (FDModCat R H)) ≃ₗ[R] R`. -/
noncomputable def unitRLinearEquiv : ↑(𝟙_ (FDModCat R H)) ≃ₗ[R] R :=
  (ULift.moduleEquiv : ULift.{v} (TauCeti.BialgebraModule.Trivial R H) ≃ₗ[R] _).trans
    (TauCeti.BialgebraModule.trivialEquiv R H)

@[simp, grind =] theorem unitRLinearEquiv_smul (h : H) (x : ↑(𝟙_ (FDModCat R H))) :
    unitRLinearEquiv (h • x) = Coalgebra.counit (R := R) h * unitRLinearEquiv x :=
  TauCeti.BialgebraModule.trivialEquiv_smul R H h x.down

@[simp, grind =] theorem tensorHom_tmul {V₁ W₁ V₂ W₂ : FDModCat R H} (f : V₁ ⟶ W₁) (g : V₂ ⟶ W₂)
    (v : V₁) (w : V₂) : (f ⊗ₘ g).hom (tmul v w) = tmul (f.hom v) (g.hom w) :=
  TauCeti.BialgebraModule.tensorMap_tmul R H f.hom g.hom v w

@[simp, grind =] theorem whiskerLeft_tmul (V : FDModCat R H) {W₁ W₂ : FDModCat R H} (g : W₁ ⟶ W₂)
    (v : V) (w : W₁) : (V ◁ g).hom (tmul v w) = tmul v (g.hom w) :=
  TauCeti.BialgebraModule.tensorMap_tmul R H LinearMap.id g.hom v w

@[simp, grind =] theorem whiskerRight_tmul {V₁ V₂ : FDModCat R H} (f : V₁ ⟶ V₂) (W : FDModCat R H)
    (v : V₁) (w : W) : (f ▷ W).hom (tmul v w) = tmul (f.hom v) w :=
  TauCeti.BialgebraModule.tensorMap_tmul R H f.hom LinearMap.id v w

@[simp, grind =] theorem associator_hom_tmul (U V W : FDModCat R H) (u : U) (v : V) (w : W) :
    (α_ U V W).hom.hom (tmul (tmul u v) w) = tmul u (tmul v w) :=
  TauCeti.BialgebraModule.assoc_tmul R H u v w

@[simp, grind =] theorem associator_inv_tmul (U V W : FDModCat R H) (u : U) (v : V) (w : W) :
    (α_ U V W).inv.hom (tmul u (tmul v w)) = tmul (tmul u v) w :=
  TauCeti.BialgebraModule.assoc_symm_tmul R H u v w

@[simp, grind =] theorem leftUnitor_hom_tmul (V : FDModCat R H) (r : ↑(𝟙_ (FDModCat R H))) (v : V) :
    (λ_ V).hom.hom (tmul r v) = unitRLinearEquiv r • v :=
  (congrArg (TauCeti.BialgebraModule.lid R H V) (TauCeti.BialgebraModule.tensorCongr_tmul R H
    (ULift.moduleEquiv : ULift.{v} (TauCeti.BialgebraModule.Trivial R H) ≃ₗ[H] _)
    (LinearEquiv.refl H V) r v)).trans (TauCeti.BialgebraModule.lid_tmul R H r.down v)

@[simp, grind =] theorem leftUnitor_inv_apply (V : FDModCat R H) (v : V) :
    (λ_ V).inv.hom v = tmul (unitRLinearEquiv.symm 1) v :=
  (isoEquivLinearEquiv (λ_ V)).injective <| by
    rw [isoEquivLinearEquiv_apply, isoEquivLinearEquiv_apply, leftUnitor_hom_tmul,
      LinearEquiv.apply_symm_apply, one_smul, ← LinearMap.comp_apply, ← hom_comp, Iso.inv_hom_id,
      hom_id, LinearMap.id_apply]

@[simp, grind =] theorem rightUnitor_hom_tmul (V : FDModCat R H) (v : V)
    (r : ↑(𝟙_ (FDModCat R H))) : (ρ_ V).hom.hom (tmul v r) = unitRLinearEquiv r • v :=
  (congrArg (TauCeti.BialgebraModule.rid R H V) (TauCeti.BialgebraModule.tensorCongr_tmul R H
    (LinearEquiv.refl H V)
    (ULift.moduleEquiv : ULift.{v} (TauCeti.BialgebraModule.Trivial R H) ≃ₗ[H] _) v r)).trans
    (TauCeti.BialgebraModule.rid_tmul R H v r.down)

@[simp, grind =] theorem rightUnitor_inv_apply (V : FDModCat R H) (v : V) :
    (ρ_ V).inv.hom v = tmul v (unitRLinearEquiv.symm 1) :=
  (isoEquivLinearEquiv (ρ_ V)).injective <| by
    rw [isoEquivLinearEquiv_apply, isoEquivLinearEquiv_apply, rightUnitor_hom_tmul,
      LinearEquiv.apply_symm_apply, one_smul, ← LinearMap.comp_apply, ← hom_comp, Iso.inv_hom_id,
      hom_id, LinearMap.id_apply]

/-- Pure-tensor extensionality for morphisms out of `V ⊗ W` in `FDModCat R H`. -/
theorem hom_tensor_ext {V W Z : FDModCat R H} {f g : V ⊗ W ⟶ Z}
    (h : ∀ (v : V) (w : W), f.hom (tmul v w) = g.hom (tmul v w)) : f = g :=
  hom_ext <| TauCeti.BialgebraModule.Tensor.ext h

/-- Pure-tensor extensionality for morphisms out of `(U ⊗ V) ⊗ W` in `FDModCat R H`. -/
theorem hom_tensor_ext₂ {U V W Z : FDModCat R H} {f g : (U ⊗ V) ⊗ W ⟶ Z}
    (h : ∀ (u : U) (v : V) (w : W), f.hom (tmul (tmul u v) w) = g.hom (tmul (tmul u v) w)) :
    f = g :=
  hom_ext <| TauCeti.BialgebraModule.Tensor.ext
    fun (uv : TauCeti.BialgebraModule.Tensor R H U V) (w : W) ↦
      TauCeti.BialgebraModule.Tensor.inductionOn uv (fun u v ↦ h u v w) fun a b ha hb ↦ by
        have h1 := TauCeti.BialgebraModule.add_tmul R H a b w
        exact (congrArg f.hom h1).trans (((map_add f.hom _ _).trans
          (congrArg₂ (· + ·) ha hb)).trans ((map_add g.hom _ _).symm.trans
            (congrArg g.hom h1.symm)))

/-- Monoidal category structure on `Bialgebra.FDModCat R H`. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (FDModCat R H) where
  tensorHom_def f g := hom_ext <| by
    change TauCeti.BialgebraModule.tensorMap R H f.hom g.hom =
      (TauCeti.BialgebraModule.tensorMap R H LinearMap.id g.hom).comp
        (TauCeti.BialgebraModule.tensorMap R H f.hom LinearMap.id)
    rw [← TauCeti.BialgebraModule.tensorMap_comp, LinearMap.id_comp, LinearMap.comp_id]
  id_tensorHom_id _ _ := hom_ext (TauCeti.BialgebraModule.tensorMap_id R H _ _)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    hom_ext (TauCeti.BialgebraModule.tensorMap_comp R H f₁.hom g₁.hom f₂.hom g₂.hom).symm
  whiskerLeft_id _ _ := hom_ext (TauCeti.BialgebraModule.tensorMap_id R H _ _)
  id_whiskerRight _ _ := hom_ext (TauCeti.BialgebraModule.tensorMap_id R H _ _)
  associator_naturality f₁ f₂ f₃ :=
    hom_ext (TauCeti.BialgebraModule.tensorMap_tensorMap_comp_assoc R H f₁.hom f₂.hom f₃.hom).symm
  leftUnitor_naturality f := hom_ext <| TauCeti.BialgebraModule.Tensor.ext fun r x ↦ by
    change (𝟙_ (FDModCat R H) ◁ f ≫ (λ_ _).hom).hom (tmul r x) = ((λ_ _).hom ≫ f).hom (tmul r x)
    simp only [hom_comp, LinearMap.comp_apply, whiskerLeft_tmul, leftUnitor_hom_tmul]
    rw [← IsScalarTower.algebraMap_smul H (unitRLinearEquiv r), ← f.hom.map_smul,
      IsScalarTower.algebraMap_smul]
  rightUnitor_naturality f := hom_ext <| TauCeti.BialgebraModule.Tensor.ext fun x r ↦ by
    change (f ▷ 𝟙_ (FDModCat R H) ≫ (ρ_ _).hom).hom (tmul x r) = ((ρ_ _).hom ≫ f).hom (tmul x r)
    simp only [hom_comp, LinearMap.comp_apply, whiskerRight_tmul, rightUnitor_hom_tmul]
    rw [← IsScalarTower.algebraMap_smul H (unitRLinearEquiv r), ← f.hom.map_smul,
      IsScalarTower.algebraMap_smul]
  pentagon _ _ _ _ := hom_ext <| LinearMap.ext fun t ↦
    (TauCeti.BialgebraModule.assoc_pentagon_apply R H t).symm
  triangle X Y := hom_tensor_ext₂ fun x r y ↦ by
    simp only [hom_comp, LinearMap.comp_apply, associator_hom_tmul, whiskerLeft_tmul,
      leftUnitor_hom_tmul, whiskerRight_tmul, rightUnitor_hom_tmul]
    change TauCeti.BialgebraModule.tmul R H x (unitRLinearEquiv r • y) =
      TauCeti.BialgebraModule.tmul R H (unitRLinearEquiv r • x) y
    rw [TauCeti.BialgebraModule.tmul_smul, TauCeti.BialgebraModule.smul_tmul']

/-- Preadditive monoidal structure on `FDModCat R H`. -/
instance instMonoidalPreadditive : MonoidalPreadditive (FDModCat R H) where
  whiskerLeft_zero := hom_ext (TauCeti.BialgebraModule.tensorMap_zero_right R H _)
  zero_whiskerRight := hom_ext (TauCeti.BialgebraModule.tensorMap_zero_left R H _)
  whiskerLeft_add f g := hom_ext (TauCeti.BialgebraModule.tensorMap_add_right R H _ f.hom g.hom)
  add_whiskerRight f g := hom_ext (TauCeti.BialgebraModule.tensorMap_add_left R H f.hom g.hom _)

/-- `R`-linear monoidal structure on `FDModCat R H`. -/
instance instMonoidalLinear : MonoidalLinear R (FDModCat R H) where
  whiskerLeft_smul X {_ _} r f := hom_ext <| TauCeti.BialgebraModule.Tensor.ext fun x y ↦ by
    change (X ◁ (r • f)).hom (tmul x y) = (r • (X ◁ f)).hom (tmul x y)
    rw [whiskerLeft_tmul, hom_smul_apply, hom_smul_apply, whiskerLeft_tmul]
    exact TauCeti.BialgebraModule.tmul_smul R H r x (f.hom y)
  smul_whiskerRight r {_ _} f X := hom_ext <| TauCeti.BialgebraModule.Tensor.ext fun y x ↦ by
    change ((r • f) ▷ X).hom (tmul y x) = (r • (f ▷ X)).hom (tmul y x)
    rw [whiskerRight_tmul, hom_smul_apply, hom_smul_apply, whiskerRight_tmul]
    exact (TauCeti.BialgebraModule.smul_tmul' R H r (f.hom y) x).symm
end Monoidal
end FDModCat

/-! ### 3. Scalar Restriction (`comapAlgHom` / `comapBialgEquiv`) and Module Characters -/

/-- Wrapper equipping `M` with the restricted `H'`-module structure along `f : H' →ₐ[R] H`. -/
@[ext] structure Comap {R : Type u} {H H' : Type v} [CommRing R] [Ring H] [Algebra R H]
    [Ring H'] [Algebra R H'] (f : H' →ₐ[R] H) (M : Type (max u v)) where
  /-- Wraps an element of `M` into `Comap f M`. -/ mk ::
  /-- Underlying element of `M`. -/ val : M

namespace Comap
variable {R : Type u} {H H' : Type v} [CommRing R] [Ring H] [Algebra R H]
  [Ring H'] [Algebra R H'] (f : H' →ₐ[R] H) (M : Type (max u v))
/-- Injectivity of `Comap.val`. -/
theorem val_injective : Function.Injective (val (f := f) (M := M)) := fun _ _ h ↦ Comap.ext h

/-- Zero element of `Comap f M`. -/ instance instZero [Zero M] : Zero (Comap f M) := ⟨⟨0⟩⟩

/-- Addition on `Comap f M`. -/
instance instAdd [Add M] : Add (Comap f M) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `Comap f M`. -/ instance instNeg [Neg M] : Neg (Comap f M) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `Comap f M`. -/
instance instSub [Sub M] : Sub (Comap f M) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Natural scalar action on `Comap f M`. -/
instance instNSMul [AddCommGroup M] : SMul ℕ (Comap f M) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

/-- Integer scalar action on `Comap f M`. -/
instance instZSMul [AddCommGroup M] : SMul ℤ (Comap f M) := ⟨fun z x ↦ ⟨z • x.val⟩⟩

@[simp] theorem val_zero [Zero M] : (0 : Comap f M).val = 0 := rfl

@[simp] theorem val_add [Add M] (x y : Comap f M) : (x + y).val = x.val + y.val := rfl

/-- Additive group structure on `Comap f M` inherited from `M`. -/
instance instAddCommGroup [AddCommGroup M] : AddCommGroup (Comap f M) :=
  (val_injective f M).addCommGroup val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Base `R`-scalar multiplication on `Comap f M`. -/
instance instSMulR [AddCommGroup M] [Module R M] : SMul R (Comap f M) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

@[simp] theorem val_smul_base [AddCommGroup M] [Module R M] (r : R) (x : Comap f M) :
    (r • x).val = r • x.val := rfl

/-- Base `R`-module structure on `Comap f M`. -/
instance instModuleR [AddCommGroup M] [Module R M] : Module R (Comap f M) :=
  (val_injective f M).module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

/-- Underlying `R`-linear equivalence `Comap f M ≃ₗ[R] M`. -/
@[expose] def rLinearEquiv [AddCommGroup M] [Module R M] : Comap f M ≃ₗ[R] M :=
  ⟨⟨⟨val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Module-finiteness of `Comap f M` over `R`. -/
instance instFiniteR [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Finite R (Comap f M) :=
  Module.Finite.of_surjective (rLinearEquiv f M).symm.toLinearMap
    (rLinearEquiv f M).symm.surjective

/-- Restricted left `H'`-scalar action on `Comap f M`. -/
instance instSMulH' [AddCommGroup M] [Module H M] : SMul H' (Comap f M) :=
    ⟨fun h' x ↦ ⟨f h' • x.val⟩⟩

@[simp] theorem val_smul [AddCommGroup M] [Module H M] (h' : H') (x : Comap f M) :
    (h' • x).val = f h' • x.val := rfl

/-- Restricted left `H'`-module structure on `Comap f M` via `h' • ⟨x⟩ = ⟨f h' • x⟩`. -/
instance instModuleH' [AddCommGroup M] [Module H M] : Module H' (Comap f M) where
  one_smul _ := Comap.ext (by simp); mul_smul _ _ _ := Comap.ext (by simp [mul_smul])
  smul_zero _ := Comap.ext (by simp); smul_add _ _ _ := Comap.ext (by simp [smul_add])
  add_smul _ _ _ := Comap.ext (by simp [add_smul]); zero_smul _ := Comap.ext (by simp)

/-- Scalar-tower compatibility between `R` and `H'` on `Comap f M`. -/
instance instIsScalarTower [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M] :
    IsScalarTower R H' (Comap f M) := ⟨fun _ _ _ ↦ Comap.ext <| by simp [smul_assoc]⟩
end Comap

namespace FDModCat
section AlgebraRestriction
variable {R : Type u} {H H' : Type v} [CommRing R] [Ring H] [Algebra R H] [Ring H'] [Algebra R H']

/-- Scalar-restriction functor `FDModCat R H ⥤ FDModCat R H'` along `f : H' →ₐ[R] H`. -/
@[expose] def comapAlgHom (f : H' →ₐ[R] H) : FDModCat R H ⥤ FDModCat R H' where
  obj V := of R H' (Comap f V)
  map φ := ofHom ⟨⟨fun x ↦ ⟨φ.hom x.val⟩, fun x y ↦ Comap.ext (map_add φ.hom x.val y.val)⟩,
    fun h' x ↦ Comap.ext (φ.hom.map_smul (f h') x.val)⟩

@[simp] private theorem comapAlgHom_map_hom_val (f : H' →ₐ[R] H) {X Y : FDModCat R H} (g : X ⟶ Y)
    (x : ↑((comapAlgHom f).obj X)) : (((comapAlgHom f).map g).hom x).val = g.hom x.val := rfl

/-- Underlying `R`-linear identification `↑((comapAlgHom f).obj V) ≃ₗ[R] V`. -/
@[expose] def comapObjRLinearEquiv (f : H' →ₐ[R] H) (V : FDModCat R H) :
    ↑((comapAlgHom f).obj V) ≃ₗ[R] V := Comap.rLinearEquiv f V

@[simp, grind =] theorem comapObjRLinearEquiv_smul (f : H' →ₐ[R] H) (V : FDModCat R H) (a' : H')
    (x : ↑((comapAlgHom f).obj V)) :
    comapObjRLinearEquiv f V (a' • x) = f a' • comapObjRLinearEquiv f V x := rfl

/-- `(comapAlgHom f)` is an additive functor. -/
instance instAdditiveComapAlgHom (f : H' →ₐ[R] H) : (comapAlgHom f).Additive :=
  ⟨fun {_ _ _ _} ↦ hom_ext' fun _ ↦ rfl⟩

/-- `(comapAlgHom f)` is an `R`-linear functor. -/
instance instLinearComapAlgHom (f : H' →ₐ[R] H) : (comapAlgHom f).Linear R :=
  ⟨fun {_ _} _ _ ↦ hom_ext' fun _ ↦ Comap.ext rfl⟩

/-- Categorical equivalence `FDModCat R H ≌ FDModCat R H'` induced by `e : H' ≃ₐ[R] H`. -/
@[expose] def comapAlgEquiv (e : H' ≃ₐ[R] H) : FDModCat R H ≌ FDModCat R H' where
  functor := comapAlgHom e.toAlgHom
  inverse := comapAlgHom e.symm.toAlgHom
  unitIso := NatIso.ofComponents
    (fun _ ↦ isoOfLinearEquiv ⟨⟨⟨fun v ↦ ⟨⟨v⟩⟩, fun _ _ ↦ rfl⟩,
      fun h v ↦ Comap.ext <| Comap.ext <| by change h • v = e (e.symm h) • v; simp⟩,
      fun x ↦ x.val.val, fun _ ↦ rfl, fun _ ↦ rfl⟩) (fun _ ↦ hom_ext' fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun _ ↦ isoOfLinearEquiv ⟨⟨⟨fun x ↦ x.val.val, fun _ _ ↦ rfl⟩,
      fun h' x ↦ by change e.symm (e h') • x.val.val = h' • x.val.val; simp⟩,
      fun w ↦ ⟨⟨w⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩) (fun _ ↦ hom_ext' fun _ ↦ rfl)
  functor_unitIso_comp _ := hom_ext' fun _ ↦ rfl

@[simp] theorem comapAlgEquiv_functor (e : H' ≃ₐ[R] H) :
    (comapAlgEquiv e).functor = comapAlgHom e.toAlgHom := rfl

@[simp] theorem comapAlgEquiv_inverse (e : H' ≃ₐ[R] H) :
    (comapAlgEquiv e).inverse = comapAlgHom e.symm.toAlgHom := rfl
end AlgebraRestriction

section BialgebraRestriction
variable {R : Type u} {H H' : Type v} [CommRing R] [Ring H] [Bialgebra R H]
  [Ring H'] [Bialgebra R H']

private noncomputable def comapUnitLinearEquiv (f : H' →ₐc[R] H) :
    ↑(𝟙_ (FDModCat R H')) ≃ₗ[H'] ↑((comapAlgHom (f : H' →ₐ[R] H)).obj (𝟙_ (FDModCat R H))) :=
  let fA : H' →ₐ[R] H := f
  let eR : ↑(𝟙_ (FDModCat R H')) ≃ₗ[R] ↑((comapAlgHom fA).obj (𝟙_ (FDModCat R H))) :=
    unitRLinearEquiv.trans (unitRLinearEquiv.symm.trans (Comap.rLinearEquiv fA _).symm)
  { __ := eR
    map_smul' := fun h' r ↦ (Comap.rLinearEquiv fA _).injective <| unitRLinearEquiv.injective <| by
      change unitRLinearEquiv (eR (h' • r)).val = unitRLinearEquiv (f h' • (eR r).val)
      have heR : ∀ x, unitRLinearEquiv (eR x).val = unitRLinearEquiv x := fun x ↦
        LinearEquiv.apply_symm_apply unitRLinearEquiv (unitRLinearEquiv x)
      rw [heR, unitRLinearEquiv_smul, unitRLinearEquiv_smul, heR,
        CoalgHomClass.counit_comp_apply f h'] }

@[simp] private theorem unitRLinearEquiv_val_comapUnitLinearEquiv (f : H' →ₐc[R] H)
    (r : ↑(𝟙_ (FDModCat R H'))) :
    unitRLinearEquiv (comapUnitLinearEquiv f r).val = unitRLinearEquiv r :=
  LinearEquiv.apply_symm_apply unitRLinearEquiv (unitRLinearEquiv r)

private noncomputable def comapTensorLinearEquiv (f : H' →ₐc[R] H) (X Y : FDModCat R H) :
    ↑(((comapAlgHom (f : H' →ₐ[R] H)).obj X ⊗
        (comapAlgHom (f : H' →ₐ[R] H)).obj Y : FDModCat R H')) ≃ₗ[H']
      ↑((comapAlgHom (f : H' →ₐ[R] H)).obj (X ⊗ Y : FDModCat R H)) :=
  let fA : H' →ₐ[R] H := f
  let eT := TauCeti.BialgebraModule.tensorEquiv R H X Y
  let eT' := TauCeti.BialgebraModule.tensorEquiv R H' (Comap fA X) (Comap fA Y)
  let cgr := _root_.TensorProduct.congr (Comap.rLinearEquiv fA X) (Comap.rLinearEquiv fA Y)
  let eR := eT'.trans (cgr.trans (eT.symm.trans (Comap.rLinearEquiv fA _).symm))
  have heR : ∀ w, eT ((Comap.rLinearEquiv fA _) (eR w)) = cgr (eT' w) :=
    fun _ ↦ eT.apply_symm_apply _
  have heR_smul : ∀ (h' : H') (z : TauCeti.BialgebraModule.Tensor R H' (Comap fA X) (Comap fA Y)),
      eR (h' • z) = h' • eR z := fun h' z ↦
    (Comap.rLinearEquiv fA _).injective <| eT.injective <| by
      induction z using TauCeti.BialgebraModule.Tensor.inductionOn with
      | hadd _ _ ha hb => simp only [smul_add, map_add, ha, hb]
      | htmul x y =>
        have hact : ∀ t : H' ⊗[R] H', cgr (TauCeti.BialgebraModule.tensorPairAction R _ _ t
              (x ⊗ₜ[R] y)) = TauCeti.BialgebraModule.tensorPairAction R X Y
                (_root_.TensorProduct.map (f : H' →ₗ[R] H) (f : H' →ₗ[R] H) t)
                  (x.val ⊗ₜ[R] y.val) :=
          fun t ↦ _root_.TensorProduct.inductionOn t
            (fun _ _ ↦ by simp [TauCeti.BialgebraModule.tensorPairAction_tmul]; rfl)
            (fun _ _ hu hv ↦ by
              rw [map_add, LinearMap.add_apply, map_add, hu, hv, map_add, map_add,
                LinearMap.add_apply])
        let z₀ := TauCeti.BialgebraModule.tmul R H' x y
        have hL : eT ((Comap.rLinearEquiv fA _) (eR (h' • z₀))) =
            cgr (TauCeti.BialgebraModule.tensorPairAction R _ _ (Coalgebra.comul h') (x ⊗ₜ[R] y)) :=
          (heR _).trans <| by
            rw [TauCeti.BialgebraModule.tensorEquiv_smul, TauCeti.BialgebraModule.tensorEquiv_tmul,
              TauCeti.BialgebraModule.tensorAction_apply]
        have hR : eT ((Comap.rLinearEquiv fA _) (h' • eR z₀)) =
            TauCeti.BialgebraModule.tensorPairAction R X Y (Coalgebra.comul (f h'))
              (x.val ⊗ₜ[R] y.val) := by
          change eT (f h' • (Comap.rLinearEquiv fA _) (eR z₀)) = _
          rw [TauCeti.BialgebraModule.tensorEquiv_smul, heR,
            TauCeti.BialgebraModule.tensorEquiv_tmul, _root_.TensorProduct.congr_tmul,
            TauCeti.BialgebraModule.tensorAction_apply]; rfl
        rw [hL, hR, ← CoalgHomClass.map_comp_comul_apply f h']; exact hact (Coalgebra.comul h')
  { __ := eR, map_smul' := heR_smul }

@[simp] private theorem val_comapTensorLinearEquiv_tmul (f : H' →ₐc[R] H) (X Y : FDModCat R H)
    (x : ↑((comapAlgHom (f : H' →ₐ[R] H)).obj X)) (y : ↑((comapAlgHom (f : H' →ₐ[R] H)).obj Y)) :
    (comapTensorLinearEquiv f X Y (tmul x y)).val = tmul x.val y.val := by
  apply (tensorRLinearEquiv X Y).injective; rw [tensorRLinearEquiv_tmul]
  change tensorRLinearEquiv X Y ((tensorRLinearEquiv X Y).symm
    (_root_.TensorProduct.congr (Comap.rLinearEquiv (f : H' →ₐ[R] H) X)
      (Comap.rLinearEquiv (f : H' →ₐ[R] H) Y) (tensorRLinearEquiv _ _ (tmul x y)))) =
    x.val ⊗ₜ[R] y.val
  rw [LinearEquiv.apply_symm_apply, tensorRLinearEquiv_tmul]; rfl

/-- `CoreMonoidal` structure on `comapAlgHom (f : H' →ₐ[R] H)` for `f : H' →ₐc[R] H`. -/
noncomputable def coreMonoidalComapBialgHom (f : H' →ₐc[R] H) :
    (comapAlgHom (f : H' →ₐ[R] H)).CoreMonoidal where
  εIso := isoOfLinearEquiv (comapUnitLinearEquiv f)
  μIso X Y := isoOfLinearEquiv (comapTensorLinearEquiv f X Y)
  μIso_hom_natural_left _ _ := hom_tensor_ext fun _ _ ↦ Comap.ext <| by simp
  μIso_hom_natural_right _ _ := hom_tensor_ext fun _ _ ↦ Comap.ext <| by simp
  associativity _ _ _ := hom_tensor_ext₂ fun _ _ _ ↦ Comap.ext <| by simp
  left_unitality _ := hom_tensor_ext fun _ _ ↦ Comap.ext <| by simp; rfl
  right_unitality _ := hom_tensor_ext fun _ _ ↦ Comap.ext <| by simp; rfl

/-- Strong monoidal structure on `comapAlgHom (f : H' →ₐ[R] H)` for `f : H' →ₐc[R] H`. -/
@[instance_reducible] noncomputable def monoidalComapBialgHom (f : H' →ₐc[R] H) :
    (comapAlgHom (f : H' →ₐ[R] H)).Monoidal := (coreMonoidalComapBialgHom f).toMonoidal

/-- `R`-linear monoidal equivalence `FDModCat R H ≌ FDModCat R H'` induced by `e : H' ≃ₐc[R] H`. -/
@[expose] def comapBialgEquiv (e : H' ≃ₐc[R] H) : FDModCat R H ≌ FDModCat R H' :=
  comapAlgEquiv e.toAlgEquiv

/-- Strong monoidal functor instance on `(comapBialgEquiv e).functor`. -/
noncomputable instance instMonoidalComapBialgEquivFunctor (e : H' ≃ₐc[R] H) :
    (comapBialgEquiv e).functor.Monoidal := monoidalComapBialgHom e.toBialgHom

/-- Strong monoidal functor instance on `(comapBialgEquiv e).inverse`. -/
noncomputable instance instMonoidalComapBialgEquivInverse (e : H' ≃ₐc[R] H) :
    (comapBialgEquiv e).inverse.Monoidal := monoidalComapBialgHom e.symm.toBialgHom

/-- `comapBialgEquiv e` is a monoidal equivalence of categories (`Equivalence.IsMonoidal`). -/
instance instIsMonoidalComapBialgEquiv (e : H' ≃ₐc[R] H) : (comapBialgEquiv e).IsMonoidal where
  leftAdjoint_ε := hom_ext' fun r ↦ Comap.ext <| unitRLinearEquiv.injective <| by
    let y := (comapUnitLinearEquiv e.toBialgHom).symm (Comap.mk (f := e.toAlgEquiv.toAlgHom) r)
    change unitRLinearEquiv (comapUnitLinearEquiv e.symm.toBialgHom r).val = unitRLinearEquiv y
    rw [unitRLinearEquiv_val_comapUnitLinearEquiv]
    have hy : comapUnitLinearEquiv e.toBialgHom y = Comap.mk (f := e.toAlgEquiv.toAlgHom) r :=
      LinearEquiv.apply_symm_apply _ _
    exact ((unitRLinearEquiv_val_comapUnitLinearEquiv e.toBialgHom y).symm.trans
      (congrArg (fun z ↦ unitRLinearEquiv z.val) hy)).symm
  leftAdjoint_μ X Y := hom_ext <| TauCeti.BialgebraModule.Tensor.ext
    fun (x : ↑((comapAlgHom (e.symm.toBialgHom : H →ₐ[R] H')).obj X))
        (y : ↑((comapAlgHom (e.symm.toBialgHom : H →ₐ[R] H')).obj Y)) ↦ Comap.ext <| by
      let G := (comapBialgEquiv e).inverse
      let w : ↑((comapAlgHom (e.toBialgHom : H' →ₐ[R] H)).obj (G.obj X ⊗ G.obj Y)) :=
        Comap.mk (tmul x y)
      let z := tmul (V := (comapAlgHom (e.toBialgHom : H' →ₐ[R] H)).obj (G.obj X))
        (W := (comapAlgHom (e.toBialgHom : H' →ₐ[R] H)).obj (G.obj Y)) (Comap.mk x) (Comap.mk y)
      have hz : (comapTensorLinearEquiv e.toBialgHom (G.obj X) (G.obj Y)).symm w = z :=
        (comapTensorLinearEquiv e.toBialgHom (G.obj X) (G.obj Y)).symm_apply_eq.mpr
          (Comap.ext (val_comapTensorLinearEquiv_tmul e.toBialgHom (G.obj X) (G.obj Y) _ _)).symm
      exact (val_comapTensorLinearEquiv_tmul e.symm.toBialgHom X Y x y).trans
        ((tensorHom_tmul ((comapBialgEquiv e).counit.app X) ((comapBialgEquiv e).counit.app Y)
          _ _).symm.trans
          (congrArg ((comapBialgEquiv e).counit.app X ⊗ₘ (comapBialgEquiv e).counit.app Y).hom
            hz.symm))
end BialgebraRestriction

section Characters
variable {R : Type u} {H : Type v} [CommRing R] [Ring H] [Algebra R H]

/-- Module character `χ_V(a) = tr_R(a • -)` of an object `V : FDModCat R H` at `a : H`. -/
@[expose] noncomputable def character (V : FDModCat R H) (a : H) : R :=
  LinearMap.trace R V (Algebra.lsmul R R V a)

/-- Unfolding equation for `FDModCat.character`. -/
theorem character_def (V : FDModCat R H) (a : H) :
    character V a = LinearMap.trace R V (Algebra.lsmul R R V a) := rfl

/-- Isomorphic objects of `FDModCat R H` have identical characters. -/
theorem character_congr_iso {V W : FDModCat R H} (i : V ≅ W) (a : H) :
    character V a = character W a := by
  have hconj : (rLinearEquivOfIso i).conj (Algebra.lsmul R R V a) = Algebra.lsmul R R W a :=
    LinearMap.ext fun w ↦ by
      change i.hom.hom (a • i.inv.hom w) = a • w
      rw [i.hom.hom.map_smul, ← LinearMap.comp_apply, ← hom_comp, i.inv_hom_id, hom_id,
        LinearMap.id_apply]
  rw [character_def, ← LinearMap.trace_conj' _ (rLinearEquivOfIso i), hconj, ← character_def]

/-- Naturally isomorphic functors into `FDModCat R H` produce equal pointwise characters. -/
theorem character_congr_natIso {C : Type*} [Category* C] {F G : C ⥤ FDModCat R H} (α : F ≅ G)
    (X : C) (a : H) : character (F.obj X) a = character (G.obj X) a :=
  character_congr_iso (α.app X) a

@[simp, grind =] theorem character_zero (V : FDModCat R H) : character V 0 = 0 := by
  rw [character_def, map_zero, map_zero]

@[simp, grind =] theorem character_add (V : FDModCat R H) (a b : H) :
    character V (a + b) = character V a + character V b := by
  rw [character_def, map_add, map_add, ← character_def, ← character_def]

@[simp, grind =] theorem character_smul (V : FDModCat R H) (r : R) (a : H) :
    character V (r • a) = r * character V a := by
  rw [character_def, map_smul, map_smul, smul_eq_mul, ← character_def]

/-- Cyclic invariance `character V (a * b) = character V (b * a)` of module characters. -/
theorem character_mul_comm (V : FDModCat R H) (a b : H) :
    character V (a * b) = character V (b * a) := by
  rw [character_def, map_mul, LinearMap.trace_mul_comm, ← map_mul, ← character_def]

/-- Scalar restriction along `f : H' →ₐ[R] H` pulls back module characters by `f`. -/
@[simp, grind =] theorem character_comapAlgHom {H' : Type v} [Ring H'] [Algebra R H']
    (f : H' →ₐ[R] H) (V : FDModCat R H) (a' : H') :
    character ((comapAlgHom f).obj V) a' = character V (f a') := by
  let e := comapObjRLinearEquiv f V
  have hconj : e.conj (Algebra.lsmul R R ((comapAlgHom f).obj V) a') = Algebra.lsmul R R V (f a') :=
    LinearMap.ext fun v ↦ by
      change e (a' • e.symm v) = f a' • v; rw [comapObjRLinearEquiv_smul, e.apply_symm_apply]
  rw [character_def, ← LinearMap.trace_conj' _ e, hconj, ← character_def]

private def piSuccEquiv {R₀ : Type*} [Semiring R₀] {m : ℕ} (X : Fin (m + 1) → Type*)
    [∀ i, AddCommGroup (X i)] [∀ i, Module R₀ (X i)] :
    (∀ i : Fin (m + 1), X i) ≃ₗ[R₀] (X 0 × ∀ i : Fin m, X i.succ) :=
  ⟨⟨⟨fun f ↦ (f 0, fun i ↦ f i.succ), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun p ↦ Fin.cases p.1 p.2,
   fun f ↦ by ext i; cases i using Fin.cases <;> rfl, fun _ ↦ Prod.ext rfl (by ext i; rfl)⟩

/-- Character of a constant direct sum `piConst n V` of a finite free `R`-module scales by `n`. -/
@[simp] theorem character_piConst (n : ℕ) (V : FDModCat R H) [Module.Free R V] (a : H) :
    character (piConst n V) a = n * character V a := by
  induction n with
  | zero =>
    rw [character_def, (LinearMap.ext fun _ ↦ funext fun i ↦ i.elim0 :
      Algebra.lsmul R R (piConst 0 V) a = 0), map_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    let e : ↑(piConst (n + 1) V) ≃ₗ[R] (V × ↑(piConst n V)) :=
      piSuccEquiv (R₀ := R) (fun _ : Fin (n + 1) ↦ (V : Type (max u v)))
    have hconj : e.conj (Algebra.lsmul R R (piConst (n + 1) V) a) =
        LinearMap.prodMap (Algebra.lsmul R R V a) (Algebra.lsmul R R (piConst n V) a) :=
      LinearMap.ext fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
    have _ : Module.Free R ↑(piConst n V) := inferInstanceAs (Module.Free R (Fin n → V))
    rw [character_def, ← LinearMap.trace_conj' _ e, hconj, LinearMap.trace_prodMap',
      ← character_def, ← character_def, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
end Characters

/-- Over a field `k`, evaluating `character V` at `1 : H` recovers `(Module.finrank k V : k)`. -/
@[simp, grind =] theorem character_one {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
    (V : FDModCat k H) : character V 1 = (Module.finrank k V : k) := by
  rw [character_def, map_one, LinearMap.trace_one]

/-- Over an `R`-bialgebra `H`, the character of `𝟙_ (FDModCat R H)` equals `Coalgebra.counit`. -/
@[simp, grind =] theorem character_tensorUnit {R : Type u} {H : Type v} [CommRing R] [Ring H]
    [Bialgebra R H] (a : H) : character (𝟙_ (FDModCat R H)) a = Coalgebra.counit (R := R) a := by
  have hconj : unitRLinearEquiv.conj (Algebra.lsmul R R (𝟙_ (FDModCat R H)) a) =
      Algebra.lsmul R R R (Coalgebra.counit (R := R) a) :=
    LinearMap.ext fun _ ↦ by simp [LinearEquiv.conj_apply]
  let b := Module.Basis.singleton PUnit.{1} R
  rw [character_def, ← LinearMap.trace_conj' _ unitRLinearEquiv, hconj,
    LinearMap.trace_eq_matrix_trace R b, Matrix.trace]; simp [b]

/-! ### 4. Regular Object and Right-Multiplication Endomorphisms -/
section Regular
variable {R : Type u} {H : Type v} [CommRing R] [Ring H] [Algebra R H] [Module.Finite R H]
variable (R H) in
/-- Left regular `H`-module `ULift.{u} H` as an object of `Bialgebra.FDModCat R H`. -/
@[expose] def regular : FDModCat R H := of R H (ULift.{u} H)

/-- Nontriviality of `FDModCat.regular R H` when `H` is nontrivial. -/
instance instNontrivialRegular [Nontrivial H] : Nontrivial (regular R H) :=
  inferInstanceAs (Nontrivial (ULift.{u} H))

/-- Canonical `R`-linear isomorphism `(regular R H ⟶ V) ≃ₗ[R] V` evaluating at `⟨1⟩`. -/
@[expose] def regularHomEquiv (V : FDModCat R H) : (regular R H ⟶ V) ≃ₗ[R] V where
  toFun f := f.hom (ULift.up 1)
  invFun v := ofHom ⟨⟨fun x ↦ x.down • v, fun x y ↦ add_smul x.down y.down v⟩,
    fun h x ↦ mul_smul h x.down v⟩
  left_inv f := hom_ext' fun x ↦ by
    have hx : x = x.down • (ULift.up 1 : regular R H) := ULift.ext (mul_one x.down).symm
    exact (f.hom.map_smul x.down (ULift.up 1 : regular R H)).symm.trans (congrArg f.hom hx.symm)
  right_inv v := one_smul H v; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem regularHomEquiv_apply (V : FDModCat R H) (f : regular R H ⟶ V) :
    regularHomEquiv V f = f.hom (ULift.up 1) := rfl

@[simp, grind =] theorem regularHomEquiv_symm_hom_apply (V : FDModCat R H) (v : V)
    (x : regular R H) : ((regularHomEquiv V).symm v).hom x = ULift.down x • v := rfl

/-- Left `H`-linear endomorphism `regular R H ⟶ regular R H` sending `⟨x⟩ ↦ ⟨x * a⟩`. -/
@[expose] def rightMulHom (a : H) : regular R H ⟶ regular R H :=
  ofHom ⟨⟨fun x ↦ ULift.up (x.down * a), fun x y ↦ ULift.ext (add_mul x.down y.down a)⟩,
    fun h x ↦ ULift.ext (mul_assoc h x.down a)⟩

@[simp, grind =] theorem rightMulHom_hom_apply (a : H) (x : regular R H) :
    (rightMulHom (R := R) a).hom x = ULift.up (ULift.down x * a) := rfl

@[simp] theorem rightMulHom_one : rightMulHom (R := R) (1 : H) = 𝟙 (regular R H) :=
  hom_ext' fun x ↦ ULift.ext (mul_one x.down)

@[simp] theorem rightMulHom_zero : rightMulHom (R := R) (0 : H) = 0 :=
  hom_ext' fun x ↦ ULift.ext (mul_zero x.down)

@[simp] theorem rightMulHom_add (a b : H) :
    rightMulHom (R := R) (a + b) = rightMulHom a + rightMulHom b :=
  hom_ext' fun x ↦ ULift.ext (mul_add x.down a b)

@[simp] theorem rightMulHom_smul (r : R) (a : H) :
    rightMulHom (R := R) (r • a) = r • rightMulHom (R := R) a :=
  hom_ext' fun x ↦ ULift.ext (mul_smul_comm r x.down a)

@[simp] theorem rightMulHom_comp (a b : H) :
    rightMulHom (R := R) a ≫ rightMulHom (R := R) b = rightMulHom (R := R) (a * b) :=
  hom_ext' fun x ↦ ULift.ext (mul_assoc x.down a b)

variable (R H) in
/-- `R`-algebra isomorphism `H ≃ₐ[R] (CategoryTheory.End (regular R H))ᵐᵒᵖ` via `rightMulHom`. -/
@[expose] def regularEndMulEquiv : H ≃ₐ[R] (CategoryTheory.End (regular R H))ᵐᵒᵖ where
  toFun a := MulOpposite.op (CategoryTheory.End.of (rightMulHom (R := R) a))
  invFun f := ULift.down (f.unop.asHom.hom (ULift.up 1)); left_inv a := one_mul a
  right_inv f := MulOpposite.unop_injective <| CategoryTheory.End.ext <| hom_ext' fun x ↦
    ULift.ext <| by
      have hx : x = x.down • (ULift.up 1 : regular R H) := ULift.ext (mul_one x.down).symm
      exact (congrArg ULift.down ((congrArg f.unop.asHom.hom hx).trans
        (f.unop.asHom.hom.map_smul x.down (ULift.up 1 : regular R H)))).symm
  map_mul' a b := MulOpposite.unop_injective <| CategoryTheory.End.ext <|
    (rightMulHom_comp (R := R) a b).symm
  map_add' a b := MulOpposite.unop_injective <| CategoryTheory.End.ext <| rightMulHom_add a b
  map_smul' r a := MulOpposite.unop_injective <| CategoryTheory.End.ext <| rightMulHom_smul r a

@[simp, grind =] theorem regularEndMulEquiv_apply (a : H) :
    regularEndMulEquiv R H a = MulOpposite.op (CategoryTheory.End.of (rightMulHom (R := R) a)) :=
  rfl

@[simp, grind =] theorem regularEndMulEquiv_symm_apply
    (f : (CategoryTheory.End (regular R H))ᵐᵒᵖ) :
    (regularEndMulEquiv R H).symm f = ULift.down (f.unop.asHom.hom (ULift.up 1)) := rfl
end Regular
end FDModCat

/-! ### 5. Krull–Schmidt Power Cancellation -/

namespace FDModCat
section KrullSchmidtCancellation
variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- **Krull–Schmidt power cancellation** in `FDModCat k A`: if `1 ≤ d` and `piConst d V` is
isomorphic to `piConst d W`, then `V` and `W` are isomorphic. -/
theorem nonempty_iso_of_piConst_iso {V W : FDModCat k A} {d : ℕ} (hd : 1 ≤ d)
    (h : Nonempty (piConst d V ≅ piConst d W)) : Nonempty (V ≅ W) := by
  obtain ⟨e_d⟩ := h
  have hfinK : IsFiniteLength k (V : Type (max u v)) :=
    TauCeti.isFiniteLength_of_finite k (V : Type (max u v))
  have hfinA : IsFiniteLength A (V : Type (max u v)) :=
    TauCeti.isFiniteLength_of_tower k hfinK
  obtain ⟨eVW⟩ := Module.nonempty_linearEquiv_of_pi_linearEquiv_of_isFiniteLength
    hfinA (by omega : 0 < d) ⟨isoEquivLinearEquiv e_d⟩
  exact ⟨isoOfLinearEquiv eVW⟩
end KrullSchmidtCancellation
end FDModCat
end Bialgebra

/-! ### 6. Fundamental Hopf-Module Tensor Isomorphisms and Concrete Witnesses -/

namespace HopfAlgebra
open Bialgebra

local instance instIsScalarTowerULiftHopf {R₀ : Type*} {H₀ : Type*} {M₀ : Type*} [SMul R₀ H₀]
    [SMul H₀ M₀] [SMul R₀ M₀] [IsScalarTower R₀ H₀ M₀] : IsScalarTower R₀ H₀ (ULift.{w'} M₀) :=
  ⟨fun r h x ↦ ULift.ext (smul_assoc r h x.down)⟩

section RegularTensorGeneral
variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable {V : Type*} [AddCommMonoid V] [Module R V] [Module H V] [IsScalarTower R H V]

private noncomputable def smulTensorMap : H ⊗[R] V →ₗ[R] V :=
  TensorProduct.lift (Algebra.lsmul R R V).toLinearMap

@[simp] private theorem smulTensorMap_tmul (a : H) (v : V) :
    smulTensorMap (R := R) (a ⊗ₜ[R] v) = a • v := rfl

private noncomputable def shearingLeft (f : H →ₗ[R] H) : H ⊗[R] V →ₗ[R] H ⊗[R] V :=
  (smulTensorMap (R := R) ∘ₗ f.rTensor V).lTensor H ∘ₗ
    (TensorProduct.assoc R H H V).toLinearMap ∘ₗ (Coalgebra.comul (R := R)).rTensor V

private theorem shearingLeft_tmul (f : H →ₗ[R] H) (a : H) (v : V) : shearingLeft f (a ⊗ₜ[R] v) =
    ∑ i ∈ (ℛ R a).index, (ℛ R a).left i ⊗ₜ[R] (f ((ℛ R a).right i) • v) := by
  simp [shearingLeft, ← (ℛ R a).eq, map_sum, TensorProduct.sum_tmul]

private theorem shearingLeft_comp (f g : H →ₗ[R] H) :
    (shearingLeft (V := V) f).comp (shearingLeft g) =
      shearingLeft (WithConv.toConv f * WithConv.toConv g).ofConv := by
  ext a v
  let actV : H →ₗ[R] V := (LinearMap.toSpanSingleton H V v).restrictScalars R
  let P : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] V :=
    (actV ∘ₗ LinearMap.mul' R H ∘ₗ TensorProduct.map f g).lTensor H
  simpa [P, actV, shearingLeft_tmul, map_sum, (ℛ R _).convMul_apply, Finset.sum_smul,
    TensorProduct.tmul_sum, mul_smul] using congrArg P (Coalgebra.sum_tmul_tmul_eq (ℛ R a)
      (fun i ↦ ℛ R ((ℛ R a).left i)) (fun i ↦ ℛ R ((ℛ R a).right i)))

private theorem shearingLeft_convOne :
    shearingLeft (V := V) (1 : WithConv (H →ₗ[R] H)).ofConv = LinearMap.id := by
  ext a v
  simpa [shearingLeft_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.sum_tmul,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul'] using
    congrArg (fun x : H ↦ x ⊗ₜ[R] v) (Coalgebra.sum_smul_counit (ℛ R a))

private noncomputable def hLinearEquivOfRInv {W : Type*} [AddCommMonoid W] [Module R W]
    [Module H W] (fwdR : W →ₗ[R] H ⊗[R] V) (invR : H ⊗[R] V →ₗ[R] W) (u₀ : V → W)
    (hfg : ∀ z, fwdR (invR z) = z) (hgf : ∀ w, invR (fwdR w) = w)
    (hinv_tmul : ∀ (a : H) (v : V), invR (a ⊗ₜ[R] v) = a • u₀ v) : W ≃ₗ[H] (H ⊗[R] V) :=
  have hinv_smul : ∀ (h : H) (z : H ⊗[R] V), invR (h • z) = h • invR z := fun h z ↦
    TensorProduct.inductionOn z
      (fun a v ↦ by
        change invR ((h * a) ⊗ₜ[R] v) = h • invR (a ⊗ₜ[R] v); rw [hinv_tmul, hinv_tmul, mul_smul])
      (fun _ _ hx hy ↦ by simp only [smul_add, map_add, hx, hy])
  have hfwd_smul : ∀ (h : H) (w : W), fwdR (h • w) = h • fwdR w := fun h w ↦
    (Function.LeftInverse.injective hfg) <| by rw [hgf, hinv_smul, hgf]
  LinearEquiv.ofLinearMap ⟨fwdR.toAddHom, hfwd_smul⟩ ⟨invR.toAddHom, hinv_smul⟩
    (LinearMap.ext hfg) (LinearMap.ext hgf)

/-- Left `H`-linear equivalence `Tensor R H H V ≃ₗ[H] (H ⊗[R] V)` given by
`a ⊗ v ↦ ∑ a_{(1)} ⊗ (S(a_{(2)}) • v)`. -/
noncomputable def regularTensorEquiv : TauCeti.BialgebraModule.Tensor R H H V ≃ₗ[H] (H ⊗[R] V) :=
  let eT := TauCeti.BialgebraModule.tensorEquiv R H H V
  let invR := eT.symm.toLinearMap ∘ₗ shearingLeft (LinearMap.id : H →ₗ[R] H)
  let fwdR := shearingLeft (antipode R : H →ₗ[R] H) ∘ₗ eT.toLinearMap
  hLinearEquivOfRInv fwdR invR (fun v ↦ TauCeti.BialgebraModule.tmul R H 1 v)
    (fun z ↦ by
      have hc : (shearingLeft (V := V) (antipode R : H →ₗ[R] H)).comp
          (shearingLeft (LinearMap.id : H →ₗ[R] H)) = LinearMap.id := by
        rw [shearingLeft_comp, LinearMap.antipode_mul_id, shearingLeft_convOne]
      change shearingLeft (antipode R) (eT (eT.symm (shearingLeft LinearMap.id z))) = z
      rw [LinearEquiv.apply_symm_apply]; exact LinearMap.congr_fun hc z)
    (fun x ↦ eT.injective <| by
      have hc : (shearingLeft (V := V) (LinearMap.id : H →ₗ[R] H)).comp
          (shearingLeft (antipode R : H →ₗ[R] H)) = LinearMap.id := by
        rw [shearingLeft_comp, LinearMap.id_mul_antipode, shearingLeft_convOne]
      change eT (eT.symm (shearingLeft LinearMap.id (shearingLeft (antipode R) (eT x)))) = eT x
      rw [LinearEquiv.apply_symm_apply]; exact LinearMap.congr_fun hc (eT x))
    (fun a v ↦ eT.injective <| by
      have hinv : eT (invR (a ⊗ₜ[R] v)) = shearingLeft LinearMap.id (a ⊗ₜ[R] v) :=
        eT.apply_symm_apply _
      rw [hinv, TauCeti.BialgebraModule.tensorEquiv_smul, TauCeti.BialgebraModule.tensorEquiv_tmul,
        TauCeti.BialgebraModule.tensorAction_apply, shearingLeft_tmul, ← (ℛ R a).eq, map_sum,
        LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp)

/-- Explicit Sweedler formula for `HopfAlgebra.regularTensorEquiv` on `tmul a v`. -/
theorem regularTensorEquiv_tmul {a : H} {ι : Type*} (r : Coalgebra.Repr R a ι) (v : V) :
    regularTensorEquiv (TauCeti.BialgebraModule.tmul R H a v) =
      ∑ i ∈ r.index, r.left i ⊗ₜ[R] (antipode R (r.right i) • v) := by
  simp [regularTensorEquiv, hLinearEquivOfRInv, shearingLeft, ← r.eq, map_sum,
    TensorProduct.sum_tmul]

/-- Explicit Sweedler formula for `HopfAlgebra.regularTensorEquiv.symm` on `a ⊗ₜ v`. -/
theorem regularTensorEquiv_symm_tmul {a : H} {ι : Type*} (r : Coalgebra.Repr R a ι) (v : V) :
    TauCeti.BialgebraModule.tensorEquiv R H H V (regularTensorEquiv.symm (a ⊗ₜ[R] v)) =
      ∑ i ∈ r.index, r.left i ⊗ₜ[R] (r.right i • v) := by
  simp [regularTensorEquiv, hLinearEquivOfRInv, shearingLeft, ← r.eq, map_sum,
    TensorProduct.sum_tmul]

private noncomputable def shearingRight (f : H →ₗ[R] H) : V ⊗[R] H →ₗ[R] V ⊗[R] H :=
  (smulTensorMap (R := R) ∘ₗ f.rTensor V ∘ₗ (TensorProduct.comm R V H).toLinearMap).rTensor H ∘ₗ
    (TensorProduct.assoc R V H H).symm.toLinearMap ∘ₗ (Coalgebra.comul (R := R)).lTensor V

private theorem shearingRight_tmul (f : H →ₗ[R] H) (v : V) (a : H) : shearingRight f (v ⊗ₜ[R] a) =
    ∑ i ∈ (ℛ R a).index, (f ((ℛ R a).left i) • v) ⊗ₜ[R] (ℛ R a).right i := by
  simp [shearingRight, ← (ℛ R a).eq, map_sum, TensorProduct.tmul_sum]

private theorem shearingRight_comp_apply (f g : H →ₗ[R] H) (v : V) (a : H) :
    shearingRight f (shearingRight g (v ⊗ₜ[R] a)) = ∑ i ∈ (ℛ R a).index,
      ((LinearMap.mul' R H (TensorProduct.map f g
        (TensorProduct.comm R H H (Coalgebra.comul ((ℛ R a).left i))))) • v) ⊗ₜ[R]
          (ℛ R a).right i := by
  let actV : H →ₗ[R] V := (LinearMap.toSpanSingleton H V v).restrictScalars R
  let P : H ⊗[R] (H ⊗[R] H) →ₗ[R] V ⊗[R] H :=
    (actV ∘ₗ LinearMap.mul' R H ∘ₗ TensorProduct.map f g ∘ₗ
      (TensorProduct.comm R H H).toLinearMap).rTensor H ∘ₗ
      (TensorProduct.assoc R H H H).symm.toLinearMap
  have hc := congrArg P (Coalgebra.sum_tmul_tmul_eq (ℛ R a)
    (fun i ↦ ℛ R ((ℛ R a).left i)) (fun i ↦ ℛ R ((ℛ R a).right i)))
  have hR : P (∑ i ∈ (ℛ R a).index, ∑ j ∈ (ℛ R ((ℛ R a).right i)).index,
      (ℛ R a).left i ⊗ₜ[R] ((ℛ R ((ℛ R a).right i)).left j ⊗ₜ[R]
        (ℛ R ((ℛ R a).right i)).right j)) = shearingRight f (shearingRight g (v ⊗ₜ[R] a)) := by
    simp [P, actV, shearingRight_tmul, map_sum, mul_smul]
  refine hR.symm.trans (hc.symm.trans ?_); rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hassoc : (TensorProduct.assoc R H H H).symm (∑ j ∈ (ℛ R ((ℛ R a).left i)).index,
      (ℛ R ((ℛ R a).left i)).left j ⊗ₜ[R] ((ℛ R ((ℛ R a).left i)).right j ⊗ₜ[R] (ℛ R a).right i)) =
      Coalgebra.comul ((ℛ R a).left i) ⊗ₜ[R] (ℛ R a).right i := by
    rw [map_sum, ← (ℛ R ((ℛ R a).left i)).eq, TensorProduct.sum_tmul]; rfl
  dsimp only [P, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]; rw [hassoc]; rfl

/-- Left `H`-linear equivalence `Tensor R H V H ≃ₗ[H] (H ⊗[R] V)` for any Hopf algebra with
bijective antipode `hS`, sending `v ⊗ a ↦ ∑ a_{(2)} ⊗ (S⁻¹(a_{(1)}) • v)`. -/
noncomputable def tensorRegularEquiv (hS : Function.Bijective (antipode R : H →ₗ[R] H)) :
    TauCeti.BialgebraModule.Tensor R H V H ≃ₗ[H] (H ⊗[R] V) :=
  let eT := TauCeti.BialgebraModule.tensorEquiv R H V H
  let Sinv := TauCeti.HopfAlgebra.inverseAntipode hS
  let invR := eT.symm.toLinearMap ∘ₗ shearingRight (LinearMap.id : H →ₗ[R] H) ∘ₗ
    (TensorProduct.comm R H V).toLinearMap
  let fwdR := (TensorProduct.comm R V H).toLinearMap ∘ₗ shearingRight Sinv ∘ₗ eT.toLinearMap
  have hSinv_id : (shearingRight (V := V) Sinv).comp (shearingRight LinearMap.id) =
      LinearMap.id := by
    ext v a; change shearingRight Sinv (shearingRight LinearMap.id (v ⊗ₜ[R] a)) = v ⊗ₜ[R] a
    have hleg : ∀ b : H, LinearMap.mul' R H (TensorProduct.map Sinv LinearMap.id
        (TensorProduct.comm R H H (Coalgebra.comul b))) = algebraMap R H (Coalgebra.counit b) :=
      TauCeti.HopfAlgebra.mul_inverseAntipode_rTensor_comm_comul_apply hS
    rw [shearingRight_comp_apply]; simp_rw [hleg, IsScalarTower.algebraMap_smul,
      TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, Coalgebra.sum_counit_smul (ℛ R a)]
  have hid_Sinv : (shearingRight (V := V) LinearMap.id).comp (shearingRight Sinv) =
      LinearMap.id := by
    ext v a; change shearingRight LinearMap.id (shearingRight Sinv (v ⊗ₜ[R] a)) = v ⊗ₜ[R] a
    have hleg : ∀ b : H, LinearMap.mul' R H (TensorProduct.map LinearMap.id Sinv
        (TensorProduct.comm R H H (Coalgebra.comul b))) = algebraMap R H (Coalgebra.counit b) :=
      TauCeti.HopfAlgebra.mul_inverseAntipode_lTensor_comm_comul_apply hS
    rw [shearingRight_comp_apply]; simp_rw [hleg, IsScalarTower.algebraMap_smul,
      TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, Coalgebra.sum_counit_smul (ℛ R a)]
  hLinearEquivOfRInv fwdR invR (fun v ↦ TauCeti.BialgebraModule.tmul R H v 1)
    (fun z ↦ LinearMap.congr_fun (by
      ext a v
      change TensorProduct.comm R V H
        (shearingRight Sinv (eT (eT.symm (shearingRight LinearMap.id (v ⊗ₜ[R] a))))) = a ⊗ₜ[R] v
      rw [LinearEquiv.apply_symm_apply]
      exact congrArg (TensorProduct.comm R V H) (LinearMap.congr_fun hSinv_id (v ⊗ₜ[R] a)) :
      fwdR.comp invR = LinearMap.id) z)
    (fun x ↦ eT.injective <| by
      change eT (eT.symm (shearingRight LinearMap.id
        ((TensorProduct.comm R V H).symm ((TensorProduct.comm R V H) (shearingRight Sinv (eT x))))))
        = eT x
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
      exact LinearMap.congr_fun hid_Sinv (eT x))
    (fun a v ↦ eT.injective <| by
      have hinv : eT (invR (a ⊗ₜ[R] v)) = shearingRight LinearMap.id (v ⊗ₜ[R] a) :=
        eT.apply_symm_apply _
      rw [hinv, TauCeti.BialgebraModule.tensorEquiv_smul, TauCeti.BialgebraModule.tensorEquiv_tmul,
        TauCeti.BialgebraModule.tensorAction_apply, shearingRight_tmul, ← (ℛ R a).eq, map_sum,
        LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp)

/-- Explicit Sweedler formula `(v ⊗ a) ↦ ∑ (S⁻¹(a_{(1)}) • v) ⊗ a_{(2)}` for
`HopfAlgebra.tensorRegularEquiv` after swapping factors to `V ⊗[R] H`. -/
theorem comm_tensorRegularEquiv_tmul (hS : Function.Bijective (antipode R : H →ₗ[R] H))
    (v : V) {a : H} {ι : Type*} (r : Coalgebra.Repr R a ι) :
    TensorProduct.comm R H V (tensorRegularEquiv hS (TauCeti.BialgebraModule.tmul R H v a)) =
      ∑ i ∈ r.index, (TauCeti.HopfAlgebra.inverseAntipode hS (r.left i) • v) ⊗ₜ[R] r.right i := by
  simp [tensorRegularEquiv, hLinearEquivOfRInv, shearingRight, ← r.eq, map_sum,
    TensorProduct.tmul_sum]

/-- Explicit Sweedler formula `v ⊗ a ↦ ∑ (a_{(1)} • v) ⊗ a_{(2)}` for `tensorRegularEquiv.symm`. -/
theorem tensorRegularEquiv_symm_comm_tmul (hS : Function.Bijective (antipode R : H →ₗ[R] H))
    (v : V) {a : H} {ι : Type*} (r : Coalgebra.Repr R a ι) :
    TauCeti.BialgebraModule.tensorEquiv R H V H ((tensorRegularEquiv hS).symm (a ⊗ₜ[R] v)) =
      ∑ i ∈ r.index, (r.left i • v) ⊗ₜ[R] r.right i := by
  simp [tensorRegularEquiv, hLinearEquivOfRInv, shearingRight, ← r.eq, map_sum,
    TensorProduct.tmul_sum]
end RegularTensorGeneral

section RegularTensorFDModCat
variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
private noncomputable def leftTensorFinBasisEquiv (V : FDModCat k H) :
    (H ⊗[k] V) ≃ₗ[H] ↑(FDModCat.piConst (Module.finrank k V) (FDModCat.regular k H)) :=
  let b := Module.finBasis k V
  let fwdK : H ⊗[k] V →ₗ[k] (Fin (Module.finrank k V) → ULift.{u} H) :=
    TensorProduct.lift <| LinearMap.mk₂ k (fun a v i ↦ ⟨b.repr v i • a⟩)
      (fun a₁ a₂ v ↦ funext fun i ↦ ULift.ext (smul_add (b.repr v i) a₁ a₂))
      (fun c a v ↦ funext fun i ↦ ULift.ext (smul_comm (b.repr v i) c a))
      (fun _ _ _ ↦ funext fun _ ↦ ULift.ext (by simp [add_smul]))
      (fun _ _ _ ↦ funext fun _ ↦ ULift.ext (by simp [mul_smul]))
  let invH : ↑(FDModCat.piConst (Module.finrank k V) (FDModCat.regular k H)) →ₗ[H] (H ⊗[k] V) :=
    ⟨⟨fun f ↦ ∑ i : Fin (Module.finrank k V), (f i).down ⊗ₜ[k] b i, fun _ _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ TensorProduct.add_tmul _ _ _⟩,
      fun _ _ ↦ by simp only [RingHom.id_apply, Finset.smul_sum]; rfl⟩
  have hgf : (invH.restrictScalars k).comp fwdK = LinearMap.id := by
    ext a v; change ∑ i : Fin (Module.finrank k V), (b.repr v i • a) ⊗ₜ[k] b i = a ⊗ₜ[k] v
    simp_rw [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, b.sum_repr v]
  have hfg : ∀ f : Fin (Module.finrank k V) → ULift.{u} H, fwdK (invH f) = f := fun f ↦ by
    ext j; let ev : (Fin (Module.finrank k V) → ULift.{u} H) →+ H := ⟨⟨fun g ↦ (g j).down, rfl⟩,
      fun _ _ ↦ rfl⟩
    change ev (fwdK (∑ i : Fin (Module.finrank k V), (f i).down ⊗ₜ[k] b i)) = (f j).down
    rw [map_sum, map_sum, Finset.sum_eq_single j]
    · change b.repr (b j) j • (f j).down = (f j).down; simp
    · intro i _ hij; change b.repr (b i) j • (f i).down = 0
      simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hfwd_smul : ∀ (h : H) (z : H ⊗[k] V), fwdK (h • z) = h • fwdK z := fun h z ↦
    TensorProduct.inductionOn z
      (fun a v ↦ funext fun _ ↦ ULift.ext (mul_smul_comm (b.repr v _) h a).symm)
      (fun _ _ hx hy ↦ by simp only [smul_add, map_add, hx, hy])
  LinearEquiv.ofLinearMap ⟨fwdK.toAddHom, hfwd_smul⟩ invH
    (LinearMap.ext hfg) (LinearMap.ext fun z ↦ LinearMap.congr_fun hgf z)

/-- **Left regular Hopf-module tensor isomorphism**:
`regular k H ⊗ V ≅ piConst (Module.finrank k V) (regular k H)`. -/
noncomputable def regularTensorIsoPiConst (V : FDModCat k H) :
    FDModCat.regular k H ⊗ V ≅ FDModCat.piConst (Module.finrank k V) (FDModCat.regular k H) :=
  FDModCat.isoOfLinearEquiv <|
    (TauCeti.BialgebraModule.tensorCongr k H (ULift.moduleEquiv : ULift.{u} H ≃ₗ[H] H)
      (LinearEquiv.refl H V)).trans <| regularTensorEquiv.trans (leftTensorFinBasisEquiv V)

/-- **Right regular Hopf-module tensor isomorphism**:
`V ⊗ regular k H ≅ piConst (Module.finrank k V) (regular k H)`. -/
noncomputable def tensorRegularIsoPiConst (V : FDModCat k H) :
    V ⊗ FDModCat.regular k H ≅ FDModCat.piConst (Module.finrank k V) (FDModCat.regular k H) :=
  FDModCat.isoOfLinearEquiv <|
    (TauCeti.BialgebraModule.tensorCongr k H (LinearEquiv.refl H V)
      (ULift.moduleEquiv : ULift.{u} H ≃ₗ[H] H)).trans <|
      (tensorRegularEquiv (TauCeti.antipode_bijective k H)).trans
        (leftTensorFinBasisEquiv V)
end RegularTensorFDModCat

section ConcreteWitnesses
/-- Concrete witness on `MonoidAlgebra ℚ (Multiplicative (ZMod 2))`: nontriviality, counit and
regular character values, and `regular ⊗ regular ≅ piConst 2 regular`. -/
theorem monoidAlgebra_zmod2_fdmodcat_witness :
    let H₂ := MonoidAlgebra ℚ (Multiplicative (ZMod 2))
    Nontrivial (FDModCat.regular ℚ H₂) ∧
      (∀ g : Multiplicative (ZMod 2),
        FDModCat.character (𝟙_ (FDModCat ℚ H₂)) (MonoidAlgebra.single g (1 : ℚ)) = 1) ∧
      FDModCat.character (FDModCat.regular ℚ H₂) 1 = 2 ∧
      Nonempty (FDModCat.regular ℚ H₂ ⊗ FDModCat.regular ℚ H₂ ≅
        FDModCat.piConst 2 (FDModCat.regular ℚ H₂)) := by
  intro H₂
  have hfin : Module.finrank ℚ (FDModCat.regular ℚ H₂) = 2 := by
    change Module.finrank ℚ (ULift.{0} H₂) = 2
    rw [(ULift.moduleEquiv (R := ℚ) (M := H₂)).finrank_eq,
      Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ)]; decide
  refine ⟨inferInstance, fun g ↦ ?_, by rw [FDModCat.character_one, hfin]; norm_num,
    ⟨regularTensorIsoPiConst (FDModCat.regular ℚ H₂) ≪≫ eqToIso (by rw [hfin])⟩⟩
  rw [FDModCat.character_tensorUnit]
  exact (MonoidAlgebra.isGroupLikeElem_single_one (R := ℚ) g).counit_eq_one

/-- Concrete witness on Sweedler's four-dimensional Hopf algebra `SweedlerFour ℚ`: character
evaluations, left/right regular tensor isomorphisms, and power-cancelled non-isomorphism. -/
theorem sweedlerFour_fdmodcat_witness :
    let H₄ := SweedlerFour ℚ
    Nontrivial (FDModCat.regular ℚ H₄) ∧
      FDModCat.character (𝟙_ (FDModCat ℚ H₄)) SweedlerFour.g = 1 ∧
      FDModCat.character (𝟙_ (FDModCat ℚ H₄)) SweedlerFour.x = 0 ∧
      FDModCat.character (FDModCat.regular ℚ H₄) 1 = 4 ∧
      Nonempty (FDModCat.regular ℚ H₄ ⊗ FDModCat.regular ℚ H₄ ≅
        FDModCat.piConst 4 (FDModCat.regular ℚ H₄)) ∧
      (∀ V : FDModCat ℚ H₄, Nonempty (FDModCat.regular ℚ H₄ ⊗ V ≅ V ⊗ FDModCat.regular ℚ H₄)) ∧
      (¬ Nonempty (FDModCat.piConst 3 (FDModCat.regular ℚ H₄) ≅
        FDModCat.piConst 3 (FDModCat.piConst 4 (𝟙_ (FDModCat ℚ H₄))))) := by
  intro H₄
  have hfin : Module.finrank ℚ (FDModCat.regular ℚ H₄) = 4 := by
    change Module.finrank ℚ (ULift.{0} H₄) = 4
    rw [(ULift.moduleEquiv (R := ℚ) (M := H₄)).finrank_eq, SweedlerFour.finrank_eq_four]
  refine ⟨inferInstance, by rw [FDModCat.character_tensorUnit, SweedlerFour.counit_g],
    by rw [FDModCat.character_tensorUnit, SweedlerFour.counit_x],
    by rw [FDModCat.character_one, hfin]; norm_num,
    ⟨regularTensorIsoPiConst (FDModCat.regular ℚ H₄) ≪≫ eqToIso (by rw [hfin])⟩,
    fun V ↦ ⟨regularTensorIsoPiConst V ≪≫ (tensorRegularIsoPiConst V).symm⟩, fun h3 ↦ ?_⟩
  obtain ⟨i⟩ := FDModCat.nonempty_iso_of_piConst_iso (by decide : 1 ≤ 3) h3
  have hch := FDModCat.character_congr_iso i SweedlerFour.g
  rw [FDModCat.character_piConst (R := ℚ), FDModCat.character_tensorUnit,
    SweedlerFour.counit_g] at hch
  have htr : FDModCat.character (FDModCat.regular ℚ H₄) SweedlerFour.g = 0 := by
    let e : ↑(FDModCat.regular ℚ H₄) ≃ₗ[ℚ] H₄ := ULift.moduleEquiv
    let g₄ : H₄ := SweedlerFour.g
    have hconj : e.conj (Algebra.lsmul ℚ ℚ (FDModCat.regular ℚ H₄) g₄) =
        Algebra.lsmul ℚ ℚ H₄ g₄ := LinearMap.ext fun _ ↦ rfl
    have h0 : (Algebra.lsmul ℚ ℚ H₄ g₄) 1 = SweedlerFour.basis 1 :=
      (mul_one g₄).trans (SweedlerFour.basis_one (R := ℚ)).symm
    have h1 : (Algebra.lsmul ℚ ℚ H₄ g₄) SweedlerFour.g = SweedlerFour.basis 0 :=
      SweedlerFour.g_mul_g.trans (SweedlerFour.basis_zero (R := ℚ)).symm
    have h2 : (Algebra.lsmul ℚ ℚ H₄ g₄) SweedlerFour.x = SweedlerFour.basis 3 :=
      SweedlerFour.g_mul_x.trans (SweedlerFour.basis_three (R := ℚ)).symm
    have h3' : (Algebra.lsmul ℚ ℚ H₄ g₄) SweedlerFour.gx = SweedlerFour.basis 2 :=
      SweedlerFour.g_mul_gx.trans (SweedlerFour.basis_two (R := ℚ)).symm
    rw [FDModCat.character_def, ← LinearMap.trace_conj' _ e, hconj,
      LinearMap.trace_eq_matrix_trace ℚ SweedlerFour.basis, Matrix.trace]
    simp only [Fin.sum_univ_four, Matrix.diag_apply, LinearMap.toMatrix_apply,
      SweedlerFour.basis_zero, SweedlerFour.basis_one, SweedlerFour.basis_two,
      SweedlerFour.basis_three]
    rw [h0, h1, h2, h3', Module.Basis.repr_self, Module.Basis.repr_self,
      Module.Basis.repr_self, Module.Basis.repr_self]; simp
  rw [htr] at hch; norm_num at hch
end ConcreteWitnesses
end HopfAlgebra
