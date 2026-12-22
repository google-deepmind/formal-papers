module

public import PaperLib.Algebra.Superalgebra.Exterior
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import TauCeti.CategoryTheory.GradedObject
public import TauCeti.CategoryTheory.GradedObject.MonObj
public import TauCeti.CategoryTheory.GradedObject.Scalar
public import TauCeti.CategoryTheory.Monoidal.CommMon

import PaperLib.CategoryTheory.Monoidal.GradedObject.SingleMonoidal
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Bicharacter-Twisted Graded Braidings and Koszul Superobjects

Multiplying the untwisted graded braiding on each summand `X i ⊗ Y j` in an `R`-linear braided
monoidal category `C` by a multiplicative bicharacter `β: I → I → Rˣ` yields a coherent
braided monoidal structure on `I`-graded objects (`PaperLib.CategoryTheory.GradedObject`),
symmetric when `C` is symmetric and `β` is skew-involutive (`β i j * β j i = 1`). Specializing to
`I = ZMod 2`, `R = ℤ`, and `Superalgebra.koszulSign` equips parity-graded objects in any
preadditive symmetric monoidal category with their canonical Koszul symmetric monoidal structure
(`PaperLib.CategoryTheory.GradedObject.SuperGradedObject`), identifying internal commutative monoid
objects in `SuperGradedObject (ModuleCat R)` with supercommutative `R`-superalgebras, proved under
standard Lean axioms.

## Main definitions

- `PaperLib.IsMulBicharacter`, `PaperLib.IsSkewInvolutiveBicharacter`: multiplicative and
  skew-involutive bicharacter mixins, closure instances, and Koszul sign instance
  `PaperLib.Superalgebra.instIsSkewInvolutiveBicharacterKoszulSign`.
- `PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding`: the `β`-twisted graded
  braiding `tensorObj X Y ≅ tensorObj Y X`.
- `PaperLib.CategoryTheory.GradedObject.BicharacterGradedObject`,
  `PaperLib.CategoryTheory.GradedObject.SuperGradedObject`: type synonyms carrying the
  bicharacter-twisted braided and Koszul symmetric monoidal category structures.
- `PaperLib.CategoryTheory.GradedObject.BicharacterGradedObject.homMul`,
  `PaperLib.CategoryTheory.GradedObject.BicharacterGradedObject.homOne`,
  `PaperLib.CategoryTheory.GradedObject.SuperGradedObject.binaryCofanIsColimit`: homogeneous
  algebra operations and binary coproducts in `CommMon (SuperGradedObject C)`.
- `PaperLib.Superalgebra.gradedAlgebraPiece`, `PaperLib.Superalgebra.gradedAlgebraSuperObj`,
  `PaperLib.Superalgebra.gradedAlgebraSuperMonObj`,
  `PaperLib.Superalgebra.gradedAlgebraSuperCommMon`,
  `PaperLib.Superalgebra.exteriorProdSuperCommMon`: internal monoid realization of
  `ZMod 2`-graded `R`-algebras in `SuperGradedObject (ModuleCat R)`.

## Main results

- `PaperLib.IsMulBicharacter.map_zero_left`, `PaperLib.IsMulBicharacter.map_zero_right`,
  `PaperLib.IsSkewInvolutiveBicharacter.map_swap_eq_inv`,
  `PaperLib.Superalgebra.exists_not_isMulBicharacter_zmod2`,
  `PaperLib.Superalgebra.exists_isMulBicharacter_not_isSkewInvolutive`: zero normalizations and
  non-vacuity/separation witnesses.
- `PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding_one`,
  `PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding_naturality_left`,
  `PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding_naturality_right`,
  `PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding_hexagon_forward`,
  `PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding_hexagon_reverse`,
  `PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding_symmetry`: naturality, hexagon
  coherence, and involutivity of `twistedBraiding`.
- `PaperLib.CategoryTheory.GradedObject.BicharacterGradedObject.isCommMonObj_iff_homogeneous`,
  `PaperLib.CategoryTheory.GradedObject.SuperGradedObject.isCommMonObj_iff_homogeneous`: exact
  homogeneous characterizations of internal commutative monoid objects.
- `PaperLib.Superalgebra.isCommMonObj_gradedAlgebraSuperObj_iff_isSuperCommutative`: exact
  equivalence between `IsCommMonObj` in `SuperGradedObject (ModuleCat R)` and
  `Superalgebra.IsSuperCommutative`.
- `PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding_koszulSign_single_one_ne_braiding`,
  `PaperLib.Superalgebra.not_isCommMonObj_untwisted_exteriorProd`,
  `PaperLib.Superalgebra.isCommMonObj_super_and_not_untwisted_exteriorProd_int`: `[Nontrivial]`
  and `(2: R) ≠ 0` separation witnesses against the untwisted grading.

## Implementation notes

- coherence, symmetry, internal commutative monoids, and
  bicharacter separation witnesses.
- `ModuleCat R` graded-algebra equivalence
  `isCommMonObj_gradedAlgebraSuperObj_iff_isSuperCommutative` and odd/exterior separation witnesses.
- `BicharacterGradedObject` and `SuperGradedObject` reuse Day convolution on `GradedObject` via
  `@[expose]` type synonyms and typeclass instances so morphisms, tensors, and braidings remain
  definitionally compatible across modules.

## References

- C. Carmeli, L. Caston, and R. Fioresi (2011), *Mathematical Foundations of Supersymmetry*,
  EMS Series of Lectures in Mathematics, EMS Press, `doi:10.4171/097`.
- P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik (2015), *Tensor Categories*, Mathematical
  Surveys and Monographs 205, American Mathematical Society, `doi:10.1090/surv/205`,
  `ISBN 978-1-4704-3441-0`.
- C. Kassel (1995), *Quantum Groups*, Graduate Texts in Mathematics 155, Springer-Verlag,
  `doi:10.1007/978-1-4612-0783-2`, `ISBN 0-387-94370-6`.
- M. Scheunert (1979), *The Theory of Lie Superalgebras*, Lecture Notes in Mathematics 716,
  Springer, `doi:10.1007/bfb0070929`.
- V. S. Varadarajan (2004), *Supersymmetry for Mathematicians: An Introduction*, Courant Lecture
  Notes in Mathematics 11, American Mathematical Society, `doi:10.1090/cln/011`.
* Valiollah Khalili, *Double derivations of $n-$Hom-Lie color algebras*, arXiv:2110.05844 (2021)
  (source licensed under CC BY 4.0).

## Tags

Koszul sign, braided monoidal category, symmetric monoidal category, bicharacter, graded object,
superalgebra, supercommutative
-/

public section

open CategoryTheory Category Limits
open MonoidalCategory hiding whiskerLeft whiskerRight tensorHom_comp_tensorHom
open CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal
open scoped MonObj
open Superalgebra

namespace PaperLib

/-! ### 1. Multiplicative and skew-involutive bicharacters -/

/-- A unit-valued map `β : I → I → Rˣ` on an additive monoid `I` with values in the units of a
monoid `R` is a multiplicative bicharacter if it is additive-to-multiplicative in each variable. -/
class IsMulBicharacter {I R : Type*} [AddMonoid I] [Monoid R] (β : I → I → Rˣ) : Prop where
  /-- Multiplicativity in the first grading argument. -/
  map_add_left : ∀ i i' j : I, β (i + i') j = β i j * β i' j
  /-- Multiplicativity in the second grading argument. -/
  map_add_right : ∀ i j j' : I, β i (j + j') = β i j * β i j'

/-- Unfolding equivalence for `IsMulBicharacter β` into left and right multiplicativity. -/
@[grind =]
theorem isMulBicharacter_iff {I R : Type*} [AddMonoid I] [Monoid R] {β : I → I → Rˣ} :
    IsMulBicharacter β ↔
      (∀ i i' j : I, β (i + i') j = β i j * β i' j) ∧
        ∀ i j j' : I, β i (j + j') = β i j * β i j' :=
  ⟨fun h ↦ ⟨h.map_add_left, h.map_add_right⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A multiplicative bicharacter `β : I → I → Rˣ` is skew-involutive when
`β i j * β j i = 1` for all `i, j : I`. -/
class IsSkewInvolutiveBicharacter {I R : Type*} [AddMonoid I] [Monoid R]
    (β : I → I → Rˣ) : Prop extends IsMulBicharacter β where
  /-- Skew-involutivity under swapping the two grading arguments. -/
  mul_swap : ∀ i j : I, β i j * β j i = 1

/-- Unfolding equivalence for `IsSkewInvolutiveBicharacter β` into `IsMulBicharacter β` and
skew-involutivity `β i j * β j i = 1`. -/
@[grind =]
theorem isSkewInvolutiveBicharacter_iff {I R : Type*} [AddMonoid I] [Monoid R]
    {β : I → I → Rˣ} :
    IsSkewInvolutiveBicharacter β ↔ IsMulBicharacter β ∧ ∀ i j : I, β i j * β j i = 1 :=
  ⟨fun h ↦ ⟨h.toIsMulBicharacter, h.mul_swap⟩,
    fun ⟨h₁, h₂⟩ ↦ { h₁ with mul_swap := h₂ }⟩

namespace IsMulBicharacter
section AddMonoid
variable {I R : Type*} [AddMonoid I] [Monoid R] (β : I → I → Rˣ) [IsMulBicharacter β]
/-- Every multiplicative bicharacter is automatically normalized to `1` in `0` on the left. -/
theorem map_zero_left (j : I) : β 0 j = 1 :=
  mul_left_cancel (((zero_add (0 : I) ▸ map_add_left (β := β) 0 0 j).symm).trans
    (mul_one (β 0 j)).symm)

/-- Every multiplicative bicharacter is automatically normalized to `1` in `0` on the right. -/
theorem map_zero_right (i : I) : β i 0 = 1 :=
  mul_left_cancel (((zero_add (0 : I) ▸ map_add_right (β := β) i 0 0).symm).trans
    (mul_one (β i 0)).symm)
end AddMonoid

section Closure
variable {I R : Type*} [AddMonoid I]
/-- The constant unit bicharacter `1 : I → I → Rˣ` is skew-involutive. -/
instance instOne [Monoid R] : IsSkewInvolutiveBicharacter (1 : I → I → Rˣ) where
  map_add_left _ _ _ := (mul_one 1).symm
  map_add_right _ _ _ := (mul_one 1).symm
  mul_swap _ _ := mul_one 1

/-- The constant function `fun _ _ ↦ 1` is a skew-involutive multiplicative bicharacter. -/
instance instConstOne [Monoid R] :
    IsSkewInvolutiveBicharacter (fun _ _ : I ↦ (1 : Rˣ)) := instOne

/-- Pointwise product of multiplicative bicharacters over a commutative monoid `R`. -/
instance instMul [CommMonoid R] (β₁ β₂ : I → I → Rˣ)
    [IsMulBicharacter β₁] [IsMulBicharacter β₂] : IsMulBicharacter (β₁ * β₂) where
  map_add_left i i' j := by
    simp only [Pi.mul_apply, map_add_left (β := β₁), map_add_left (β := β₂)]
    exact _root_.mul_mul_mul_comm _ _ _ _
  map_add_right i j j' := by
    simp only [Pi.mul_apply, map_add_right (β := β₁), map_add_right (β := β₂)]
    exact _root_.mul_mul_mul_comm _ _ _ _

/-- Pointwise inverse of a multiplicative bicharacter over a commutative monoid `R`. -/
instance instInv [CommMonoid R] (β : I → I → Rˣ) [IsMulBicharacter β] :
    IsMulBicharacter β⁻¹ where
  map_add_left i i' j := by simp only [Pi.inv_apply, map_add_left (β := β), mul_inv]
  map_add_right i j j' := by simp only [Pi.inv_apply, map_add_right (β := β), mul_inv]

/-- Pointwise product of skew-involutive bicharacters over a commutative monoid `R`. -/
instance instSkewInvolutiveMul [CommMonoid R] (β₁ β₂ : I → I → Rˣ)
    [IsSkewInvolutiveBicharacter β₁] [IsSkewInvolutiveBicharacter β₂] :
    IsSkewInvolutiveBicharacter (β₁ * β₂) where
  mul_swap i j := by
    simp only [Pi.mul_apply]
    rw [_root_.mul_mul_mul_comm, IsSkewInvolutiveBicharacter.mul_swap,
      IsSkewInvolutiveBicharacter.mul_swap, mul_one]

/-- Pointwise inverse of a skew-involutive bicharacter over a commutative monoid `R`. -/
instance instSkewInvolutiveInv [CommMonoid R] (β : I → I → Rˣ)
    [IsSkewInvolutiveBicharacter β] : IsSkewInvolutiveBicharacter β⁻¹ where
  mul_swap i j := by
    simp only [Pi.inv_apply, ← mul_inv, IsSkewInvolutiveBicharacter.mul_swap, inv_one]
end Closure
end IsMulBicharacter

namespace IsSkewInvolutiveBicharacter
/-- Swapping arguments of a skew-involutive bicharacter inverts the unit value. -/
theorem map_swap_eq_inv {I R : Type*} [AddMonoid I] [Monoid R] (β : I → I → Rˣ)
    [IsSkewInvolutiveBicharacter β] (i j : I) : β j i = (β i j)⁻¹ :=
  eq_inv_of_mul_eq_one_right (mul_swap i j)
end IsSkewInvolutiveBicharacter

namespace Superalgebra
/-- The Koszul sign `Superalgebra.koszulSign : ZMod 2 → ZMod 2 → ℤˣ` is a skew-involutive
multiplicative bicharacter (and hence an `IsMulBicharacter`). -/
instance instIsSkewInvolutiveBicharacterKoszulSign :
    IsSkewInvolutiveBicharacter koszulSign where
  map_add_left := koszulSign_add_left
  map_add_right := koszulSign_add_right
  mul_swap i j := by rw [koszulSign_comm j i, koszulSign_mul_self]

/-- Non-vacuity witness: there exists a `ℤˣ`-valued pairing on `ZMod 2` that is not a
multiplicative bicharacter (specifically the constant `-1` map). -/
theorem exists_not_isMulBicharacter_zmod2 :
    ∃ f : ZMod 2 → ZMod 2 → ℤˣ, ¬ IsMulBicharacter f :=
  ⟨fun _ _ ↦ -1, fun _ ↦ absurd (congrArg Units.val
    (IsMulBicharacter.map_zero_left (fun _ _ : ZMod 2 ↦ (-1 : ℤˣ)) 0)) (by decide)⟩

/-- Non-vacuity witness separating `IsSkewInvolutiveBicharacter` from `IsMulBicharacter` on
`ZMod 2 × ZMod 2`. -/
theorem exists_isMulBicharacter_not_isSkewInvolutive :
    ∃ β : (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) → ℤˣ,
      IsMulBicharacter β ∧ ¬ IsSkewInvolutiveBicharacter β := by
  refine ⟨fun x y ↦ koszulSign x.1 y.2, ⟨fun x x' y ↦ koszulSign_add_left x.1 x'.1 y.2,
    fun x y y' ↦ koszulSign_add_right x.1 y.2 y'.2⟩, fun hskew ↦ ?_⟩
  have hswap := hskew.mul_swap (1, 0) (0, 1)
  rw [koszulSign_one_one, koszulSign_zero_left, _root_.mul_one] at hswap
  exact absurd (congrArg Units.val hswap) (by decide)
end Superalgebra

/-! ### 2. Bicharacter-twisted graded braiding, hexagons, and symmetry -/

namespace CategoryTheory
/-- Every preadditive monoidal category (`[MonoidalPreadditive C]`) is canonically `ℤ`-linear
monoidal with respect to `Linear.preadditiveIntLinear`. -/
scoped instance instMonoidalLinearInt (C : Type*) [Category* C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] : MonoidalLinear ℤ C where
  whiskerLeft_smul X _ _ r f := whiskerLeft_zsmul r X f
  smul_whiskerRight r _ _ f X := zsmul_whiskerRight r f X
end CategoryTheory

namespace CategoryTheory.GradedObject.Monoidal
section TwistedBraiding
variable {I R C : Type*} [AddCommMonoid I] [Semiring R] [Category* C]
  [MonoidalCategory C] [Preadditive C] [Linear R C] [BraidedCategory C]
/-- The `β`-twisted graded braiding `tensorObj X Y ≅ tensorObj Y X` of `I`-graded objects in an
`R`-linear braided monoidal category `C`, obtained by composing `scaleTensorIso` with `braiding`. -/
@[expose] noncomputable def twistedBraiding (β : I → I → Rˣ) (X Y : GradedObject I C)
    [HasTensor X Y] [HasTensor Y X] : tensorObj X Y ≅ tensorObj Y X :=
  scaleTensorIso X Y (fun i j ↦ β i j) ≪≫ braiding X Y

/-- Definitional unfolding of `twistedBraiding β X Y`. -/
theorem twistedBraiding_def (β : I → I → Rˣ) (X Y : GradedObject I C)
    [HasTensor X Y] [HasTensor Y X] :
    twistedBraiding β X Y = scaleTensorIso X Y (fun i j ↦ β i j) ≪≫ braiding X Y := rfl

/-- Forward morphism of `twistedBraiding β X Y` as `scaleTensorObj` followed by
`(braiding X Y).hom`. -/
theorem twistedBraiding_hom (β : I → I → Rˣ) (X Y : GradedObject I C)
    [HasTensor X Y] [HasTensor Y X] :
    (twistedBraiding β X Y).hom =
      scaleTensorObj X Y (fun i j ↦ (β i j : R)) ≫ (braiding X Y).hom := by
  rw [twistedBraiding_def, Iso.trans_hom, scaleTensorIso_hom]

/-- Inverse morphism of `twistedBraiding β X Y` as `(braiding X Y).inv` followed by inverse scaling.
-/
theorem twistedBraiding_inv (β : I → I → Rˣ) (X Y : GradedObject I C)
    [HasTensor X Y] [HasTensor Y X] :
    (twistedBraiding β X Y).inv =
      (braiding X Y).inv ≫ scaleTensorObj X Y (fun i j ↦ (((β i j)⁻¹ : Rˣ) : R)) := by
  rw [twistedBraiding_def, Iso.trans_inv, scaleTensorIso_inv]

/-- Summand action of `(twistedBraiding β X Y).hom` on `X i ⊗ Y j` in degree `n = i + j`. -/
@[reassoc (attr := simp)]
lemma ιTensorObj_twistedBraiding_hom (β : I → I → Rˣ) (X Y : GradedObject I C)
    [HasTensor X Y] [HasTensor Y X] (i j n : I) (h : i + j = n) :
    ιTensorObj X Y i j n h ≫ (twistedBraiding β X Y).hom n =
      (β i j : R) • ((β_ (X i) (Y j)).hom ≫
        ιTensorObj Y X j i n (by rw [add_comm, h])) := by
  rw [twistedBraiding_hom]
  dsimp only [categoryOfGradedObjects_comp, braiding]
  rw [ι_scaleTensorObj_assoc, Linear.smul_comp, ι_tensorObjDesc]

/-- Summand action of `(twistedBraiding β X Y).inv` on `Y j ⊗ X i` in degree `n = j + i`. -/
@[reassoc (attr := simp)]
lemma ιTensorObj_twistedBraiding_inv (β : I → I → Rˣ) (X Y : GradedObject I C)
    [HasTensor X Y] [HasTensor Y X] (i j n : I) (h : j + i = n) :
    ιTensorObj Y X j i n h ≫ (twistedBraiding β X Y).inv n =
      (((β i j)⁻¹ : Rˣ) : R) • ((β_ (X i) (Y j)).inv ≫
        ιTensorObj X Y i j n (by rw [add_comm, h])) := by
  rw [twistedBraiding_inv]
  dsimp only [categoryOfGradedObjects_comp, braiding]
  rw [ι_tensorObjDesc_assoc, assoc, ι_scaleTensorObj, Linear.comp_smul]

/-- Twisting by the trivial bicharacter `1` recovers Mathlib's untwisted graded braiding. -/
@[simp]
lemma twistedBraiding_one (X Y : GradedObject I C) [HasTensor X Y] [HasTensor Y X] :
    twistedBraiding (1 : I → I → Rˣ) X Y = braiding X Y := by
  ext : 1
  rw [twistedBraiding_hom]
  change scaleTensorObj X Y (fun _ _ ↦ (1 : R)) ≫ (braiding X Y).hom = (braiding X Y).hom
  rw [scaleTensorObj_one, id_comp]

/-- Naturality of `twistedBraiding` in its first graded object argument. -/
@[reassoc]
lemma twistedBraiding_naturality_left (β : I → I → Rˣ) {X Y : GradedObject I C}
    (f : X ⟶ Y) (Z : GradedObject I C)
    [HasTensor Y Z] [HasTensor Z Y] [HasTensor X Z] [HasTensor Z X] :
    whiskerRight f Z ≫ (twistedBraiding β Y Z).hom =
      (twistedBraiding β X Z).hom ≫ whiskerLeft Z f := by
  rw [twistedBraiding_hom, twistedBraiding_hom, tensorHom_scaleTensorObj_assoc,
    braiding_naturality_left, assoc]

/-- Naturality of `twistedBraiding` in its second graded object argument. -/
@[reassoc]
lemma twistedBraiding_naturality_right (β : I → I → Rˣ) (X : GradedObject I C)
    {Y Z : GradedObject I C} (f : Y ⟶ Z)
    [HasTensor X Y] [HasTensor Y X] [HasTensor X Z] [HasTensor Z X] :
    whiskerLeft X f ≫ (twistedBraiding β X Z).hom =
      (twistedBraiding β X Y).hom ≫ whiskerRight f X := by
  rw [twistedBraiding_hom, twistedBraiding_hom, tensorHom_scaleTensorObj_assoc,
    braiding_naturality_right, assoc]
end TwistedBraiding

section WhiskerBraidingHelpers
variable {I C : Type*} [AddCommMonoid I] [Category* C] [MonoidalCategory C] [BraidedCategory C]
private lemma ιTensorObj₃'_whiskerRight_braiding_hom (X Y Z : GradedObject I C)
    [HasTensor X Y] [HasTensor Y X] [HasTensor (tensorObj X Y) Z] [HasTensor (tensorObj Y X) Z]
    (i₁ i₂ i₃ k : I) (h : i₁ + i₂ + i₃ = k) :
    ιTensorObj₃' X Y Z i₁ i₂ i₃ k h ≫ whiskerRight (braiding X Y).hom Z k =
      ((β_ (X i₁) (Y i₂)).hom ▷ Z i₃) ≫
        ιTensorObj₃' Y X Z i₂ i₁ i₃ k (by rw [add_comm i₂ i₁, h]) := by
  rw [ιTensorObj₃'_eq X Y Z i₁ i₂ i₃ k h _ rfl, assoc, ι_tensorHom,
    categoryOfGradedObjects_id, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, id_comp]
  dsimp only [braiding]
  rw [ι_tensorObjDesc, MonoidalCategory.comp_tensor_id, assoc,
    MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id,
    ← ιTensorObj₃'_eq Y X Z i₂ i₁ i₃ k
      (by rw [add_comm i₂ i₁, h]) (i₁ + i₂) (add_comm i₂ i₁)]

private lemma ιTensorObj₃_whiskerLeft_braiding_hom (X Y Z : GradedObject I C)
    [HasTensor Y Z] [HasTensor Z Y] [HasTensor X (tensorObj Y Z)] [HasTensor X (tensorObj Z Y)]
    (i₁ i₂ i₃ k : I) (h : i₁ + i₂ + i₃ = k) :
    ιTensorObj₃ X Y Z i₁ i₂ i₃ k h ≫ whiskerLeft X (braiding Y Z).hom k =
      (X i₁ ◁ (β_ (Y i₂) (Z i₃)).hom) ≫
        ιTensorObj₃ X Z Y i₁ i₃ i₂ k
          (by rw [add_assoc, add_comm i₃ i₂, ← add_assoc, h]) := by
  rw [ιTensorObj₃_eq X Y Z i₁ i₂ i₃ k h _ rfl, assoc, ι_tensorHom,
    categoryOfGradedObjects_id, ← MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, id_comp]
  dsimp only [braiding]
  rw [ι_tensorObjDesc, MonoidalCategory.id_tensor_comp, assoc,
    MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom,
    ← ιTensorObj₃_eq X Z Y i₁ i₃ i₂ k
      (by rw [add_assoc, add_comm i₃ i₂, ← add_assoc, h]) (i₂ + i₃) (add_comm i₃ i₂)]
end WhiskerBraidingHelpers

section HexagonForward
variable {I R C : Type*} [AddCommMonoid I] [Semiring R] [Category* C]
  [MonoidalCategory C] [Preadditive C] [Linear R C]
  [MonoidalPreadditive C] [MonoidalLinear R C] [BraidedCategory C]
/-- Forward hexagon identity for `twistedBraiding β` with the untwisted Day convolution associator
when `β` is a multiplicative bicharacter. -/
lemma twistedBraiding_hexagon_forward (β : I → I → Rˣ) [IsMulBicharacter β]
    (X Y Z : GradedObject I C)
    [HasTensor X Y] [HasTensor Y X] [HasTensor Y Z] [HasTensor Z X] [HasTensor X Z]
    [HasTensor (tensorObj X Y) Z] [HasTensor X (tensorObj Y Z)]
    [HasTensor (tensorObj Y Z) X] [HasTensor Y (tensorObj Z X)]
    [HasTensor (tensorObj Y X) Z] [HasTensor Y (tensorObj X Z)]
    [HasGoodTensor₁₂Tensor X Y Z] [HasGoodTensorTensor₂₃ X Y Z]
    [HasGoodTensor₁₂Tensor Y Z X] [HasGoodTensorTensor₂₃ Y Z X]
    [HasGoodTensor₁₂Tensor Y X Z] [HasGoodTensorTensor₂₃ Y X Z] :
    (associator X Y Z).hom ≫ (twistedBraiding β X (tensorObj Y Z)).hom ≫
        (associator Y Z X).hom =
      whiskerRight (twistedBraiding β X Y).hom Z ≫ (associator Y X Z).hom ≫
        whiskerLeft Y (twistedBraiding β X Z).hom := by
  have hwR : whiskerRight (twistedBraiding β X Y).hom Z =
      tensorHom (scaleTensorObj X Y (fun i j ↦ (β i j : R))) (𝟙 Z) ≫
        whiskerRight (braiding X Y).hom Z := by
    rw [_root_.CategoryTheory.GradedObject.Monoidal.whiskerRight,
      _root_.CategoryTheory.GradedObject.Monoidal.whiskerRight,
      tensorHom_comp_tensorHom, comp_id, ← twistedBraiding_hom]
  have hwL : whiskerLeft Y (twistedBraiding β X Z).hom =
      tensorHom (𝟙 Y) (scaleTensorObj X Z (fun i j ↦ (β i j : R))) ≫
        whiskerLeft Y (braiding X Z).hom := by
    rw [_root_.CategoryTheory.GradedObject.Monoidal.whiskerLeft,
      _root_.CategoryTheory.GradedObject.Monoidal.whiskerLeft,
      tensorHom_comp_tensorHom, comp_id, ← twistedBraiding_hom]
  ext k i₁ i₂ i₃ h
  have hhex := congrArg (ιTensorObj₃' X Y Z i₁ i₂ i₃ k h ≫ ·)
    (congrFun (hexagon_forward X Y Z) k)
  dsimp only [categoryOfGradedObjects_comp] at hhex ⊢
  conv_lhs =>
    rw [twistedBraiding_hom]
    dsimp only [categoryOfGradedObjects_comp]
    rw [assoc, ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃_scaleTensorObj_assoc,
      Linear.smul_comp, Linear.comp_smul, ← ιTensorObj₃'_associator_hom_assoc, hhex]
  conv_rhs =>
    rw [hwR, hwL]
    dsimp only [categoryOfGradedObjects_comp]
    rw [assoc, ιTensorObj₃'_tensorHom_scaleTensorObj_assoc, Linear.smul_comp,
      reassoc_of% (ιTensorObj₃'_whiskerRight_braiding_hom X Y Z i₁ i₂ i₃ k h),
      ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃_tensorHom_scaleTensorObj_assoc,
      Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul,
      ← ιTensorObj₃'_associator_hom_assoc,
      ← reassoc_of% (ιTensorObj₃'_whiskerRight_braiding_hom X Y Z i₁ i₂ i₃ k h)]
  rw [congrArg (fun u : Rˣ ↦ (u : R)) (IsMulBicharacter.map_add_right (β := β) i₁ i₂ i₃),
    Units.val_mul]
end HexagonForward

section HexagonReverse
variable {I R C : Type*} [AddCommMonoid I] [CommSemiring R] [Category* C]
  [MonoidalCategory C] [Preadditive C] [Linear R C]
  [MonoidalPreadditive C] [MonoidalLinear R C] [BraidedCategory C]
/-- Reverse hexagon identity for `twistedBraiding β` with the untwisted Day convolution associator
when `β` is a multiplicative bicharacter valued in a commutative semiring `R`. -/
lemma twistedBraiding_hexagon_reverse (β : I → I → Rˣ) [IsMulBicharacter β]
    (X Y Z : GradedObject I C)
    [HasTensor X Y] [HasTensor Y Z] [HasTensor Z X] [HasTensor Z Y] [HasTensor X Z]
    [HasTensor (tensorObj X Y) Z] [HasTensor X (tensorObj Y Z)]
    [HasTensor Z (tensorObj X Y)] [HasTensor (tensorObj Z X) Y]
    [HasTensor X (tensorObj Z Y)] [HasTensor (tensorObj X Z) Y]
    [HasGoodTensor₁₂Tensor X Y Z] [HasGoodTensorTensor₂₃ X Y Z]
    [HasGoodTensor₁₂Tensor Z X Y] [HasGoodTensorTensor₂₃ Z X Y]
    [HasGoodTensor₁₂Tensor X Z Y] [HasGoodTensorTensor₂₃ X Z Y] :
    (associator X Y Z).inv ≫ (twistedBraiding β (tensorObj X Y) Z).hom ≫
        (associator Z X Y).inv =
      whiskerLeft X (twistedBraiding β Y Z).hom ≫ (associator X Z Y).inv ≫
        whiskerRight (twistedBraiding β X Z).hom Y := by
  have hwL : whiskerLeft X (twistedBraiding β Y Z).hom =
      tensorHom (𝟙 X) (scaleTensorObj Y Z (fun i j ↦ (β i j : R))) ≫
        whiskerLeft X (braiding Y Z).hom := by
    rw [_root_.CategoryTheory.GradedObject.Monoidal.whiskerLeft,
      _root_.CategoryTheory.GradedObject.Monoidal.whiskerLeft,
      tensorHom_comp_tensorHom, comp_id, ← twistedBraiding_hom]
  have hwR : whiskerRight (twistedBraiding β X Z).hom Y =
      tensorHom (scaleTensorObj X Z (fun i j ↦ (β i j : R))) (𝟙 Y) ≫
        whiskerRight (braiding X Z).hom Y := by
    rw [_root_.CategoryTheory.GradedObject.Monoidal.whiskerRight,
      _root_.CategoryTheory.GradedObject.Monoidal.whiskerRight,
      tensorHom_comp_tensorHom, comp_id, ← twistedBraiding_hom]
  ext k i₁ i₂ i₃ h
  have hhex := congrArg (ιTensorObj₃ X Y Z i₁ i₂ i₃ k h ≫ ·)
    (congrFun (hexagon_reverse X Y Z) k)
  dsimp only [categoryOfGradedObjects_comp] at hhex ⊢
  conv_lhs =>
    rw [twistedBraiding_hom]
    dsimp only [categoryOfGradedObjects_comp]
    rw [assoc, ιTensorObj₃_associator_inv_assoc, ιTensorObj₃'_scaleTensorObj_assoc,
      Linear.smul_comp, Linear.comp_smul, ← ιTensorObj₃_associator_inv_assoc, hhex]
  conv_rhs =>
    rw [hwL, hwR]
    dsimp only [categoryOfGradedObjects_comp]
    rw [assoc, ιTensorObj₃_tensorHom_scaleTensorObj_assoc, Linear.smul_comp,
      reassoc_of% (ιTensorObj₃_whiskerLeft_braiding_hom X Y Z i₁ i₂ i₃ k h),
      ιTensorObj₃_associator_inv_assoc, ιTensorObj₃'_tensorHom_scaleTensorObj_assoc,
      Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul,
      ← ιTensorObj₃_associator_inv_assoc,
      ← reassoc_of% (ιTensorObj₃_whiskerLeft_braiding_hom X Y Z i₁ i₂ i₃ k h)]
  rw [congrArg (fun u : Rˣ ↦ (u : R)) (IsMulBicharacter.map_add_left (β := β) i₁ i₂ i₃),
    Units.val_mul, mul_comm (β i₁ i₃ : R) (β i₂ i₃ : R)]
end HexagonReverse

section Symmetry
variable {I R C : Type*} [AddCommMonoid I] [Semiring R] [Category* C]
  [MonoidalCategory C] [Preadditive C] [Linear R C] [SymmetricCategory C]
/-- In a symmetric monoidal category `C`, `(twistedBraiding β X Y).hom ≫
(twistedBraiding β Y X).hom` scales each `(i, j)`-summand by `β i j * β j i`. -/
@[reassoc]
lemma ιTensorObj_twistedBraiding_comp (β : I → I → Rˣ) (X Y : GradedObject I C)
    [HasTensor X Y] [HasTensor Y X] (i j n : I) (h : i + j = n) :
    ιTensorObj X Y i j n h ≫ ((twistedBraiding β X Y).hom ≫ (twistedBraiding β Y X).hom) n =
      ((β i j * β j i : Rˣ) : R) • ιTensorObj X Y i j n h := by
  dsimp only [categoryOfGradedObjects_comp]
  rw [ιTensorObj_twistedBraiding_hom_assoc, Linear.smul_comp, assoc,
    ιTensorObj_twistedBraiding_hom, Linear.comp_smul, smul_smul,
    SymmetricCategory.symmetry_assoc, Units.val_mul]

/-- When `C` is symmetric and `β` is skew-involutive, `twistedBraiding β` is involutive. -/
@[reassoc (attr := simp)]
lemma twistedBraiding_symmetry (β : I → I → Rˣ) [IsSkewInvolutiveBicharacter β]
    (X Y : GradedObject I C) [HasTensor X Y] [HasTensor Y X] :
    (twistedBraiding β X Y).hom ≫ (twistedBraiding β Y X).hom = 𝟙 _ := by
  ext n i j h
  rw [ιTensorObj_twistedBraiding_comp, IsSkewInvolutiveBicharacter.mul_swap, Units.val_one,
    one_smul, categoryOfGradedObjects_id, comp_id]
end Symmetry
end CategoryTheory.GradedObject.Monoidal

/-! ### 3. Type synonyms `BicharacterGradedObject` and `SuperGradedObject` -/

namespace CategoryTheory.GradedObject
/-- Type synonym for `GradedObject I C` equipped with Day convolution and the `β`-twisted braiding
`Monoidal.twistedBraiding β`. -/
@[expose]
def BicharacterGradedObject {I R : Type*} [Monoid R] (_β : I → I → Rˣ) (C : Type*) : Type _ :=
  GradedObject I C

/-- The Koszul category of superobjects `Super(C)`: `ZMod 2`-graded objects in `C` equipped with
Day convolution and the Koszul braiding `Monoidal.twistedBraiding Superalgebra.koszulSign`. -/
@[expose]
def SuperGradedObject (C : Type*) : Type _ :=
  BicharacterGradedObject koszulSign C

namespace BicharacterGradedObject
/-- View an object of `BicharacterGradedObject β C` as its underlying `GradedObject I C`. -/
abbrev toGraded {I R : Type*} [Monoid R] {β : I → I → Rˣ} {C : Type*}
    (X : BicharacterGradedObject β C) : GradedObject I C := X

section Category
variable {I R : Type*} [Monoid R] (β : I → I → Rˣ) (C : Type*) [Category* C]
/-- Pointwise category structure on `BicharacterGradedObject β C`. -/
instance instCategory : Category (BicharacterGradedObject β C) :=
  inferInstanceAs (Category (GradedObject I C))

/-- Pointwise preadditive structure on `BicharacterGradedObject β C`. -/
instance instPreadditive [Preadditive C] :
    Preadditive (BicharacterGradedObject β C) :=
  inferInstanceAs (Preadditive (GradedObject I C))

/-- Pointwise `S`-linear structure on `BicharacterGradedObject β C`. -/
instance instLinear {S : Type*} [Semiring S] [Preadditive C] [Linear S C] :
    Linear S (BicharacterGradedObject β C) :=
  inferInstanceAs (Linear S (GradedObject I C))
end Category

section Monoidal
variable {I R : Type*} [AddMonoid I] [Monoid R] (β : I → I → Rˣ) (C : Type*) [Category* C]
  [MonoidalCategory C] [∀ (X₁ X₂ : GradedObject I C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [DecidableEq I] [HasInitial C]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
/-- Untwisted Day convolution monoidal structure on `BicharacterGradedObject β C`. -/
noncomputable instance instMonoidalCategory :
    MonoidalCategory (BicharacterGradedObject β C) :=
  inferInstanceAs (MonoidalCategory (GradedObject I C))
variable {β C}
/-- Underlying `MonObj` structure on `toGraded X`. -/
@[instance_reducible]
def instMonObjToGraded (X : BicharacterGradedObject β C) [MonObj X] :
    MonObj (toGraded X) := ‹MonObj X›
attribute [local instance] instMonObjToGraded
/-- Assembling homogeneous multiplications and unit into a monoid object in
`BicharacterGradedObject β C`. -/
noncomputable abbrev monObjOfHomogeneous
    (X : BicharacterGradedObject β C) (one : 𝟙_ C ⟶ X 0)
    (mul : ∀ i j, X i ⊗ X j ⟶ X (i + j))
    (one_mul : ∀ n,
      (one ▷ X n) ≫ mul 0 n = (λ_ (X n)).hom ≫ eqToHom (congrArg X (zero_add n).symm))
    (mul_one : ∀ n,
      (X n ◁ one) ≫ mul n 0 = (ρ_ (X n)).hom ≫ eqToHom (congrArg X (add_zero n).symm))
    (mul_assoc : ∀ i j k, (mul i j ▷ X k) ≫ mul (i + j) k =
      (α_ _ _ _).hom ≫ (X i ◁ mul j k) ≫ mul i (j + k) ≫
        eqToHom (congrArg X (add_assoc i j k).symm)) : MonObj X :=
  _root_.CategoryTheory.GradedObject.monObjOfHomogeneous
    (toGraded X) one mul one_mul mul_one mul_assoc

/-- Homogeneous multiplication extracted from a monoid object in `BicharacterGradedObject β C`. -/
@[expose] noncomputable def homMul (X : BicharacterGradedObject β C) [MonObj X] (i j : I) :
    X i ⊗ X j ⟶ X (i + j) :=
  _root_.CategoryTheory.GradedObject.Monoidal.ιTensorObj
    (toGraded X) (toGraded X) i j (i + j) rfl ≫ μ[toGraded X] (i + j)

/-- Definitional unfolding of `homMul X i j`. -/
theorem homMul_def (X : BicharacterGradedObject β C) [MonObj X] (i j : I) :
    homMul X i j =
      _root_.CategoryTheory.GradedObject.Monoidal.ιTensorObj
        (toGraded X) (toGraded X) i j (i + j) rfl ≫
        μ[toGraded X] (i + j) := rfl

/-- Compatibility of `homMul X i j` with the homogeneous multiplication `(Mon.mk (toGraded X)).mul`.
-/
theorem homMul_eq_mon_mul (X : BicharacterGradedObject β C) [MonObj X] (i j : I) :
    homMul X i j = (Mon.mk (toGraded X)).mul i j := ((Mon.mk (toGraded X)).mul_eq i j).symm

/-- Degree-zero unit morphism extracted from a monoid object in `BicharacterGradedObject β C`. -/
@[expose] noncomputable def homOne (X : BicharacterGradedObject β C) [MonObj X] : 𝟙_ C ⟶ X 0 :=
  (_root_.CategoryTheory.GradedObject.Monoidal.tensorUnit₀ (C := C)).inv ≫ η[toGraded X] 0

/-- Definitional unfolding of `homOne X`. -/
theorem homOne_def (X : BicharacterGradedObject β C) [MonObj X] :
    homOne X =
      (_root_.CategoryTheory.GradedObject.Monoidal.tensorUnit₀ (C := C)).inv ≫
        η[toGraded X] 0 := rfl

/-- Extracting `homMul` from `monObjOfHomogeneous` recovers the given homogeneous multiplication
`mul i j`. -/
lemma homMul_monObjOfHomogeneous
    (X : BicharacterGradedObject β C) (one : 𝟙_ C ⟶ X 0)
    (mul : ∀ i j, X i ⊗ X j ⟶ X (i + j))
    (one_mul : ∀ n,
      (one ▷ X n) ≫ mul 0 n = (λ_ (X n)).hom ≫ eqToHom (congrArg X (zero_add n).symm))
    (mul_one : ∀ n,
      (X n ◁ one) ≫ mul n 0 = (ρ_ (X n)).hom ≫ eqToHom (congrArg X (add_zero n).symm))
    (mul_assoc : ∀ i j k, (mul i j ▷ X k) ≫ mul (i + j) k =
      (α_ _ _ _).hom ≫ (X i ◁ mul j k) ≫ mul i (j + k) ≫
        eqToHom (congrArg X (add_assoc i j k).symm)) (i j : I) :
    have _ : MonObj X := monObjOfHomogeneous X one mul one_mul mul_one mul_assoc
    homMul X i j = mul i j := by
  change _root_.CategoryTheory.GradedObject.Monoidal.ιTensorObj
      (toGraded X) (toGraded X) i j (i + j) rfl ≫
      _root_.CategoryTheory.GradedObject.Monoidal.mulOfHomogeneous (toGraded X) mul (i + j) =
    mul i j
  rw [_root_.CategoryTheory.GradedObject.Monoidal.ιTensorObj_mulOfHomogeneous,
    eqToHom_refl, comp_id]
end Monoidal

section BraidedSymmetric
attribute [local instance] instMonObjToGraded
variable {I R : Type*} [AddCommMonoid I] [CommSemiring R] (β : I → I → Rˣ)
  (C : Type*) [Category* C] [MonoidalCategory C] [Preadditive C] [Linear R C]
  [MonoidalPreadditive C] [MonoidalLinear R C]
  [∀ (X₁ X₂ : GradedObject I C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [DecidableEq I] [HasInitial C]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
/-- The `β`-twisted braided monoidal category structure on `BicharacterGradedObject β C`. -/
noncomputable instance instBraidedCategory [BraidedCategory C] [IsMulBicharacter β] :
    BraidedCategory (BicharacterGradedObject β C) where
  braiding (X Y : GradedObject I C) :=
    PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding β X Y
  braiding_naturality_left {_ _ : GradedObject I C} f (Z : GradedObject I C) :=
    PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding_naturality_left β f Z
  braiding_naturality_right (X : GradedObject I C) {_ _ : GradedObject I C} f :=
    PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding_naturality_right β X f
  hexagon_forward (X Y Z : GradedObject I C) :=
    PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding_hexagon_forward β X Y Z
  hexagon_reverse (X Y Z : GradedObject I C) :=
    PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding_hexagon_reverse β X Y Z

/-- The `β`-twisted symmetric monoidal category structure on `BicharacterGradedObject β C` when
`C` is symmetric and `β` is skew-involutive. -/
noncomputable instance instSymmetricCategory [SymmetricCategory C]
    [IsSkewInvolutiveBicharacter β] : SymmetricCategory (BicharacterGradedObject β C) where
  symmetry (X Y : GradedObject I C) :=
    PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding_symmetry β X Y
variable {β C} [BraidedCategory C] [IsMulBicharacter β]
/-- Action of the braiding `(β_ X Y).hom` in `BicharacterGradedObject β C` on the `(i, j)` summand
inclusion `ιTensorObj`. -/
@[simp, reassoc]
lemma ιTensorObj_braiding_hom (X Y : BicharacterGradedObject β C) (i j n : I) (h : i + j = n) :
    _root_.CategoryTheory.GradedObject.Monoidal.ιTensorObj
        (toGraded X) (toGraded Y) i j n h ≫ (β_ X Y).hom n =
      (β i j : R) • ((β_ (X i) (Y j)).hom ≫
        _root_.CategoryTheory.GradedObject.Monoidal.ιTensorObj
          (toGraded Y) (toGraded X) j i n (by rw [add_comm, h])) :=
  PaperLib.CategoryTheory.GradedObject.Monoidal.ιTensorObj_twistedBraiding_hom
    β (toGraded X) (toGraded Y) i j n h

/-- Exact characterization of `IsCommMonObj X` in `BicharacterGradedObject β C` in terms of the
`β`-twisted commutation law on homogeneous multiplications `homMul X i j`. -/
theorem isCommMonObj_iff_homogeneous (X : BicharacterGradedObject β C) [MonObj X] :
    IsCommMonObj X ↔
      ∀ i j : I,
        (β i j : R) • ((β_ (X i) (X j)).hom ≫ homMul X j i) =
          homMul X i j ≫ eqToHom (congrArg X (add_comm i j)) := by
  let M : Mon (GradedObject I C) := Mon.mk (toGraded X)
  constructor
  · intro hcomm i j
    have hcomm_fun := congrFun
      (@IsCommMonObj.mul_comm (BicharacterGradedObject β C) _ _ _ X _ hcomm) (i + j)
    change (PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding
        β (toGraded X) (toGraded X)).hom (i + j) ≫
        μ[toGraded X] (i + j) = μ[toGraded X] (i + j) at hcomm_fun
    have hn := congrArg
      (_root_.CategoryTheory.GradedObject.Monoidal.ιTensorObj
        (toGraded X) (toGraded X) i j (i + j) rfl ≫ ·) hcomm_fun
    rw [PaperLib.CategoryTheory.GradedObject.Monoidal.ιTensorObj_twistedBraiding_hom_assoc,
      Linear.smul_comp, assoc,
      M.ιTensorObj_mul (add_comm j i), M.ιTensorObj_mul rfl, eqToHom_refl, comp_id,
      ← homMul_eq_mon_mul, ← homMul_eq_mon_mul] at hn
    have hn' := congrArg (· ≫ eqToHom (congrArg X (add_comm i j))) hn
    simp only [Linear.smul_comp, assoc, eqToHom_trans, eqToHom_refl, comp_id] at hn'
    exact hn'
  · intro hcomm
    refine ⟨hom_ext _ _ fun n ↦ ?_⟩
    change (PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding
        β (toGraded X) (toGraded X)).hom n ≫ μ[toGraded X] n =
      μ[toGraded X] n
    refine _root_.CategoryTheory.GradedObject.Monoidal.tensorObj_ext _ _ fun i j h ↦ ?_
    subst h
    rw [PaperLib.CategoryTheory.GradedObject.Monoidal.ιTensorObj_twistedBraiding_hom_assoc,
      Linear.smul_comp, assoc,
      M.ιTensorObj_mul (add_comm j i), M.ιTensorObj_mul rfl, eqToHom_refl, comp_id,
      ← homMul_eq_mon_mul, ← homMul_eq_mon_mul]
    have hij := congrArg (· ≫ eqToHom (congrArg X (add_comm j i))) (hcomm i j)
    simp only [Linear.smul_comp, assoc, eqToHom_trans, eqToHom_refl, comp_id] at hij
    exact hij

/-- Characterization of `IsCommMonObj` for `monObjOfHomogeneous` in
`BicharacterGradedObject β C`. -/
theorem isCommMonObj_monObjOfHomogeneous_iff
    (X : BicharacterGradedObject β C) (one : 𝟙_ C ⟶ X 0)
    (mul : ∀ i j, X i ⊗ X j ⟶ X (i + j))
    (one_mul : ∀ n,
      (one ▷ X n) ≫ mul 0 n = (λ_ (X n)).hom ≫ eqToHom (congrArg X (zero_add n).symm))
    (mul_one : ∀ n,
      (X n ◁ one) ≫ mul n 0 = (ρ_ (X n)).hom ≫ eqToHom (congrArg X (add_zero n).symm))
    (mul_assoc : ∀ i j k, (mul i j ▷ X k) ≫ mul (i + j) k =
      (α_ _ _ _).hom ≫ (X i ◁ mul j k) ≫ mul i (j + k) ≫
        eqToHom (congrArg X (add_assoc i j k).symm)) :
    @IsCommMonObj (BicharacterGradedObject β C) _ _ _ X
        (monObjOfHomogeneous X one mul one_mul mul_one mul_assoc) ↔
      ∀ i j : I,
        (β i j : R) • ((β_ (X i) (X j)).hom ≫ mul j i) =
          mul i j ≫ eqToHom (congrArg X (add_comm i j)) := by
  let _ : MonObj X := monObjOfHomogeneous X one mul one_mul mul_one mul_assoc
  rw [isCommMonObj_iff_homogeneous X]
  have hmul : ∀ i j : I, homMul X i j = mul i j :=
    homMul_monObjOfHomogeneous X one mul one_mul mul_one mul_assoc
  simp only [hmul]
end BraidedSymmetric
end BicharacterGradedObject

namespace SuperGradedObject
/-- View an object of `SuperGradedObject C` as an object of
`BicharacterGradedObject Superalgebra.koszulSign C`. -/
abbrev toBicharacter {C : Type*} (X : SuperGradedObject C) :
    BicharacterGradedObject koszulSign C := X

section Category
variable (C : Type*) [Category* C]
/-- Pointwise category structure on `SuperGradedObject C`. -/
instance instCategory : Category (SuperGradedObject C) :=
  inferInstanceAs (Category (BicharacterGradedObject koszulSign C))

/-- Pointwise preadditive structure on `SuperGradedObject C`. -/
instance instPreadditive [Preadditive C] : Preadditive (SuperGradedObject C) :=
  inferInstanceAs (Preadditive (BicharacterGradedObject koszulSign C))

/-- Pointwise `S`-linear structure on `SuperGradedObject C`. -/
instance instLinear {S : Type*} [Semiring S] [Preadditive C] [Linear S C] :
    Linear S (SuperGradedObject C) :=
  inferInstanceAs (Linear S (BicharacterGradedObject koszulSign C))
end Category

section MonoidalAndSymmetric
open scoped PaperLib.CategoryTheory
variable (C : Type*) [Category* C] [MonoidalCategory C]
  [∀ (X₁ X₂ : GradedObject (ZMod 2) C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject (ZMod 2) C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject (ZMod 2) C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasInitial C]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject (ZMod 2) C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
/-- Day convolution monoidal structure on `SuperGradedObject C`. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (SuperGradedObject C) :=
  inferInstanceAs (MonoidalCategory (BicharacterGradedObject koszulSign C))

/-- Koszul braided monoidal category structure on `SuperGradedObject C`. -/
noncomputable instance instBraidedCategory [Preadditive C] [MonoidalPreadditive C]
    [BraidedCategory C] : BraidedCategory (SuperGradedObject C) :=
  inferInstanceAs (BraidedCategory (BicharacterGradedObject koszulSign C))

/-- Koszul symmetric monoidal category structure on `SuperGradedObject C`. -/
noncomputable instance instSymmetricCategory [Preadditive C] [MonoidalPreadditive C]
    [SymmetricCategory C] : SymmetricCategory (SuperGradedObject C) :=
  inferInstanceAs (SymmetricCategory (BicharacterGradedObject koszulSign C))
variable {C}
/-- Underlying `MonObj` instance on `toBicharacter X`. -/
instance instMonObjToBicharacter (X : SuperGradedObject C) [MonObj X] :
    MonObj (toBicharacter X) := ‹MonObj X›

/-- Assembling homogeneous multiplications and unit into a monoid object in
`SuperGradedObject C`. -/
noncomputable abbrev monObjOfHomogeneous
    (X : SuperGradedObject C) (one : 𝟙_ C ⟶ X 0)
    (mul : ∀ i j : ZMod 2, X i ⊗ X j ⟶ X (i + j))
    (one_mul : ∀ n : ZMod 2,
      (one ▷ X n) ≫ mul 0 n = (λ_ (X n)).hom ≫ eqToHom (congrArg X (zero_add n).symm))
    (mul_one : ∀ n : ZMod 2,
      (X n ◁ one) ≫ mul n 0 = (ρ_ (X n)).hom ≫ eqToHom (congrArg X (add_zero n).symm))
    (mul_assoc : ∀ i j k : ZMod 2, (mul i j ▷ X k) ≫ mul (i + j) k =
      (α_ _ _ _).hom ≫ (X i ◁ mul j k) ≫ mul i (j + k) ≫
        eqToHom (congrArg X (add_assoc i j k).symm)) : MonObj X :=
  BicharacterGradedObject.monObjOfHomogeneous (toBicharacter X) one mul one_mul mul_one mul_assoc

/-- Exact Koszul commutation criterion for `IsCommMonObj X` in `SuperGradedObject C`. -/
theorem isCommMonObj_iff_homogeneous [Preadditive C] [MonoidalPreadditive C]
    [BraidedCategory C] (X : SuperGradedObject C) [MonObj X] :
    IsCommMonObj X ↔
      ∀ i j : ZMod 2,
        (koszulSign i j : ℤ) •
            ((β_ (X i) (X j)).hom ≫ BicharacterGradedObject.homMul (toBicharacter X) j i) =
          BicharacterGradedObject.homMul (toBicharacter X) i j ≫
            eqToHom (congrArg X (add_comm i j)) :=
  (Iff.intro (fun h ↦ ⟨h.mul_comm⟩) (fun h ↦ ⟨h.mul_comm⟩)).trans
    (BicharacterGradedObject.isCommMonObj_iff_homogeneous (toBicharacter X))

/-- Exact Koszul commutation criterion for `monObjOfHomogeneous` in `SuperGradedObject C`. -/
theorem isCommMonObj_monObjOfHomogeneous_iff [Preadditive C] [MonoidalPreadditive C]
    [BraidedCategory C] (X : SuperGradedObject C) (one : 𝟙_ C ⟶ X 0)
    (mul : ∀ i j : ZMod 2, X i ⊗ X j ⟶ X (i + j))
    (one_mul : ∀ n : ZMod 2,
      (one ▷ X n) ≫ mul 0 n = (λ_ (X n)).hom ≫ eqToHom (congrArg X (zero_add n).symm))
    (mul_one : ∀ n : ZMod 2,
      (X n ◁ one) ≫ mul n 0 = (ρ_ (X n)).hom ≫ eqToHom (congrArg X (add_zero n).symm))
    (mul_assoc : ∀ i j k : ZMod 2, (mul i j ▷ X k) ≫ mul (i + j) k =
      (α_ _ _ _).hom ≫ (X i ◁ mul j k) ≫ mul i (j + k) ≫
        eqToHom (congrArg X (add_assoc i j k).symm)) :
    @IsCommMonObj (SuperGradedObject C) _ _ _ X
        (monObjOfHomogeneous X one mul one_mul mul_one mul_assoc) ↔
      ∀ i j : ZMod 2,
        (koszulSign i j : ℤ) • ((β_ (X i) (X j)).hom ≫ mul j i) =
          mul i j ≫ eqToHom (congrArg X (add_comm i j)) :=
  BicharacterGradedObject.isCommMonObj_monObjOfHomogeneous_iff
    (toBicharacter X) one mul one_mul mul_one mul_assoc

/-- Binary tensor products realize binary coproducts in `CommMon (SuperGradedObject C)`. -/
noncomputable def binaryCofanIsColimit [Preadditive C] [MonoidalPreadditive C]
    [SymmetricCategory C] (A B : CommMon (SuperGradedObject C)) :
    IsColimit (CommMon.binaryCofan A B) :=
  CommMon.binaryCofanIsColimit A B
end MonoidalAndSymmetric
end SuperGradedObject
end CategoryTheory.GradedObject

/-! ### 4. Bridge to `ModuleCat R`, supercommutative algebras, and separation witnesses -/

namespace CategoryTheory.GradedObject.Monoidal
section ModuleSeparation
universe u
/-- Over any commutative ring `R` in which `(2 : R) ≠ 0`, the Koszul-twisted braiding on the
odd concentrated `R`-module `(single 1).obj (ModuleCat.of R R)` is strictly distinct from the
untwisted symmetric braiding. -/
theorem twistedBraiding_koszulSign_single_one_ne_braiding
    {R : Type u} [CommRing R] (h2 : (2 : R) ≠ 0) :
    twistedBraiding koszulSign
        ((single (1 : ZMod 2)).obj (ModuleCat.of R R))
        ((single (1 : ZMod 2)).obj (ModuleCat.of R R)) ≠
      braiding
        ((single (1 : ZMod 2)).obj (ModuleCat.of R R))
        ((single (1 : ZMod 2)).obj (ModuleCat.of R R)) := by
  let X : GradedObject (ZMod 2) (ModuleCat.{u} R) := (single (1 : ZMod 2)).obj (ModuleCat.of R R)
  let e1 : X 1 ≅ ModuleCat.of R R := singleObjApplyIso (1 : ZMod 2) (ModuleCat.of R R)
  let proj : tensorObj X X 0 ⟶ ModuleCat.of R R :=
    (singleTensorSingleIsoOfEq (1 : ZMod 2) 1 0 rfl (ModuleCat.of R R) (ModuleCat.of R R)).hom 0 ≫
      (singleObjApplyIso (0 : ZMod 2) (ModuleCat.of R R ⊗ ModuleCat.of R R)).hom ≫
        (λ_ (ModuleCat.of R R)).hom
  intro heq
  have h0 := congrArg (fun φ : tensorObj X X 0 ⟶ tensorObj X X 0 ↦
    ιTensorObj X X 1 1 0 rfl ≫ φ ≫ proj) (congrFun (congrArg Iso.hom heq) 0)
  rw [ιTensorObj_twistedBraiding_hom_assoc, koszulSign_one_one,
    Units.val_neg, Units.val_one, neg_one_smul, Preadditive.neg_comp] at h0
  dsimp only [braiding] at h0
  rw [ι_tensorObjDesc_assoc] at h0
  let f : X 1 ⊗ X 1 ⟶ ModuleCat.of R R :=
    (β_ (X 1) (X 1)).hom ≫ ιTensorObj X X 1 1 0 rfl ≫ proj
  change -f = f at h0
  have hproj : ιTensorObj X X 1 1 0 rfl ≫ proj =
      (e1.hom ⊗ₘ e1.hom) ≫ (λ_ (ModuleCat.of R R)).hom := by
    dsimp only [proj, e1]
    rw [ιTensorObj_singleTensorSingleIsoOfEq_hom_assoc, Iso.inv_hom_id_assoc]
  have hf_val : f (e1.inv (1 : R) ⊗ₜ[R] e1.inv (1 : R)) = (1 : R) := by
    dsimp only [f]
    rw [hproj]
    simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, Iso.inv_hom_id_apply]
    exact (TensorProduct.lid_tmul (1 : R) (1 : R)).trans (one_smul R 1)
  have heval : (-f).hom (e1.inv (1 : R) ⊗ₜ[R] e1.inv (1 : R)) =
      f.hom (e1.inv (1 : R) ⊗ₜ[R] e1.inv (1 : R)) :=
    congrArg (fun g : X 1 ⊗ X 1 ⟶ ModuleCat.of R R ↦
      g.hom (e1.inv (1 : R) ⊗ₜ[R] e1.inv (1 : R))) h0
  rw [ModuleCat.hom_neg, LinearMap.neg_apply] at heval
  change -(f (e1.inv (1 : R) ⊗ₜ[R] e1.inv (1 : R))) =
    f (e1.inv (1 : R) ⊗ₜ[R] e1.inv (1 : R)) at heval
  rw [hf_val] at heval
  exact h2 (one_add_one_eq_two.symm.trans ((congrArg (· + (1 : R)) heval.symm).trans
    (neg_add_cancel 1)))

/-- Concrete `ℤ`-module specialization separating the Koszul braiding from the untwisted
symmetric braiding on `(single 1).obj (ModuleCat.of ℤ ℤ)`. -/
theorem twistedBraiding_koszulSign_single_one_ne_braiding_int :
    twistedBraiding koszulSign
        ((single (1 : ZMod 2)).obj (ModuleCat.of ℤ ℤ))
        ((single (1 : ZMod 2)).obj (ModuleCat.of ℤ ℤ)) ≠
      braiding
        ((single (1 : ZMod 2)).obj (ModuleCat.of ℤ ℤ))
        ((single (1 : ZMod 2)).obj (ModuleCat.of ℤ ℤ)) :=
  twistedBraiding_koszulSign_single_one_ne_braiding (by decide : (2 : ℤ) ≠ 0)
end ModuleSeparation
end CategoryTheory.GradedObject.Monoidal

namespace Superalgebra
section GradedAlgebraBridge
open scoped PaperLib.CategoryTheory
universe u
variable {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
  (𝒜 : ZMod 2 → Submodule R A)
/-- Homogeneous `ModuleCat R` component `ModuleCat.of R ↥(𝒜 i)` of `𝒜`. -/
abbrev gradedAlgebraPiece (i : ZMod 2) : ModuleCat.{u} R := ModuleCat.of R ↥(𝒜 i)

/-- Underlying `SuperGradedObject (ModuleCat R)` of `𝒜 : ZMod 2 → Submodule R A`. -/
abbrev gradedAlgebraSuperObj :
    PaperLib.CategoryTheory.GradedObject.SuperGradedObject (ModuleCat.{u} R) :=
  gradedAlgebraPiece 𝒜

/-- Underlying untwisted `GradedObject (ZMod 2) (ModuleCat R)` of `𝒜`. -/
abbrev gradedAlgebraUntwistedObj : GradedObject (ZMod 2) (ModuleCat.{u} R) :=
  gradedAlgebraPiece 𝒜

/-- Transporting an element of `ModuleCat.of R ↥(𝒜 i)` along `i = j` preserves its ambient value in
`A`. -/
@[simp]
lemma coe_gradedAlgebraPiece_eqToHom {i j : ZMod 2} (h : i = j) (x : ModuleCat.of R ↥(𝒜 i)) :
    Subtype.val (eqToHom (congrArg (fun k ↦ ModuleCat.of R ↥(𝒜 k)) h) x) = x.val := by
  subst h; rfl

private lemma coe_zsmul_piece {i : ZMod 2} (n : ℤ) (x : ↥(𝒜 i)) :
    ((n • x : ↥(𝒜 i)) : A) = n • (x : A) := map_zsmul (𝒜 i).subtype n x
variable [GradedAlgebra 𝒜]
/-- Degree-zero unit morphism `𝟙_ (ModuleCat R) ⟶ gradedAlgebraPiece 𝒜 0` induced by
`algebraMap R A`. -/
@[expose] def gradedAlgebraSuperOne : 𝟙_ (ModuleCat.{u} R) ⟶ gradedAlgebraPiece 𝒜 0 :=
  ModuleCat.ofHom
    ((Algebra.linearMap R A).codRestrict (𝒜 0) (SetLike.algebraMap_mem_graded 𝒜))

/-- Definitional unfolding of `gradedAlgebraSuperOne 𝒜`. -/
theorem gradedAlgebraSuperOne_def :
    gradedAlgebraSuperOne 𝒜 =
      ModuleCat.ofHom
        ((Algebra.linearMap R A).codRestrict (𝒜 0) (SetLike.algebraMap_mem_graded 𝒜)) := rfl

/-- Ambient value of `gradedAlgebraSuperOne 𝒜 r` in `A` is `algebraMap R A r`. -/
@[simp, grind =]
lemma coe_gradedAlgebraSuperOne_apply (r : 𝟙_ (ModuleCat.{u} R)) :
    Subtype.val (gradedAlgebraSuperOne 𝒜 r) = algebraMap R A r := rfl

/-- Homogeneous multiplication morphism on `gradedAlgebraPiece 𝒜` induced by multiplication in
`A`. -/
@[expose] noncomputable def gradedAlgebraSuperMul (i j : ZMod 2) :
    gradedAlgebraPiece 𝒜 i ⊗ gradedAlgebraPiece 𝒜 j ⟶ gradedAlgebraPiece 𝒜 (i + j) :=
  ModuleCat.ofHom (TensorProduct.lift (DirectSum.gMulLHom R (fun n ↦ 𝒜 n)))

/-- Definitional unfolding of `gradedAlgebraSuperMul 𝒜 i j`. -/
theorem gradedAlgebraSuperMul_def (i j : ZMod 2) :
    gradedAlgebraSuperMul 𝒜 i j =
      ModuleCat.ofHom (TensorProduct.lift (DirectSum.gMulLHom R (fun n ↦ 𝒜 n))) := rfl

/-- Ambient value of `gradedAlgebraSuperMul 𝒜 i j` on a pure tensor `x ⊗ₜ y` is `x.1 * y.1`. -/
@[simp, grind =]
lemma coe_gradedAlgebraSuperMul_tmul (i j : ZMod 2)
    (x : gradedAlgebraPiece 𝒜 i) (y : gradedAlgebraPiece 𝒜 j) :
    Subtype.val (gradedAlgebraSuperMul 𝒜 i j (x ⊗ₜ[R] y)) = x.val * y.val := rfl

private lemma coe_braiding_gradedAlgebraSuperMul (i j : ZMod 2)
    (x : gradedAlgebraPiece 𝒜 i) (y : gradedAlgebraPiece 𝒜 j) :
    Subtype.val (((β_ (gradedAlgebraPiece 𝒜 i) (gradedAlgebraPiece 𝒜 j)).hom ≫
        gradedAlgebraSuperMul 𝒜 j i).hom (x ⊗ₜ[R] y)) = y.val * x.val := by
  change Subtype.val (gradedAlgebraSuperMul 𝒜 j i
    ((β_ (gradedAlgebraPiece 𝒜 i) (gradedAlgebraPiece 𝒜 j)).hom (x ⊗ₜ[R] y))) = y.val * x.val
  rw [ModuleCat.MonoidalCategory.braiding_hom_apply, coe_gradedAlgebraSuperMul_tmul]

private lemma coe_gradedAlgebraSuperMul_eqToHom (i j : ZMod 2)
    (x : gradedAlgebraPiece 𝒜 i) (y : gradedAlgebraPiece 𝒜 j) :
    Subtype.val ((gradedAlgebraSuperMul 𝒜 i j ≫
        eqToHom (congrArg (gradedAlgebraPiece 𝒜) (add_comm i j))).hom (x ⊗ₜ[R] y)) =
      x.val * y.val := by
  change Subtype.val (eqToHom (congrArg (gradedAlgebraPiece 𝒜) (add_comm i j))
    (gradedAlgebraSuperMul 𝒜 i j (x ⊗ₜ[R] y))) = x.val * y.val
  rw [coe_gradedAlgebraPiece_eqToHom 𝒜 (add_comm i j), coe_gradedAlgebraSuperMul_tmul]

/-- Left unit coherence for `gradedAlgebraSuperOne 𝒜` and `gradedAlgebraSuperMul 𝒜`. -/
lemma gradedAlgebraSuper_one_mul (n : ZMod 2) :
    (gradedAlgebraSuperOne 𝒜 ▷ gradedAlgebraPiece 𝒜 n) ≫ gradedAlgebraSuperMul 𝒜 0 n =
      (λ_ (gradedAlgebraPiece 𝒜 n)).hom ≫
        eqToHom (congrArg (gradedAlgebraPiece 𝒜) (zero_add n).symm) := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun r x ↦ Subtype.ext ?_
  simp only [ConcreteCategory.comp_apply]
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply, coe_gradedAlgebraSuperMul_tmul,
    coe_gradedAlgebraSuperOne_apply, ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
    coe_gradedAlgebraPiece_eqToHom 𝒜 (zero_add n).symm, Submodule.coe_smul, Algebra.smul_def]

/-- Right unit coherence for `gradedAlgebraSuperOne 𝒜` and `gradedAlgebraSuperMul 𝒜`. -/
lemma gradedAlgebraSuper_mul_one (n : ZMod 2) :
    (gradedAlgebraPiece 𝒜 n ◁ gradedAlgebraSuperOne 𝒜) ≫ gradedAlgebraSuperMul 𝒜 n 0 =
      (ρ_ (gradedAlgebraPiece 𝒜 n)).hom ≫
        eqToHom (congrArg (gradedAlgebraPiece 𝒜) (add_zero n).symm) := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun x r ↦ Subtype.ext ?_
  simp only [ConcreteCategory.comp_apply]
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, coe_gradedAlgebraSuperMul_tmul,
    coe_gradedAlgebraSuperOne_apply, ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
    coe_gradedAlgebraPiece_eqToHom 𝒜 (add_zero n).symm, Submodule.coe_smul,
    Algebra.smul_def, Algebra.commutes]

/-- Associativity coherence for `gradedAlgebraSuperMul 𝒜`. -/
lemma gradedAlgebraSuper_mul_assoc (i j k : ZMod 2) :
    (gradedAlgebraSuperMul 𝒜 i j ▷ gradedAlgebraPiece 𝒜 k) ≫
        gradedAlgebraSuperMul 𝒜 (i + j) k =
      (α_ _ _ _).hom ≫ (gradedAlgebraPiece 𝒜 i ◁ gradedAlgebraSuperMul 𝒜 j k) ≫
        gradedAlgebraSuperMul 𝒜 i (j + k) ≫
          eqToHom (congrArg (gradedAlgebraPiece 𝒜) (add_assoc i j k).symm) := by
  refine ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z ↦ Subtype.ext ?_
  simp only [ConcreteCategory.comp_apply]
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply, coe_gradedAlgebraSuperMul_tmul,
    coe_gradedAlgebraSuperMul_tmul, ModuleCat.MonoidalCategory.associator_hom_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply,
    coe_gradedAlgebraPiece_eqToHom 𝒜 (add_assoc i j k).symm,
    coe_gradedAlgebraSuperMul_tmul, coe_gradedAlgebraSuperMul_tmul, _root_.mul_assoc]

/-- Canonical internal `MonObj` instance on `gradedAlgebraSuperObj 𝒜` in
`SuperGradedObject (ModuleCat R)` for any internally `ZMod 2`-graded `R`-algebra `(A, 𝒜)`. -/
noncomputable instance gradedAlgebraSuperMonObj : MonObj (gradedAlgebraSuperObj 𝒜) :=
  PaperLib.CategoryTheory.GradedObject.SuperGradedObject.monObjOfHomogeneous
    (gradedAlgebraSuperObj 𝒜) (gradedAlgebraSuperOne 𝒜) (gradedAlgebraSuperMul 𝒜)
    (gradedAlgebraSuper_one_mul 𝒜) (gradedAlgebraSuper_mul_one 𝒜)
    (gradedAlgebraSuper_mul_assoc 𝒜)

/-- An internally `ZMod 2`-graded `R`-algebra `(A, 𝒜)` defines a commutative monoid object in
`SuperGradedObject (ModuleCat R)` if and only if `𝒜` is supercommutative
(`Superalgebra.IsSuperCommutative 𝒜`). -/
theorem isCommMonObj_gradedAlgebraSuperObj_iff_isSuperCommutative :
    IsCommMonObj (gradedAlgebraSuperObj 𝒜) ↔ IsSuperCommutative 𝒜 := by
  rw [PaperLib.CategoryTheory.GradedObject.SuperGradedObject.isCommMonObj_monObjOfHomogeneous_iff
      (gradedAlgebraSuperObj 𝒜) (gradedAlgebraSuperOne 𝒜) (gradedAlgebraSuperMul 𝒜)
      (gradedAlgebraSuper_one_mul 𝒜) (gradedAlgebraSuper_mul_one 𝒜)
      (gradedAlgebraSuper_mul_assoc 𝒜), isSuperCommutative_iff]
  refine ⟨fun hcomm i j a b ha hb ↦ ?_, fun hcomm i j ↦ ?_⟩
  · have hstep : (koszulSign i j : ℤ) •
        ((β_ (gradedAlgebraPiece 𝒜 i) (gradedAlgebraPiece 𝒜 j)).hom ≫
          gradedAlgebraSuperMul 𝒜 j i) =
      gradedAlgebraSuperMul 𝒜 i j ≫
        eqToHom (congrArg (gradedAlgebraPiece 𝒜) (add_comm i j)) := hcomm i j
    have hij := congrArg (fun f :
        gradedAlgebraPiece 𝒜 i ⊗ gradedAlgebraPiece 𝒜 j ⟶
          gradedAlgebraPiece 𝒜 (j + i) ↦
      Subtype.val (f.hom (⟨a, ha⟩ ⊗ₜ[R] ⟨b, hb⟩))) hstep
    dsimp only at hij
    rwa [ModuleCat.hom_zsmul, LinearMap.smul_apply, coe_zsmul_piece,
      coe_braiding_gradedAlgebraSuperMul, coe_gradedAlgebraSuperMul_eqToHom,
      ← Units.smul_def, eq_comm] at hij
  · refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ Subtype.ext ?_
    change Subtype.val ((((koszulSign i j : ℤ) •
        ((β_ (gradedAlgebraPiece 𝒜 i) (gradedAlgebraPiece 𝒜 j)).hom ≫
          gradedAlgebraSuperMul 𝒜 j i)).hom) (x ⊗ₜ[R] y)) =
      Subtype.val (((gradedAlgebraSuperMul 𝒜 i j ≫
        eqToHom (congrArg (gradedAlgebraPiece 𝒜) (add_comm i j))).hom) (x ⊗ₜ[R] y))
    rw [ModuleCat.hom_zsmul, LinearMap.smul_apply, coe_zsmul_piece,
      coe_braiding_gradedAlgebraSuperMul, coe_gradedAlgebraSuperMul_eqToHom, ← Units.smul_def]
    exact (hcomm i j x.val y.val x.property y.property).symm

/-- Every supercommutative `ZMod 2`-graded `R`-algebra `(A, 𝒜)` is canonically a commutative
monoid object in `SuperGradedObject (ModuleCat R)`. -/
instance instIsCommMonObjGradedAlgebraSuperObj [IsSuperCommutative 𝒜] :
    IsCommMonObj (gradedAlgebraSuperObj 𝒜) :=
  (isCommMonObj_gradedAlgebraSuperObj_iff_isSuperCommutative 𝒜).mpr inferInstance

/-- Bundled `CommMon (SuperGradedObject (ModuleCat R))` object associated to `(A, 𝒜)`. -/
@[expose] noncomputable def gradedAlgebraSuperCommMon [IsSuperCommutative 𝒜] :
    CommMon (PaperLib.CategoryTheory.GradedObject.SuperGradedObject (ModuleCat.{u} R)) :=
  CommMon.mk (gradedAlgebraSuperObj 𝒜)

/-- Underlying object of `gradedAlgebraSuperCommMon 𝒜` is `gradedAlgebraSuperObj 𝒜`. -/
@[simp]
lemma gradedAlgebraSuperCommMon_X [IsSuperCommutative 𝒜] :
    (gradedAlgebraSuperCommMon 𝒜).X = gradedAlgebraSuperObj 𝒜 := rfl

/-- Canonical `MonObj` structure on `gradedAlgebraUntwistedObj 𝒜` in the untwisted category
`GradedObject (ZMod 2) (ModuleCat R)`. -/
@[instance_reducible]
noncomputable def gradedAlgebraUntwistedMonObj :
    MonObj (gradedAlgebraUntwistedObj 𝒜) :=
  _root_.CategoryTheory.GradedObject.monObjOfHomogeneous
    (gradedAlgebraUntwistedObj 𝒜) (gradedAlgebraSuperOne 𝒜) (gradedAlgebraSuperMul 𝒜)
    (gradedAlgebraSuper_one_mul 𝒜) (gradedAlgebraSuper_mul_one 𝒜)
    (gradedAlgebraSuper_mul_assoc 𝒜)
attribute [local instance] gradedAlgebraUntwistedMonObj
/-- In the untwisted `GradedObject (ZMod 2) (ModuleCat R)`, `gradedAlgebraUntwistedObj 𝒜` is a
commutative monoid object if and only if homogeneous elements commute without sign. -/
theorem isCommMonObj_gradedAlgebraUntwistedObj_iff :
    IsCommMonObj (gradedAlgebraUntwistedObj 𝒜) ↔
      ∀ (i j : ZMod 2) (a b : A), a ∈ 𝒜 i → b ∈ 𝒜 j → a * b = b * a := by
  let X₁ : PaperLib.CategoryTheory.GradedObject.BicharacterGradedObject
      (1 : ZMod 2 → ZMod 2 → ℤˣ) (ModuleCat.{u} R) := gradedAlgebraUntwistedObj 𝒜
  let _ : MonObj X₁ :=
    PaperLib.CategoryTheory.GradedObject.BicharacterGradedObject.monObjOfHomogeneous
      X₁ (gradedAlgebraSuperOne 𝒜) (gradedAlgebraSuperMul 𝒜)
      (gradedAlgebraSuper_one_mul 𝒜) (gradedAlgebraSuper_mul_one 𝒜)
      (gradedAlgebraSuper_mul_assoc 𝒜)
  have hbr : (β_ X₁ X₁).hom =
      (β_ (gradedAlgebraUntwistedObj 𝒜) (gradedAlgebraUntwistedObj 𝒜)).hom :=
    congrArg Iso.hom (PaperLib.CategoryTheory.GradedObject.Monoidal.twistedBraiding_one _ _)
  have heq : IsCommMonObj (gradedAlgebraUntwistedObj 𝒜) ↔ IsCommMonObj X₁ :=
    ⟨fun h ↦ ⟨hbr.symm ▸ h.mul_comm⟩, fun h ↦ ⟨hbr ▸ h.mul_comm⟩⟩
  rw [heq,
    CategoryTheory.GradedObject.BicharacterGradedObject.isCommMonObj_monObjOfHomogeneous_iff
      X₁ (gradedAlgebraSuperOne 𝒜) (gradedAlgebraSuperMul 𝒜)
      (gradedAlgebraSuper_one_mul 𝒜) (gradedAlgebraSuper_mul_one 𝒜)
      (gradedAlgebraSuper_mul_assoc 𝒜)]
  simp only [Pi.one_apply, Units.val_one, one_smul]
  refine ⟨fun hcomm i j a b ha hb ↦ ?_, fun hcomm i j ↦
    ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ Subtype.ext
      ((coe_braiding_gradedAlgebraSuperMul 𝒜 i j x y).trans
        ((hcomm i j x.val y.val x.property y.property).symm.trans
          (coe_gradedAlgebraSuperMul_eqToHom 𝒜 i j x y).symm))⟩
  have hij := congrArg (fun f :
      gradedAlgebraPiece 𝒜 i ⊗ gradedAlgebraPiece 𝒜 j ⟶
        gradedAlgebraPiece 𝒜 (j + i) ↦
    Subtype.val (f.hom (⟨a, ha⟩ ⊗ₜ[R] ⟨b, hb⟩))) (hcomm i j)
  dsimp only at hij
  rwa [coe_braiding_gradedAlgebraSuperMul, coe_gradedAlgebraSuperMul_eqToHom, eq_comm] at hij
end GradedAlgebraBridge

section ExteriorSeparation
attribute [local instance] gradedAlgebraUntwistedMonObj
universe u
/-- The rank-two Grassmann exterior superalgebra `ExteriorAlgebra R (R × R)` bundled as a
commutative monoid object in `SuperGradedObject (ModuleCat R)` over any commutative ring `R`. -/
@[expose] noncomputable def exteriorProdSuperCommMon (R : Type u) [CommRing R] :
    CommMon (PaperLib.CategoryTheory.GradedObject.SuperGradedObject (ModuleCat.{u} R)) :=
  gradedAlgebraSuperCommMon (CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R)))

/-- Over any commutative ring `R` with `(2 : R) ≠ 0`, `ExteriorAlgebra R (R × R)` is a
commutative monoid object in `SuperGradedObject (ModuleCat R)` whose underlying graded module is
NOT a commutative monoid object in the untwisted `GradedObject (ZMod 2) (ModuleCat R)`. -/
theorem not_isCommMonObj_untwisted_exteriorProd {R : Type u} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬ IsCommMonObj
      (gradedAlgebraUntwistedObj (CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R)))) := by
  rw [isCommMonObj_gradedAlgebraUntwistedObj_iff]
  intro hcomm
  have h01 := hcomm 1 1 (grassmannTheta0 R) (grassmannTheta1 R)
    (grassmannTheta0_mem_one R) (grassmannTheta1_mem_one R)
  have hanti := grassmannTheta0_mul_grassmannTheta1_eq_neg R
  rw [← h01, ← grassmannTheta01_def] at hanti
  have htwo : (2 : R) • grassmannTheta01 R = 0 := by
    rw [two_smul, add_eq_zero_iff_eq_neg]; exact hanti
  have h1 :
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (R × R))) (LinearMap.snd R R R)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (R × R))) (LinearMap.fst R R R)
          ((2 : R) • grassmannTheta01 R)) = 0 := by
    rw [htwo, map_zero, map_zero]
  rw [map_smul, map_smul, contractLeft_fst_grassmannTheta01, contractLeft_snd_grassmannTheta1,
    Algebra.smul_def, _root_.mul_one] at h1
  have hinj := congrArg (exteriorAugmentation R (R × R)) h1
  rw [AlgHom.commutes, map_zero] at hinj
  exact h2 hinj

/-- Concrete `ℤ`-module specialization: `ExteriorAlgebra ℤ (ℤ × ℤ)` is `IsCommMonObj` in
`SuperGradedObject (ModuleCat ℤ)` while failing `IsCommMonObj` in the untwisted
`GradedObject (ZMod 2) (ModuleCat ℤ)`. -/
theorem isCommMonObj_super_and_not_untwisted_exteriorProd_int :
    IsCommMonObj
        (gradedAlgebraSuperObj (CliffordAlgebra.evenOdd (0 : QuadraticForm ℤ (ℤ × ℤ)))) ∧
      ¬ IsCommMonObj
        (gradedAlgebraUntwistedObj
          (CliffordAlgebra.evenOdd (0 : QuadraticForm ℤ (ℤ × ℤ)))) :=
  ⟨inferInstance, not_isCommMonObj_untwisted_exteriorProd (by decide : (2 : ℤ) ≠ 0)⟩
end ExteriorSeparation
end Superalgebra

end PaperLib
