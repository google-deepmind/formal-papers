/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Dagger.Basic
public import PaperLib.CategoryTheory.Monoidal.ReverseDerivative.Basic
public import PaperLib.CategoryTheory.Monoidal.TangentCategory.DisplayDifferentialBundle
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.Category.Basic

/-!
# Finite-Dimensional Real Hilbert Spaces as a Tangent, Dagger, and Reverse Derivative Category

Constructs `PaperLib.CategoryTheory.FinHilbCat` as the full subcategory of
`TauCeti.HilbertCat.{0, u} ℝ` consisting of finite-dimensional real Hilbert spaces, its Cartesian
monoidal structure via orthogonal `L²` direct sums, its compatible Cartesian left-additive
structure over the inherited preadditive structure, explicit pullbacks via kernel submodules, the
Hilbert-space adjoint dagger involution `DaggerCategory`, the canonical
`CartesianReverseDerivativeCategory` structure with linear reverse derivative
`linRevDeriv f = snd A B ≫ f†` and `linearDagger f = f†`, and the canonical tangent category,
proper display system, and non-singularity characterization. All results are proved under standard
Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.isFinDimHilbert`, `PaperLib.CategoryTheory.FinHilbCat`,
  `PaperLib.CategoryTheory.FinHilbCat.of`, `PaperLib.CategoryTheory.FinHilbCat.space`,
  `PaperLib.CategoryTheory.FinHilbCat.unitObj`, `PaperLib.CategoryTheory.FinHilbCat.toHilbertCat`,
  `PaperLib.CategoryTheory.FinHilbCat.ofCLM`, `PaperLib.CategoryTheory.FinHilbCat.ofMatrix`: full
  subcategory of finite-dimensional real Hilbert spaces and continuous linear / matrix morphisms.
* `PaperLib.CategoryTheory.FinHilbCat.prodObj`,
  `PaperLib.CategoryTheory.FinHilbCat.fstCLM`, `PaperLib.CategoryTheory.FinHilbCat.sndCLM`,
  `PaperLib.CategoryTheory.FinHilbCat.pairCLM`,
  `PaperLib.CategoryTheory.FinHilbCat.terminalLimitCone`,
  `PaperLib.CategoryTheory.FinHilbCat.binaryProductLimitCone`,
  `PaperLib.CategoryTheory.FinHilbCat.instCartesianMonoidalCategory`,
  `PaperLib.CategoryTheory.FinHilbCat.instCartesianLeftAdditiveCategory`: orthogonal `L²`
  Cartesian products and diamond-free left-additive structure.
* `PaperLib.CategoryTheory.FinHilbCat.pullbackSubmodule`,
  `PaperLib.CategoryTheory.FinHilbCat.pullbackObj`,
  `PaperLib.CategoryTheory.FinHilbCat.pullbackFst`,
  `PaperLib.CategoryTheory.FinHilbCat.pullbackSnd`,
  `PaperLib.CategoryTheory.FinHilbCat.instHasPullbacks`: explicit pullbacks via kernel submodules.
* `PaperLib.CategoryTheory.FinHilbCat.instDaggerCategory`,
  `PaperLib.CategoryTheory.FinHilbCat.linRevDeriv`,
  `PaperLib.CategoryTheory.FinHilbCat.instCartesianReverseDerivativeCategory`: Hilbert-space
  adjoint dagger category and canonical Cartesian reverse derivative category structure.
* `PaperLib.CategoryTheory.FinHilbCat.instTangentCategory`,
  `PaperLib.CategoryTheory.FinHilbCat.instIsTangentDisplayClass`,
  `PaperLib.CategoryTheory.FinHilbCat.instIsProper`: preadditive Cartesian tangent structure and
  proper tangent display system.

## Main results

* `PaperLib.CategoryTheory.FinHilbCat.hom_ext_apply`,
  `PaperLib.CategoryTheory.FinHilbCat.hom_ext`,
  `PaperLib.CategoryTheory.FinHilbCat.tensorObj_inner_apply`: morphism extensionality and
  orthogonal inner-product decomposition.
* `PaperLib.CategoryTheory.FinHilbCat.pullback_comm`,
  `PaperLib.CategoryTheory.FinHilbCat.toHilbertCat_map_dagger`,
  `PaperLib.CategoryTheory.FinHilbCat.dagger_hom`,
  `PaperLib.CategoryTheory.FinHilbCat.pullback_fst_snd_dagger_sum`: pullback commutativity,
  Hilbert-space adjoint identities, and orthogonal pullback projection identity.
* `PaperLib.CategoryTheory.FinHilbCat.dagger_fst`,
  `PaperLib.CategoryTheory.FinHilbCat.dagger_snd`,
  `PaperLib.CategoryTheory.FinHilbCat.dagger_inlCart`,
  `PaperLib.CategoryTheory.FinHilbCat.dagger_inrCart`,
  `PaperLib.CategoryTheory.FinHilbCat.dagger_lift`,
  `PaperLib.CategoryTheory.FinHilbCat.dagger_tensorHom`,
  `PaperLib.CategoryTheory.FinHilbCat.dagger_toUnit`: dagger identities for Cartesian projections,
  injections, pairing, tensor products, and terminal maps.
* `PaperLib.CategoryTheory.FinHilbCat.linRevDeriv_def`,
  `PaperLib.CategoryTheory.FinHilbCat.revDeriv_eq_linRevDeriv`,
  `PaperLib.CategoryTheory.FinHilbCat.linearDagger_eq_dagger`: definitional unfolding of
  `linRevDeriv` and identification of the reverse-derivative linear dagger with the Hilbert-space
  adjoint.
* `PaperLib.CategoryTheory.FinHilbCat.splitIdemp_coassoc`,
  `PaperLib.CategoryTheory.FinHilbCat.liftMap_eq_ofPreadditiveCartesian`,
  `PaperLib.CategoryTheory.FinHilbCat.isNonSingular_lift_splitIdemp`: split-idempotent
  characterization of display differential bundles and non-singular lifts.

## References

* J. R. B. Cockett and G. S. H. Cruttwell, *Differential bundles and fibrations for tangent
  categories*, Cah. Topol. Géom. Différ. Catég. 59 (2018), 10–92.
* G. S. H. Cruttwell and J.-S. P. Lemay, *Reverse Tangent Categories*, 32nd EACSL Annual
  Conference on Computer Science Logic (CSL 2024), LIPIcs, Vol. 288, pp. 21:1–21:21, 2024,
  doi:10.4230/LIPIcs.CSL.2024.21.
* Davide Barbarossa, *An excursion into Dialectica and Differentiation*, arXiv:2410.22494 (2024)
  (source licensed under CC BY 4.0).

## Tags

finite-dimensional Hilbert space, dagger category, tangent category, display differential bundle,
reverse derivative category
-/

public section

universe u

open CategoryTheory
open CategoryTheory.Limits hiding comp_zero
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
  CategoryTheory.TangentCategory
open PaperLib.CategoryTheory.TangentCategory
open PaperLib.CategoryTheory.Functor (iter iter_succ)
open scoped RealInnerProductSpace DaggerCategory

namespace PaperLib.CategoryTheory

/-- Object property selecting finite-dimensional real Hilbert spaces in `TauCeti.HilbertCat ℝ`. -/
@[expose] def isFinDimHilbert : ObjectProperty (TauCeti.HilbertCat.{0, u} ℝ) :=
  fun E ↦ FiniteDimensional ℝ E

/-- Characterization of `isFinDimHilbert` in terms of `FiniteDimensional ℝ`. -/
@[simp] theorem isFinDimHilbert_iff (E : TauCeti.HilbertCat.{0, u} ℝ) :
    isFinDimHilbert E ↔ FiniteDimensional ℝ E := Iff.rfl

/-- The category of finite-dimensional real Hilbert spaces and continuous `ℝ`-linear maps. -/
abbrev FinHilbCat : Type (u + 1) := (isFinDimHilbert.{u}).FullSubcategory

namespace FinHilbCat

/-- The underlying type of vectors of an object in `FinHilbCat`. -/
@[expose, reducible] def carrier (E : FinHilbCat.{u}) : Type u := E.obj.carrier

/-- Coercion of an object of `FinHilbCat` to its underlying vector space type. -/
instance instCoeSort : CoeSort FinHilbCat.{u} (Type u) := ⟨FinHilbCat.carrier⟩

attribute [coe] FinHilbCat.carrier

@[simp] theorem obj_carrier (E : FinHilbCat.{u}) : E.obj.carrier = E.carrier := rfl

/-- Every object of `FinHilbCat` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional (E : FinHilbCat.{u}) : FiniteDimensional ℝ E := E.property

/-- Every object of `FinHilbCat` inherits its `NormedAddCommGroup` structure. -/
instance instNormedAddCommGroup (E : FinHilbCat.{u}) : NormedAddCommGroup E :=
  E.obj.normedAddCommGroup

/-- Every object of `FinHilbCat` inherits its `InnerProductSpace ℝ` structure. -/
instance instInnerProductSpace (E : FinHilbCat.{u}) : InnerProductSpace ℝ E :=
  E.obj.innerProductSpace

/-- Every object of `FinHilbCat` inherits its `CompleteSpace` structure. -/
instance instCompleteSpace (E : FinHilbCat.{u}) : CompleteSpace E := E.obj.completeSpace

/-- Bundle a finite-dimensional real inner-product space as an object of `FinHilbCat`. -/
noncomputable abbrev of (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : FinHilbCat.{u} :=
  ⟨TauCeti.HilbertCat.of ℝ E, inferInstanceAs (FiniteDimensional ℝ E)⟩

/-- The canonical `n`-dimensional Euclidean space `ℝ^n` as an object of `FinHilbCat`. -/
noncomputable abbrev space (n : ℕ) : FinHilbCat.{0} := of (EuclideanSpace ℝ (Fin n))

/-- The underlying carrier of `space n` is `EuclideanSpace ℝ (Fin n)`. -/
theorem space_def (n : ℕ) : (space n).carrier = EuclideanSpace ℝ (Fin n) := rfl

/-- The canonical zero-dimensional unit Hilbert space `PUnit` in `FinHilbCat`. -/
noncomputable abbrev unitObj : FinHilbCat.{u} := of PUnit.{u + 1}

/-- The underlying carrier of `unitObj` is `PUnit`. -/
theorem unitObj_def : (unitObj.{u}).carrier = PUnit.{u + 1} := rfl

/-- The full inclusion functor from `FinHilbCat` into `TauCeti.HilbertCat ℝ`. -/
noncomputable abbrev toHilbertCat : FinHilbCat.{u} ⥤ TauCeti.HilbertCat.{0, u} ℝ :=
  isFinDimHilbert.ι

section

variable {E F G : FinHilbCat.{u}}

/-- Morphisms in `FinHilbCat` are equal when their underlying continuous linear maps agree
pointwise. -/
@[ext] theorem hom_ext_apply {f g : E ⟶ F} (h : ∀ x : E, f.hom x = g.hom x) : f = g :=
  ObjectProperty.hom_ext isFinDimHilbert (ContinuousLinearMap.ext h)

/-- Morphisms in `FinHilbCat` are equal when their underlying continuous linear maps coincide. -/
theorem hom_ext {f g : E ⟶ F} (h : f.hom = g.hom) : f = g :=
  ObjectProperty.hom_ext isFinDimHilbert h

private theorem congr_hom {f g : E ⟶ F} (h : f = g) (x : E) : f.hom x = g.hom x :=
  congrArg (fun k : E ⟶ F ↦ k.hom x) h

/-- Underlying continuous linear map of a composite morphism in `FinHilbCat`. -/
theorem comp_hom (f : E ⟶ F) (g : F ⟶ G) : (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Package a continuous `ℝ`-linear map as a morphism in `FinHilbCat`. -/
@[expose] noncomputable def ofCLM (L : E →L[ℝ] F) : E ⟶ F := ObjectProperty.homMk L

@[simp] theorem ofCLM_hom (L : E →L[ℝ] F) : (ofCLM L).hom = L := rfl

end

/-- Underlying continuous linear map of the identity morphism in `FinHilbCat`. -/
theorem id_hom (E : FinHilbCat.{u}) : (𝟙 E : E ⟶ E).hom = ContinuousLinearMap.id ℝ E := rfl

/-- Package a real `b × a` matrix as a morphism `space a ⟶ space b` in `FinHilbCat`. -/
@[expose] noncomputable def ofMatrix {a b : ℕ} (M : Matrix (Fin b) (Fin a) ℝ) :
    space a ⟶ space b :=
  ofCLM M.toEuclideanLin.toContinuousLinearMap

@[simp] theorem ofMatrix_hom {a b : ℕ} (M : Matrix (Fin b) (Fin a) ℝ) :
    (ofMatrix M).hom = M.toEuclideanLin.toContinuousLinearMap := rfl

/-! ### Cartesian Monoidal and Left-Additive Structure -/

/-- The orthogonal direct sum (`L^2` product) of two objects in `FinHilbCat`. -/
noncomputable abbrev prodObj (E F : FinHilbCat.{u}) : FinHilbCat.{u} :=
  of (WithLp 2 (E × F))

/-- The underlying carrier of `prodObj E F` is `WithLp 2 (E × F)`. -/
theorem prodObj_def (E F : FinHilbCat.{u}) : (prodObj E F).carrier = WithLp 2 (E × F) := rfl

private theorem withLp_ext {α : Type*} {β : Type*} {p q : WithLp 2 (α × β)}
    (h1 : p.ofLp.1 = q.ofLp.1) (h2 : p.ofLp.2 = q.ofLp.2) : p = q :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h1 h2)

/-- `unitObj` is a canonical singleton Hilbert space. -/
instance instUniqueUnitObj : Unique ↥(unitObj.{u}) :=
  inferInstanceAs (Unique PUnit.{u + 1})

/-- First projection continuous linear map from `WithLp 2 (E × F)`. -/
@[expose] noncomputable def fstCLM (E F : FinHilbCat.{u}) : prodObj E F →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E F).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap

/-- Second projection continuous linear map from `WithLp 2 (E × F)`. -/
@[expose] noncomputable def sndCLM (E F : FinHilbCat.{u}) : prodObj E F →L[ℝ] F :=
  (ContinuousLinearMap.snd ℝ E F).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap

/-- Pairing continuous linear map into `WithLp 2 (E × F)`. -/
@[expose] noncomputable def pairCLM {T E F : FinHilbCat.{u}} (f : T →L[ℝ] E) (g : T →L[ℝ] F) :
    T →L[ℝ] prodObj E F :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp (f.prod g)

/-- The chosen terminal limit cone in `FinHilbCat` on `unitObj`. -/
noncomputable abbrev terminalLimitCone : LimitCone (Functor.empty.{0} FinHilbCat.{u}) where
  cone := { pt := unitObj.{u}, π := { app := fun j ↦ j.as.elim } }
  isLimit := IsLimit.mk (fun _ ↦ ofCLM 0) (fun _ j ↦ j.as.elim)
    (fun _ _ _ ↦ hom_ext_apply fun _ ↦ Subsingleton.elim _ _)

/-- The chosen binary product limit cone in `FinHilbCat` on `prodObj E F`. -/
noncomputable abbrev binaryProductLimitCone (E F : FinHilbCat.{u}) : LimitCone (pair E F) where
  cone := BinaryFan.mk (ofCLM (fstCLM E F)) (ofCLM (sndCLM E F))
  isLimit := BinaryFan.IsLimit.mk _ (fun f g ↦ ofCLM (pairCLM f.hom g.hom))
    (fun _ _ ↦ hom_ext_apply fun _ ↦ rfl) (fun _ _ ↦ hom_ext_apply fun _ ↦ rfl)
    fun _ _ _ h1 h2 ↦ hom_ext_apply fun x ↦ (WithLp.equiv 2 (E × F)).injective (Prod.ext
      (congrArg (fun k : _ ↦ k.hom x) h1) (congrArg (fun k : _ ↦ k.hom x) h2))

/-- The canonical Cartesian monoidal structure on `FinHilbCat`. -/
noncomputable instance instCartesianMonoidalCategory :
    CartesianMonoidalCategory FinHilbCat.{u} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts terminalLimitCone binaryProductLimitCone

@[simp] theorem tensorObj_carrier (E F : FinHilbCat.{u}) :
    (E ⊗ F).carrier = WithLp 2 (E × F) := rfl

@[simp] theorem tensorUnit_carrier :
    (𝟙_ FinHilbCat.{u}).carrier = PUnit.{u + 1} := rfl

@[simp] theorem fst_hom (E F : FinHilbCat.{u}) : (fst E F).hom = fstCLM E F := rfl

@[simp] theorem snd_hom (E F : FinHilbCat.{u}) : (snd E F).hom = sndCLM E F := rfl

@[simp] theorem lift_hom {T E F : FinHilbCat.{u}} (f : T ⟶ E) (g : T ⟶ F) :
    (lift f g).hom = pairCLM f.hom g.hom := rfl

@[simp] theorem tensorHom_hom {E₁ F₁ E₂ F₂ : FinHilbCat.{u}} (f : E₁ ⟶ F₁) (g : E₂ ⟶ F₂) :
    (f ⊗ₘ g).hom = pairCLM (f.hom.comp (fstCLM E₁ E₂)) (g.hom.comp (sndCLM E₁ E₂)) := rfl

/-- Inner product formula on the Cartesian product `E ⊗ F` in terms of its projections. -/
theorem tensorObj_inner_apply (E F : FinHilbCat.{u}) (p q : ↥(E ⊗ F)) :
    inner ℝ p q = inner ℝ ((fst E F).hom p) ((fst E F).hom q) +
      inner ℝ ((snd E F).hom p) ((snd E F).hom q) :=
  WithLp.prod_inner_apply p q

section

variable {E F : FinHilbCat.{u}}

/-- Underlying continuous linear map of the zero morphism in `FinHilbCat`. -/
theorem zero_hom : (0 : E ⟶ F).hom = 0 := rfl

@[simp] theorem add_hom (f g : E ⟶ F) : (f + g).hom = f.hom + g.hom := rfl

@[simp] theorem neg_hom (f : E ⟶ F) : (-f).hom = -f.hom := rfl

@[simp] theorem sub_hom (f g : E ⟶ F) : (f - g).hom = f.hom - g.hom := rfl

end

/-- `FinHilbCat` is a Cartesian left-additive category whose morphism monoids are definitionally
`(Preadditive.homGroup E F).toAddCommMonoid`. -/
noncomputable instance instCartesianLeftAdditiveCategory :
    CartesianLeftAdditiveCategory FinHilbCat.{u} where
  homMonoid E F := (Preadditive.homGroup E F).toAddCommMonoid
  comp_add _ _ _ := hom_ext (ContinuousLinearMap.add_comp _ _ _)
  comp_zero _ := hom_ext (ContinuousLinearMap.zero_comp _)
  add_fst _ _ := hom_ext (ContinuousLinearMap.comp_add _ _ _)
  zero_fst := hom_ext (ContinuousLinearMap.comp_zero _)
  add_snd _ _ := hom_ext (ContinuousLinearMap.comp_add _ _ _)
  zero_snd := hom_ext (ContinuousLinearMap.comp_zero _)

/-! ### Explicit Pullbacks via Kernel Submodules -/

section Pullbacks

variable {X Y Z : FinHilbCat.{u}}

/-- Subspace `{(x, y) ∈ X ⊕ Y | f x = g y}` defining a pullback in `FinHilbCat`. -/
@[expose] noncomputable def pullbackSubmodule (f : X ⟶ Z) (g : Y ⟶ Z) :
    Submodule ℝ (WithLp 2 (X × Y)) where
  carrier := { p | f.hom p.ofLp.1 = g.hom p.ofLp.2 }
  zero_mem' := by simp
  add_mem' ha hb := by simp_all
  smul_mem' c _ hp := by simp_all

/-- The pullback object `X ×_Z Y` as a Hilbert subspace of `WithLp 2 (X × Y)`. -/
@[expose] noncomputable def pullbackObj (f : X ⟶ Z) (g : Y ⟶ Z) : FinHilbCat.{u} :=
  of ↥(pullbackSubmodule f g)

/-- First coordinate projection from the pullback Hilbert space `pullbackObj f g`. -/
@[expose] noncomputable def pullbackFst (f : X ⟶ Z) (g : Y ⟶ Z) : pullbackObj f g ⟶ X :=
  ofCLM ((fstCLM X Y).comp (pullbackSubmodule f g).subtypeL)

/-- Second coordinate projection from the pullback Hilbert space `pullbackObj f g`. -/
@[expose] noncomputable def pullbackSnd (f : X ⟶ Z) (g : Y ⟶ Z) : pullbackObj f g ⟶ Y :=
  ofCLM ((sndCLM X Y).comp (pullbackSubmodule f g).subtypeL)

/-- Commutativity of the explicit pullback square in `FinHilbCat`. -/
theorem pullback_comm (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullbackFst f g ≫ f = pullbackSnd f g ≫ g := by
  ext p
  exact p.property

/-- The explicit pullback cone for a cospan `f : X ⟶ Z`, `g : Y ⟶ Z` in `FinHilbCat`. -/
noncomputable def pullbackCone (f : X ⟶ Z) (g : Y ⟶ Z) : PullbackCone f g :=
  PullbackCone.mk (pullbackFst f g) (pullbackSnd f g) (pullback_comm f g)

/-- `pullbackCone f g` is a limit cone in `FinHilbCat`. -/
noncomputable def isLimitPullbackCone (f : X ⟶ Z) (g : Y ⟶ Z) : IsLimit (pullbackCone f g) :=
  PullbackCone.IsLimit.mk (pullback_comm f g)
    (fun s ↦ ofCLM ((pairCLM s.fst.hom s.snd.hom).codRestrict (pullbackSubmodule f g) fun w ↦
      congr_hom s.condition w))
    (fun _ ↦ hom_ext_apply fun _ ↦ rfl) (fun _ ↦ hom_ext_apply fun _ ↦ rfl)
    fun _ _ h1 h2 ↦ hom_ext_apply fun w ↦
      Subtype.ext (withLp_ext (congr_hom h1 w) (congr_hom h2 w))

/-- Explicit limit existence for cospans in `FinHilbCat`. -/
noncomputable instance instHasLimitCospan (f : X ⟶ Z) (g : Y ⟶ Z) : HasLimit (cospan f g) :=
  HasLimit.mk ⟨pullbackCone f g, isLimitPullbackCone f g⟩

end Pullbacks

/-- `FinHilbCat` has all pullbacks via orthogonal kernel subspaces. -/
noncomputable instance instHasPullbacks : HasPullbacks FinHilbCat.{u} :=
  hasPullbacks_of_hasLimit_cospan FinHilbCat.{u}

/-! ### Hilbert-Space Adjoint Dagger Category -/

/-- The Hilbert-space adjoint dagger category structure on `FinHilbCat`. -/
noncomputable instance instDaggerCategory : DaggerCategory.{u} FinHilbCat.{u} where
  dagger f := ObjectProperty.homMk (TauCeti.dagger f.hom)
  dagger_id _ := ObjectProperty.hom_ext isFinDimHilbert (TauCeti.dagger_id _)
  dagger_comp _ _ := ObjectProperty.hom_ext isFinDimHilbert (TauCeti.dagger_comp _ _)
  dagger_dagger _ := ObjectProperty.hom_ext isFinDimHilbert (TauCeti.dagger_dagger _)

/-- The inclusion `toHilbertCat` intertwines the categorical dagger on `FinHilbCat` with
`TauCeti.dagger`. -/
theorem toHilbertCat_map_dagger {E F : FinHilbCat.{u}} (f : E ⟶ F) :
    toHilbertCat.map (f†) = TauCeti.dagger (toHilbertCat.map f) := rfl

/-- Underlying continuous linear map of the dagger of a morphism in `FinHilbCat`. -/
theorem dagger_hom {E F : FinHilbCat.{u}} (f : E ⟶ F) :
    (f†).hom = ContinuousLinearMap.adjoint f.hom := rfl

section DaggerAdditive

variable {E F : FinHilbCat.{u}}

@[simp] theorem dagger_zero : (0 : E ⟶ F)† = 0 :=
  hom_ext (by rw [dagger_hom, zero_hom, map_zero, zero_hom])

@[simp] theorem dagger_neg (f : E ⟶ F) : (-f)† = -f† :=
  hom_ext (by rw [dagger_hom, neg_hom, neg_hom, map_neg, dagger_hom])

@[simp] theorem dagger_add (f g : E ⟶ F) : (f + g)† = f† + g† :=
  hom_ext (by rw [dagger_hom, add_hom, add_hom, map_add, dagger_hom, dagger_hom])

@[simp] theorem dagger_sub (f g : E ⟶ F) : (f - g)† = f† - g† :=
  hom_ext (by rw [dagger_hom, sub_hom, sub_hom, map_sub, dagger_hom, dagger_hom])

end DaggerAdditive

section DaggerCartesian

/-- The Hilbert-space adjoint of the first projection `fst A B` is the first Cartesian injection
`inlCart A B`. -/
@[reassoc]
theorem dagger_fst (A B : FinHilbCat.{u}) : (fst A B)† = inlCart A B := by
  refine hom_ext (ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun p ↦ ?_)
  rw [dagger_hom, ContinuousLinearMap.adjoint_inner_left]
  change inner ℝ x (WithLp.ofLp p).1 = inner ℝ ((inlCart A B).hom x) p
  rw [tensorObj_inner_apply]
  change inner ℝ x (WithLp.ofLp p).1 =
    inner ℝ x (WithLp.ofLp p).1 + inner ℝ (0 : B) (WithLp.ofLp p).2
  simp

/-- The Hilbert-space adjoint of the second projection `snd A B` is the second Cartesian injection
`inrCart A B`. -/
@[reassoc]
theorem dagger_snd (A B : FinHilbCat.{u}) : (snd A B)† = inrCart A B := by
  refine hom_ext (ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun p ↦ ?_)
  rw [dagger_hom, ContinuousLinearMap.adjoint_inner_left]
  change inner ℝ x (WithLp.ofLp p).2 = inner ℝ ((inrCart A B).hom x) p
  rw [tensorObj_inner_apply]
  change inner ℝ x (WithLp.ofLp p).2 =
    inner ℝ (0 : A) (WithLp.ofLp p).1 + inner ℝ x (WithLp.ofLp p).2
  simp

/-- The Hilbert-space adjoint of the first Cartesian injection `inlCart A B` is `fst A B`. -/
@[reassoc]
theorem dagger_inlCart (A B : FinHilbCat.{u}) : (inlCart A B)† = fst A B := by
  rw [← dagger_fst, DaggerCategory.dagger_dagger]

/-- The Hilbert-space adjoint of the second Cartesian injection `inrCart A B` is `snd A B`. -/
@[reassoc]
theorem dagger_inrCart (A B : FinHilbCat.{u}) : (inrCart A B)† = snd A B := by
  rw [← dagger_snd, DaggerCategory.dagger_dagger]

/-- The Hilbert-space adjoint of a paired morphism `lift f g` is `fst A B ≫ f† + snd A B ≫ g†`. -/
@[simp]
theorem dagger_lift {T A B : FinHilbCat.{u}} (f : T ⟶ A) (g : T ⟶ B) :
    (lift f g)† = fst A B ≫ f† + snd A B ≫ g† := by
  rw [← comp_inlCart_add_comp_inrCart f g, dagger_add, DaggerCategory.dagger_comp,
    DaggerCategory.dagger_comp, dagger_inlCart, dagger_inrCart]

/-- The Hilbert-space adjoint distributes over Cartesian product morphisms `f ⊗ₘ g`. -/
@[reassoc]
theorem dagger_tensorHom {E₁ F₁ E₂ F₂ : FinHilbCat.{u}} (f : E₁ ⟶ F₁) (g : E₂ ⟶ F₂) :
    (f ⊗ₘ g)† = f† ⊗ₘ g† := by
  rw [← lift_fst_comp_snd_comp, dagger_lift, DaggerCategory.dagger_comp,
    DaggerCategory.dagger_comp, dagger_fst, dagger_snd, ← Category.assoc, ← Category.assoc,
    comp_inlCart_add_comp_inrCart, lift_fst_comp_snd_comp]

/-- The Hilbert-space adjoint of the terminal map `toUnit A` is `0`. -/
@[reassoc]
theorem dagger_toUnit (A : FinHilbCat.{u}) : (toUnit A)† = 0 := by
  refine hom_ext_apply fun x ↦ ?_
  have hx : x = 0 := Subsingleton.elim (α := PUnit.{u + 1}) x 0
  simp [hx]

attribute [simp] dagger_fst dagger_snd dagger_inlCart dagger_inrCart dagger_tensorHom dagger_toUnit

end DaggerCartesian

/-- Orthogonal projection identity `p₁ ≫ p₁† + p₂ ≫ p₂† = 𝟙 (X ×_Z Y)` for the explicit
pullback in `FinHilbCat`. -/
theorem pullback_fst_snd_dagger_sum {X Y Z : FinHilbCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullbackFst f g ≫ (pullbackFst f g)† + pullbackSnd f g ≫ (pullbackSnd f g)† =
      𝟙 (pullbackObj f g) := by
  refine hom_ext (ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_)
  rw [add_hom, comp_hom, comp_hom, dagger_hom, dagger_hom, id_hom, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  exact (WithLp.prod_inner_apply x.val y.val).symm

/-! ### Canonical Cartesian Reverse Derivative Structure -/

section ReverseDerivative

/-- The canonical reverse derivative on `FinHilbCat`, defined for every linear morphism
`f : A ⟶ B` by `snd A B ≫ f† : A ⊗ B ⟶ A`. -/
@[expose] noncomputable def linRevDeriv {A B : FinHilbCat.{u}} (f : A ⟶ B) : A ⊗ B ⟶ A :=
  snd A B ≫ f†

/-- Definitional unfolding of `linRevDeriv`. -/
theorem linRevDeriv_def {A B : FinHilbCat.{u}} (f : A ⟶ B) :
    linRevDeriv f = snd A B ≫ f† := rfl

private theorem linRevDeriv_linRevDeriv {A B : FinHilbCat.{u}} (f : A ⟶ B) :
    linRevDeriv (linRevDeriv f) = snd (A ⊗ B) A ≫ f ≫ inrCart A B := by
  simp only [linRevDeriv_def, DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger,
    dagger_snd]

/-- The canonical Cartesian reverse derivative category structure on `FinHilbCat`, with reverse
derivative `revDeriv := linRevDeriv`. -/
noncomputable instance instCartesianReverseDerivativeCategory :
    CartesianReverseDerivativeCategory FinHilbCat.{u} where
  revDeriv := linRevDeriv
  revDeriv_add f g := by simp only [linRevDeriv_def, dagger_add, comp_add]
  revDeriv_zero {A B} := by simp only [linRevDeriv_def, dagger_zero, comp_zero]
  lift_add_revDeriv a b c f := by
    simp only [linRevDeriv_def, lift_snd_assoc, Preadditive.add_comp]
  lift_zero_revDeriv a f := by
    simp only [linRevDeriv_def, lift_snd_assoc, zero_comp]
  revDeriv_id A := by simp only [linRevDeriv_def, DaggerCategory.dagger_id, Category.comp_id]
  revDeriv_fst A B := by simp only [linRevDeriv_def, dagger_fst]
  revDeriv_snd A B := by simp only [linRevDeriv_def, dagger_snd]
  revDeriv_lift f g := by
    simp only [linRevDeriv_def, dagger_lift, comp_add, tensorHom_snd_assoc]
  revDeriv_toUnit A := by simp only [linRevDeriv_def, dagger_toUnit, comp_zero]
  revDeriv_comp f g := by
    simp only [linRevDeriv_def, DaggerCategory.dagger_comp, Category.assoc, lift_map_assoc,
      Category.comp_id, lift_snd_assoc]
  revDeriv_linear_snd f := by
    simp only [linRevDeriv_def, DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger,
      dagger_inrCart, dagger_snd, Category.assoc, inrCart_snd, Category.comp_id, Category.id_comp,
      lift_snd_assoc, tensorHom_snd_assoc]
  revDeriv_symm f := by
    simp only [linRevDeriv_linRevDeriv, Category.assoc, inrCart_snd, Category.comp_id,
      Category.id_comp, tensorHom_snd_assoc, prodInterchange_snd_assoc]

/-- In `FinHilbCat`, the reverse derivative `revDeriv f` coincides with `linRevDeriv f`. -/
theorem revDeriv_eq_linRevDeriv {A B : FinHilbCat.{u}} (f : A ⟶ B) :
    revDeriv f = linRevDeriv f := rfl

/-- In `FinHilbCat`, the reverse-derivative linear dagger `linearDagger f` coincides with the
Hilbert-space adjoint `f†`. -/
theorem linearDagger_eq_dagger {A B : FinHilbCat.{u}} (f : A ⟶ B) :
    linearDagger f = f† := by
  rw [linearDagger_def, revDeriv_eq_linRevDeriv, linRevDeriv_def, inrCart_snd_assoc]

end ReverseDerivative

/-! ### Tangent Structure and Non-Singularity Characterization -/

local notation "FinHilbD" => IsTangentSubmersion.morphismProperty FinHilbCat
local notation "HDB" => DisplayDifferentialBundle FinHilbCat FinHilbD

/-- The canonical preadditive Cartesian tangent category structure on `FinHilbCat`. -/
noncomputable instance instTangentCategory : TangentCategory FinHilbCat.{u} :=
  TangentCategory.ofPreadditiveCartesian FinHilbCat.{u}

/-- Display class of tangent submersions (split epimorphisms) in `FinHilbCat`. -/
instance instIsTangentDisplayClass :
    IsTangentDisplayClass (IsTangentSubmersion.morphismProperty FinHilbCat.{u}) :=
  IsTangentDisplayClass.ofPreadditiveCartesian FinHilbCat.{u}

/-- Every tangent projection `p.app X` in `FinHilbCat` is a tangent submersion. -/
instance instIsProper :
    IsTangentDisplayClass.IsProper (IsTangentSubmersion.morphismProperty FinHilbCat.{u}) :=
  IsTangentDisplayClass.isProper_ofPreadditiveCartesian FinHilbCat.{u}

/-- Coassociativity for the split-idempotent lift `lift e (𝟙 X - e)`. -/
theorem splitIdemp_coassoc {X : FinHilbCat.{u}} (e : X ⟶ X) (he : e ≫ e = e) :
    lift e (𝟙 X - e) ≫ ℓ.app X = lift e (𝟙 X - e) ≫ T.map (lift e (𝟙 X - e)) := by
  dsimp only [TangentCategory.ofPreadditiveCartesian_T, diagEndofunctor_obj, diagEndofunctor_map,
    TangentCategory.ofPreadditiveCartesian_ℓ_app]
  apply CartesianMonoidalCategory.hom_ext <;> apply CartesianMonoidalCategory.hom_ext <;>
    simp [Preadditive.comp_sub, Preadditive.sub_comp, he]

/-- In `FinHilbCat`, `E.liftMap` equals `lift (E.proj ≫ E.zero) (𝟙 _ - E.proj ≫ E.zero)`. -/
theorem liftMap_eq_ofPreadditiveCartesian (E : HDB) :
    E.liftMap = lift (E.proj ≫ E.zero) (𝟙 E.total - E.proj ≫ E.zero) := by
  let e : E.total ⟶ E.total := E.proj ≫ E.zero
  let lm : E.total ⟶ E.total ⊗ E.total := E.liftMap
  let b : E.total ⟶ E.total := lm ≫ snd E.total E.total
  have ha : lm ≫ fst E.total E.total = e := E.liftMap_proj
  have he : e ≫ e = e := by simp only [e, Category.assoc, E.zero_proj_assoc]
  let u : E.total ⟶ E.total ⊗ E.total := lift e (𝟙 E.total - e)
  have hli : (Lift.liftIdemp E.toLift : E.total ⊗ E.total ⟶ E.total ⊗ E.total) = e ⊗ₘ e :=
    (Lift.liftIdemp_eq E.toLift).trans ((T.map_comp _ _).symm.trans (congrArg T.map E.liftMap_proj))
  have hfi : (Lift.freeIdemp E.toLift : E.total ⊗ E.total ⟶ E.total ⊗ E.total) =
      fst E.total E.total ≫ lift (𝟙 E.total) 0 :=
    Lift.freeIdemp_eq E.toLift
  have hu : u ≫ Lift.liftIdemp E.toLift = u ≫ Lift.freeIdemp E.toLift := by
    have heq : u ≫ (e ⊗ₘ e) = u ≫ (fst E.total E.total ≫ lift (𝟙 E.total) 0) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [u, Category.assoc, tensorHom_fst, lift_fst, lift_fst_assoc, he, Category.comp_id]
      · simp only [u, Category.assoc, tensorHom_snd, lift_snd, lift_snd_assoc,
          Preadditive.sub_comp, Category.id_comp, he, sub_self, comp_zero]
    exact (congrArg (u ≫ ·) hli).trans (heq.trans (congrArg (u ≫ ·) hfi).symm)
  obtain ⟨l, hl, -⟩ := (Lift.isNonSingular_iff_existsUnique E.toLift).mp E.isNonSingular 0 u hu
  let l' : E.total ⟶ E.total := l
  have hl' : l' ≫ lm = u := hl
  have heb : e ≫ b = 0 := by
    have hz : E.zero ≫ lm = E.zero ≫ lift (𝟙 E.total) 0 := E.zero_liftMap
    have hzs := congrArg (· ≫ snd E.total E.total) hz
    simp only [Category.assoc, lift_snd, comp_zero] at hzs
    calc e ≫ b = E.proj ≫ (E.zero ≫ lm ≫ snd E.total E.total) := by simp only [e, b, Category.assoc]
      _ = 0 := by rw [hzs, comp_zero]
  have hbb : b ≫ b = b := by
    have hco : lm ≫ lift (lift (fst E.total E.total) 0) (lift 0 (snd E.total E.total)) =
        lm ≫ (lm ⊗ₘ lm) := E.liftMap_coassoc
    have hc :=
      congrArg (· ≫ snd (E.total ⊗ E.total) (E.total ⊗ E.total) ≫ snd E.total E.total) hco
    simp only [Category.assoc, lift_snd_assoc, lift_snd, tensorHom_snd_assoc] at hc
    simpa only [b, Category.assoc] using hc.symm
  have hlb : l' ≫ b = 𝟙 E.total - e := by
    have hs := (Category.assoc l' lm (snd E.total E.total)).symm.trans
      (congrArg (· ≫ snd E.total E.total) hl')
    simpa only [u, b, lift_snd] using hs
  have hb_eq : b = 𝟙 E.total - e := by
    calc b = (𝟙 E.total - e) ≫ b := by rw [Preadditive.sub_comp, Category.id_comp, heb, sub_zero]
      _ = (l' ≫ b) ≫ b := by rw [hlb]
      _ = 𝟙 E.total - e := by rw [Category.assoc, hbb, hlb]
  change lm = lift e (𝟙 E.total - e)
  exact CartesianMonoidalCategory.hom_ext _ _ (by simpa only [lift_fst] using ha)
    (by simpa only [b, lift_snd] using hb_eq)

private noncomputable def isLimit_iter_of_isLimit {J : Type*} [Category* J]
    {K : J ⥤ FinHilbCat.{u}} {c : Cone K} (hc : IsLimit c) :
    ∀ k, IsLimit ((iter (T (C := FinHilbCat.{u})) k).mapCone c)
  | 0 => hc
  | k + 1 => iter_succ (T (C := FinHilbCat.{u})) k ▸
      isLimitOfPreserves (diagEndofunctor FinHilbCat.{u}) (isLimit_iter_of_isLimit hc k)

/-- Every split idempotent `e : X ⟶ X` defines a non-singular lift `lift e (𝟙 X - e)`. -/
theorem isNonSingular_lift_splitIdemp {X : FinHilbCat.{u}} (e : X ⟶ X) (he : e ≫ e = e) :
    Lift.IsNonSingular (⟨X, lift e (𝟙 X - e), splitIdemp_coassoc e he⟩ : Lift FinHilbCat.{u}) := by
  set L : Lift FinHilbCat.{u} := ⟨X, lift e (𝟙 X - e), splitIdemp_coassoc e he⟩
  have hp : L.a ≫ p.app L.A = e := lift_fst e (𝟙 X - e)
  have hli : (Lift.liftIdemp L : X ⊗ X ⟶ X ⊗ X) = e ⊗ₘ e :=
    (Lift.liftIdemp_eq L).trans ((T.map_comp _ _).symm.trans (congrArg T.map hp))
  have hfi : (Lift.freeIdemp L : X ⊗ X ⟶ X ⊗ X) = fst X X ≫ lift (𝟙 X) 0 :=
    Lift.freeIdemp_eq L
  have hfork : IsLimit (Lift.nonSingularFork L) := by
    refine Fork.IsLimit.mk (Lift.nonSingularFork L)
      (fun s ↦ (s.ι : s.pt ⟶ X ⊗ X) ≫ (fst X X + snd X X)) (fun s ↦ ?_) (fun s m hm ↦ ?_)
    · let si : s.pt ⟶ X ⊗ X := s.ι
      have hcond : si ≫ (e ⊗ₘ e) = si ≫ (fst X X ≫ lift (𝟙 X) 0) :=
        (congrArg (si ≫ ·) hli.symm).trans (s.condition.trans (congrArg (si ≫ ·) hfi))
      have h1 : si ≫ fst X X ≫ e = si ≫ fst X X := by
        have hf := congrArg (· ≫ fst X X) hcond
        simpa only [Category.assoc, tensorHom_fst, lift_fst, Category.comp_id] using hf
      have h2 : si ≫ snd X X ≫ e = 0 := by
        have hs := congrArg (· ≫ snd X X) hcond
        simpa only [Category.assoc, tensorHom_snd, lift_snd, comp_zero] using hs
      change (si ≫ (fst X X + snd X X)) ≫ lift e (𝟙 X - e) = si
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, comp_add, Preadditive.add_comp, h1, h2, add_zero]
      · simp only [Category.assoc, lift_snd, comp_add, Preadditive.add_comp, Preadditive.comp_sub,
          Category.comp_id, h1, h2, sub_self, sub_zero, zero_add]
    · let m' : s.pt ⟶ X := m
      let si : s.pt ⟶ X ⊗ X := s.ι
      have hm' : m' ≫ lift e (𝟙 X - e) = si := hm
      have hsum : lift e (𝟙 X - e) ≫ (fst X X + snd X X) = 𝟙 X := by
        simp only [comp_add, lift_fst, lift_snd, add_sub_cancel]
      change m' = si ≫ (fst X X + snd X X)
      calc m' = m' ≫ lift e (𝟙 X - e) ≫ (fst X X + snd X X) := by rw [hsum, Category.comp_id]
        _ = si ≫ (fst X X + snd X X) := by rw [← Category.assoc, hm']
  exact ⟨fun k ↦ ⟨isLimit_iter_of_isLimit hfork k⟩⟩

end FinHilbCat

end PaperLib.CategoryTheory
