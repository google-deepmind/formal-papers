/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import PaperLib.Algebra.Quandle.Symmetric.Category

import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.GroupTheory.Perm.Sign
import PaperLib.Algebra.Quandle.Symmetric.Constructions

/-!
# Finite Limits, Pullbacks, and Monoidal Slice Categories of Symmetric Racks and Quandles

Establishes finite completeness of `Quandle.SymRackCat` and `Quandle.SymQuandleCat` via terminal
objects (`PUnit`), binary products (`A × B`), and equalizers (`Quandle.SymRack.Equalizer`), proves
preservation of finite limits by `forget` and `forget₂`, constructs explicit pullback limit cones
on `Quandle.SymRack.FiberProd`, equips slice categories `Over X` with scoped Cartesian monoidal and
braided structures, identifies monoidal products in `Over X` with fiber products, and constructs
nontrivial examples including nontrivial `CommGrp (Over X)` objects.

## Main definitions

* `Quandle.SymRackCat.isTerminalPUnit`, `Quandle.SymRackCat.prodBinaryFan`,
  `Quandle.SymRackCat.prodBinaryFanIsLimit`, `Quandle.SymRackCat.equalizerFork`,
  `Quandle.SymRackCat.equalizerForkIsLimit`, `Quandle.SymRackCat.fiberProdPullbackCone`,
  `Quandle.SymRackCat.fiberProdIsLimit`, `Quandle.SymRackCat.pullbackIsoFiberProd`,
  `Quandle.SymRackCat.overTensorIsoFiberProd`, `Quandle.SymRackCat.commGrpOverTrivial`:
  explicit finite limit cones, pullback isomorphisms, monoidal slice identifications, and trivial
  internal commutative group objects in `Quandle.SymRackCat`.
* `Quandle.SymQuandleCat.isTerminalPUnit`, `Quandle.SymQuandleCat.prodBinaryFan`,
  `Quandle.SymQuandleCat.prodBinaryFanIsLimit`, `Quandle.SymQuandleCat.equalizerFork`,
  `Quandle.SymQuandleCat.equalizerForkIsLimit`, `Quandle.SymQuandleCat.fiberProdPullbackCone`,
  `Quandle.SymQuandleCat.fiberProdIsLimit`, `Quandle.SymQuandleCat.pullbackIsoFiberProd`,
  `Quandle.SymQuandleCat.overTensorIsoFiberProd`, `Quandle.SymQuandleCat.commGrpOverTrivial`:
  the corresponding constructions in `Quandle.SymQuandleCat`.

## Main results

* `Quandle.SymRackCat.instHasFiniteLimits`, `Quandle.SymRackCat.hasPullbacks`,
  `Quandle.SymRackCat.instPreservesFiniteLimitsForget`: finite completeness of `SymRackCat` and
  preservation of finite limits by `forget SymRackCat`.
* `Quandle.SymQuandleCat.instHasFiniteLimits`, `Quandle.SymQuandleCat.hasPullbacks`,
  `Quandle.SymQuandleCat.instPreservesFiniteLimitsForget₂`,
  `Quandle.SymQuandleCat.instPreservesFiniteLimitsForget`: finite completeness of `SymQuandleCat`
  and preservation of finite limits by `forget₂ SymQuandleCat SymRackCat` and
  `forget SymQuandleCat`.
* `Quandle.SymRackCat.lift_comp_pullbackIsoFiberProd_hom`,
  `Quandle.SymQuandleCat.lift_comp_pullbackIsoFiberProd_hom`: compatibility of universal pullback
  lifts with `pullbackIsoFiberProd`.
* `Quandle.SymRack.exists_nontrivial_fiberProd_punit_nonInvolutory`,
  `Quandle.SymRack.exists_nontrivial_fiberProd_proper`,
  `Quandle.SymRack.exists_nontrivial_equalizer_proper`,
  `Quandle.SymQuandleCat.exists_nontrivial_commGrpOver`: nontriviality and properness examples
  for equalizers, fiber products, and internal commutative group objects in slice categories.

## References

* S. Kamada and K. Oshiro, *Homology groups of symmetric quandles and cocycle invariants of links
  and surface-links*, Trans. Amer. Math. Soc. **362** (2010), 5501–5527,
  DOI `10.1090/s0002-9947-2010-05131-1`.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer, New York (1971), DOI `10.1007/978-1-4612-9839-7`.
* M. Elhamdadi and S. Nelson, *Quandles: An Introduction to the Algebra of Knots*, Student
  Mathematical Library **74**, American Mathematical Society, Providence, RI (2015),
  DOI `10.1090/stml/074`.
* Biswadeep Karmakar, Deepanshi Saraf, Mahender Singh, *Generalized (co)homology of symmetric
  quandles over homogeneous Beck modules*, arXiv:2401.14143 (2024) (source licensed under CC BY
  4.0).

## Tags

symmetric rack, symmetric quandle, finite limits, pullbacks, fiber product, slice category,
Cartesian monoidal category, commutative group object
-/

public section

universe v

open CategoryTheory Limits
open scoped Quandles

namespace Quandle

/-! ### Terminal Objects, Binary Products, Equalizers, and Finite Limits -/

namespace SymRackCat

section Limits

/-- The singleton symmetric rack `of PUnit` is terminal in `Quandle.SymRackCat`. -/
@[expose]
def isTerminalPUnit : IsTerminal (of PUnit.{v + 1}) :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ ofHom { toFun _ := PUnit.unit, map_act' := rfl, map_symm' _ := rfl })
    (fun _ _ ↦ hom_ext (SymRackHom.ext fun _ ↦ Subsingleton.elim _ _))

/-- The unique morphism into `of PUnit` sends every element to `PUnit.unit`. -/
@[simp]
theorem isTerminalPUnit_from_apply (R : SymRackCat.{v}) (x : R) :
    isTerminalPUnit.from R x = PUnit.unit := rfl

/-- `Quandle.SymRackCat` has a terminal object. -/
instance instHasTerminal : HasTerminal SymRackCat.{v} := isTerminalPUnit.hasTerminal

/-- Explicit binary fan on `of (A × B)` for two objects `A B : SymRackCat`. -/
@[expose]
def prodBinaryFan (A B : SymRackCat.{v}) : BinaryFan A B :=
  BinaryFan.mk (P := of (A × B)) (ofHom (SymRackHom.fst A B)) (ofHom (SymRackHom.snd A B))

/-- The cone point of `prodBinaryFan A B` is `of (A × B)`. -/
@[simp]
theorem prodBinaryFan_pt (A B : SymRackCat.{v}) :
    (prodBinaryFan A B).pt = of (A × B) := rfl

/-- The first projection leg of `prodBinaryFan A B`. -/
@[simp]
theorem prodBinaryFan_fst (A B : SymRackCat.{v}) :
    (prodBinaryFan A B).fst = ofHom (SymRackHom.fst A B) := rfl

/-- The second projection leg of `prodBinaryFan A B`. -/
@[simp]
theorem prodBinaryFan_snd (A B : SymRackCat.{v}) :
    (prodBinaryFan A B).snd = ofHom (SymRackHom.snd A B) := rfl

/-- `prodBinaryFan A B` is a limit cone in `Quandle.SymRackCat`. -/
@[expose]
def prodBinaryFanIsLimit (A B : SymRackCat.{v}) : IsLimit (prodBinaryFan A B) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ ofHom (f.hom.prod g.hom))
    (fun f g ↦ hom_ext (SymRackHom.fst_comp_prod f.hom g.hom))
    (fun f g ↦ hom_ext (SymRackHom.snd_comp_prod f.hom g.hom))
    (fun _ _ _ hm₁ hm₂ ↦ hom_ext (SymRackHom.ext fun t ↦ Prod.ext
      (DFunLike.congr_fun (congrArg Hom.hom hm₁) t)
      (DFunLike.congr_fun (congrArg Hom.hom hm₂) t)))

/-- `Quandle.SymRackCat` has all binary products. -/
instance instHasBinaryProducts : HasBinaryProducts SymRackCat.{v} :=
  have : ∀ {A B : SymRackCat.{v}}, HasLimit (pair A B) := fun {A B} ↦
    HasLimit.mk ⟨prodBinaryFan A B, prodBinaryFanIsLimit A B⟩
  hasBinaryProducts_of_hasLimit_pair SymRackCat.{v}

/-- Explicit equalizer fork on `of (SymRack.Equalizer f.hom g.hom)` in `Quandle.SymRackCat`. -/
@[expose]
def equalizerFork {A B : SymRackCat.{v}} (f g : A ⟶ B) : Fork f g :=
  Fork.ofι (P := of (SymRack.Equalizer f.hom g.hom))
    (ofHom (SymRack.Equalizer.ι f.hom g.hom))
    (hom_ext (SymRack.Equalizer.condition f.hom g.hom))

/-- The cone point of `equalizerFork f g` is `of (SymRack.Equalizer f.hom g.hom)`. -/
@[simp]
theorem equalizerFork_pt {A B : SymRackCat.{v}} (f g : A ⟶ B) :
    (equalizerFork f g).pt = of (SymRack.Equalizer f.hom g.hom) := rfl

/-- The inclusion leg of `equalizerFork f g`. -/
@[simp]
theorem equalizerFork_ι {A B : SymRackCat.{v}} (f g : A ⟶ B) :
    (equalizerFork f g).ι = ofHom (SymRack.Equalizer.ι f.hom g.hom) := rfl

/-- `equalizerFork f g` is a limit cone in `Quandle.SymRackCat`. -/
@[expose]
def equalizerForkIsLimit {A B : SymRackCat.{v}} (f g : A ⟶ B) : IsLimit (equalizerFork f g) :=
  Fork.IsLimit.mk _
    (fun s ↦ ofHom (SymRack.Equalizer.lift s.ι.hom (congrArg Hom.hom s.condition)))
    (fun s ↦ hom_ext (SymRack.Equalizer.lift_ι s.ι.hom (congrArg Hom.hom s.condition)))
    (fun s _ hm ↦ hom_ext (SymRack.Equalizer.hom_ext
      ((congrArg Hom.hom hm).trans
        (SymRack.Equalizer.lift_ι s.ι.hom (congrArg Hom.hom s.condition)).symm)))

/-- `Quandle.SymRackCat` has all equalizers. -/
instance instHasEqualizers : HasEqualizers SymRackCat.{v} :=
  have : ∀ {A B : SymRackCat.{v}} {f g : A ⟶ B}, HasLimit (parallelPair f g) :=
    fun {_ _ f g} ↦ HasLimit.mk ⟨equalizerFork f g, equalizerForkIsLimit f g⟩
  hasEqualizers_of_hasLimit_parallelPair SymRackCat.{v}

/-- `Quandle.SymRackCat` has all finite products. -/
instance instHasFiniteProducts : HasFiniteProducts SymRackCat.{v} :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- `Quandle.SymRackCat` has all finite limits. -/
instance instHasFiniteLimits : HasFiniteLimits SymRackCat.{v} :=
  hasFiniteLimits_of_hasEqualizers_and_finite_products

/-- `Quandle.SymRackCat` has all pullbacks. -/
theorem hasPullbacks : HasPullbacks SymRackCat.{v} := inferInstance

private lemma preservesTerminalForget :
    PreservesLimit (Functor.empty.{0} SymRackCat.{v}) (forget SymRackCat.{v}) :=
  preservesLimit_of_preserves_limit_cone isTerminalPUnit <|
    (isLimitMapConeEmptyConeEquiv (forget SymRackCat.{v}) _).symm <|
      IsTerminal.ofUniqueHom (fun _ ↦ ↾fun _ ↦ PUnit.unit) fun _ _ ↦ by ext

private lemma preservesBinaryProductForget (A B : SymRackCat.{v}) :
    PreservesLimit (pair A B) (forget SymRackCat.{v}) :=
  preservesLimit_of_preserves_limit_cone (prodBinaryFanIsLimit A B) <|
    (isLimitMapConeBinaryFanEquiv (forget SymRackCat.{v}) _ _).symm <|
      BinaryFan.IsLimit.mk _ (fun f g ↦ ↾fun x ↦ (f x, g x)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ _ h₁ h₂ ↦ by
          ext x
          exact Prod.ext (by simpa using ConcreteCategory.congr_hom h₁ x)
            (by simpa using ConcreteCategory.congr_hom h₂ x))

private lemma preservesEqualizerForget {A B : SymRackCat.{v}} (f g : A ⟶ B) :
    PreservesLimit (parallelPair f g) (forget SymRackCat.{v}) :=
  preservesLimit_of_preserves_limit_cone (equalizerForkIsLimit f g) <|
    (isLimitMapConeForkEquiv (forget SymRackCat.{v}) _).symm <|
      Fork.IsLimit.mk' _ fun s ↦ ⟨↾fun t ↦ ⟨s.ι t, ConcreteCategory.congr_hom s.condition t⟩, rfl,
        fun hm ↦ by
          ext t
          exact SymRack.Equalizer.ext (by simpa using ConcreteCategory.congr_hom hm t)⟩

/-- `forget SymRackCat` preserves all finite limits. -/
instance instPreservesFiniteLimitsForget : PreservesFiniteLimits (forget SymRackCat.{v}) :=
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (forget SymRackCat.{v}) :=
    have := preservesTerminalForget.{v}
    preservesLimitsOfShape_pempty_of_preservesTerminal (forget SymRackCat.{v})
  have : PreservesLimitsOfShape (Discrete WalkingPair) (forget SymRackCat.{v}) :=
    ⟨fun {K} ↦
      have := preservesBinaryProductForget (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)
      preservesLimit_of_iso_diagram (forget SymRackCat.{v}) (diagramIsoPair K).symm⟩
  have : PreservesFiniteProducts (forget SymRackCat.{v}) :=
    PreservesFiniteProducts.of_preserves_binary_and_terminal (forget SymRackCat.{v})
  have : PreservesLimitsOfShape WalkingParallelPair (forget SymRackCat.{v}) :=
    ⟨fun {K} ↦
      have := preservesEqualizerForget (K.map .left) (K.map .right)
      preservesLimit_of_iso_diagram (forget SymRackCat.{v}) (diagramIsoParallelPair K).symm⟩
  preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts (forget SymRackCat.{v})

end Limits

end SymRackCat

namespace SymQuandleCat

section Limits

/-- The singleton symmetric quandle `of PUnit` is terminal in `Quandle.SymQuandleCat`. -/
@[expose]
def isTerminalPUnit : IsTerminal (of PUnit.{v + 1}) :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ ofHom { toFun _ := PUnit.unit, map_act' := rfl, map_symm' _ := rfl })
    (fun _ _ ↦ hom_ext (SymRackHom.ext fun _ ↦ Subsingleton.elim _ _))

/-- The unique morphism into `of PUnit` sends every element to `PUnit.unit`. -/
@[simp]
theorem isTerminalPUnit_from_apply (Q : SymQuandleCat.{v}) (x : Q) :
    isTerminalPUnit.from Q x = PUnit.unit := rfl

/-- `Quandle.SymQuandleCat` has a terminal object. -/
instance instHasTerminal : HasTerminal SymQuandleCat.{v} := isTerminalPUnit.hasTerminal

/-- Explicit binary fan on `of (A × B)` for two objects `A B : SymQuandleCat`. -/
@[expose]
def prodBinaryFan (A B : SymQuandleCat.{v}) : BinaryFan A B :=
  BinaryFan.mk (P := of (A × B)) (ofHom (SymRackHom.fst A B)) (ofHom (SymRackHom.snd A B))

/-- The cone point of `prodBinaryFan A B` is `of (A × B)`. -/
@[simp]
theorem prodBinaryFan_pt (A B : SymQuandleCat.{v}) :
    (prodBinaryFan A B).pt = of (A × B) := rfl

/-- The first projection leg of `prodBinaryFan A B`. -/
@[simp]
theorem prodBinaryFan_fst (A B : SymQuandleCat.{v}) :
    (prodBinaryFan A B).fst = ofHom (SymRackHom.fst A B) := rfl

/-- The second projection leg of `prodBinaryFan A B`. -/
@[simp]
theorem prodBinaryFan_snd (A B : SymQuandleCat.{v}) :
    (prodBinaryFan A B).snd = ofHom (SymRackHom.snd A B) := rfl

/-- `prodBinaryFan A B` is a limit cone in `Quandle.SymQuandleCat`. -/
@[expose]
def prodBinaryFanIsLimit (A B : SymQuandleCat.{v}) : IsLimit (prodBinaryFan A B) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ ofHom (f.hom.prod g.hom))
    (fun f g ↦ hom_ext (SymRackHom.fst_comp_prod f.hom g.hom))
    (fun f g ↦ hom_ext (SymRackHom.snd_comp_prod f.hom g.hom))
    (fun _ _ _ hm₁ hm₂ ↦ hom_ext (SymRackHom.ext fun t ↦ Prod.ext
      (DFunLike.congr_fun (congrArg Hom.hom hm₁) t)
      (DFunLike.congr_fun (congrArg Hom.hom hm₂) t)))

/-- `Quandle.SymQuandleCat` has all binary products. -/
instance instHasBinaryProducts : HasBinaryProducts SymQuandleCat.{v} :=
  have : ∀ {A B : SymQuandleCat.{v}}, HasLimit (pair A B) := fun {A B} ↦
    HasLimit.mk ⟨prodBinaryFan A B, prodBinaryFanIsLimit A B⟩
  hasBinaryProducts_of_hasLimit_pair SymQuandleCat.{v}

/-- Explicit equalizer fork on `of (SymRack.Equalizer f.hom g.hom)` in `Quandle.SymQuandleCat`. -/
@[expose]
def equalizerFork {A B : SymQuandleCat.{v}} (f g : A ⟶ B) : Fork f g :=
  Fork.ofι (P := of (SymRack.Equalizer f.hom g.hom))
    (ofHom (SymRack.Equalizer.ι f.hom g.hom))
    (hom_ext (SymRack.Equalizer.condition f.hom g.hom))

/-- The cone point of `equalizerFork f g` is `of (SymRack.Equalizer f.hom g.hom)`. -/
@[simp]
theorem equalizerFork_pt {A B : SymQuandleCat.{v}} (f g : A ⟶ B) :
    (equalizerFork f g).pt = of (SymRack.Equalizer f.hom g.hom) := rfl

/-- The inclusion leg of `equalizerFork f g`. -/
@[simp]
theorem equalizerFork_ι {A B : SymQuandleCat.{v}} (f g : A ⟶ B) :
    (equalizerFork f g).ι = ofHom (SymRack.Equalizer.ι f.hom g.hom) := rfl

/-- `equalizerFork f g` is a limit cone in `Quandle.SymQuandleCat`. -/
@[expose]
def equalizerForkIsLimit {A B : SymQuandleCat.{v}} (f g : A ⟶ B) : IsLimit (equalizerFork f g) :=
  Fork.IsLimit.mk _
    (fun s ↦ ofHom (SymRack.Equalizer.lift s.ι.hom (congrArg Hom.hom s.condition)))
    (fun s ↦ hom_ext (SymRack.Equalizer.lift_ι s.ι.hom (congrArg Hom.hom s.condition)))
    (fun s _ hm ↦ hom_ext (SymRack.Equalizer.hom_ext
      ((congrArg Hom.hom hm).trans
        (SymRack.Equalizer.lift_ι s.ι.hom (congrArg Hom.hom s.condition)).symm)))

/-- `Quandle.SymQuandleCat` has all equalizers. -/
instance instHasEqualizers : HasEqualizers SymQuandleCat.{v} :=
  have : ∀ {A B : SymQuandleCat.{v}} {f g : A ⟶ B}, HasLimit (parallelPair f g) :=
    fun {_ _ f g} ↦ HasLimit.mk ⟨equalizerFork f g, equalizerForkIsLimit f g⟩
  hasEqualizers_of_hasLimit_parallelPair SymQuandleCat.{v}

/-- `Quandle.SymQuandleCat` has all finite products. -/
instance instHasFiniteProducts : HasFiniteProducts SymQuandleCat.{v} :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- `Quandle.SymQuandleCat` has all finite limits. -/
instance instHasFiniteLimits : HasFiniteLimits SymQuandleCat.{v} :=
  hasFiniteLimits_of_hasEqualizers_and_finite_products

/-- `Quandle.SymQuandleCat` has all pullbacks. -/
theorem hasPullbacks : HasPullbacks SymQuandleCat.{v} := inferInstance

private lemma preservesTerminalForget₂ :
    PreservesLimit (Functor.empty.{0} SymQuandleCat.{v})
      (forget₂ SymQuandleCat.{v} SymRackCat.{v}) :=
  preservesLimit_of_preserves_limit_cone isTerminalPUnit <|
    (isLimitMapConeEmptyConeEquiv _ _).symm SymRackCat.isTerminalPUnit

private lemma preservesBinaryProductForget₂ (A B : SymQuandleCat.{v}) :
    PreservesLimit (pair A B) (forget₂ SymQuandleCat.{v} SymRackCat.{v}) :=
  preservesLimit_of_preserves_limit_cone (prodBinaryFanIsLimit A B) <|
    (isLimitMapConeBinaryFanEquiv _ _ _).symm (SymRackCat.prodBinaryFanIsLimit _ _)

private lemma preservesEqualizerForget₂ {A B : SymQuandleCat.{v}} (f g : A ⟶ B) :
    PreservesLimit (parallelPair f g) (forget₂ SymQuandleCat.{v} SymRackCat.{v}) :=
  preservesLimit_of_preserves_limit_cone (equalizerForkIsLimit f g) <|
    (isLimitMapConeForkEquiv _ _).symm (SymRackCat.equalizerForkIsLimit _ _)

/-- `forget₂ SymQuandleCat SymRackCat` preserves all finite limits. -/
instance instPreservesFiniteLimitsForget₂ :
    PreservesFiniteLimits (forget₂ SymQuandleCat.{v} SymRackCat.{v}) :=
  have : PreservesLimitsOfShape (Discrete PEmpty.{1})
      (forget₂ SymQuandleCat.{v} SymRackCat.{v}) :=
    have := preservesTerminalForget₂.{v}
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  have : PreservesLimitsOfShape (Discrete WalkingPair)
      (forget₂ SymQuandleCat.{v} SymRackCat.{v}) :=
    ⟨fun {K} ↦
      have := preservesBinaryProductForget₂ (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)
      preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  have : PreservesFiniteProducts (forget₂ SymQuandleCat.{v} SymRackCat.{v}) :=
    PreservesFiniteProducts.of_preserves_binary_and_terminal _
  have : PreservesLimitsOfShape WalkingParallelPair
      (forget₂ SymQuandleCat.{v} SymRackCat.{v}) :=
    ⟨fun {K} ↦
      have := preservesEqualizerForget₂ (K.map .left) (K.map .right)
      preservesLimit_of_iso_diagram _ (diagramIsoParallelPair K).symm⟩
  preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts _

/-- `forget SymQuandleCat` preserves all finite limits. -/
instance instPreservesFiniteLimitsForget : PreservesFiniteLimits (forget SymQuandleCat.{v}) :=
  preservesFiniteLimits_of_natIso
    (eqToIso (HasForget₂.forget_comp (C := SymQuandleCat.{v}) (D := SymRackCat.{v})))

end Limits

end SymQuandleCat

/-! ### Fiber Product Pullbacks, Monoidal Slice Categories, and Non-Vacuity Examples -/

namespace SymRackCat

section Pullbacks

variable {A B X : SymRackCat.{v}} (f : A ⟶ X) (g : B ⟶ X)

/-- Explicit pullback cone on `of (SymRack.FiberProd f.hom g.hom)` in `Quandle.SymRackCat`. -/
@[expose]
def fiberProdPullbackCone : PullbackCone f g :=
  PullbackCone.mk (W := of (SymRack.FiberProd f.hom g.hom))
    (ofHom (SymRack.FiberProd.fst f.hom g.hom)) (ofHom (SymRack.FiberProd.snd f.hom g.hom))
    (hom_ext (SymRack.FiberProd.condition f.hom g.hom))

/-- The cone point of `fiberProdPullbackCone f g` is `of (SymRack.FiberProd f.hom g.hom)`. -/
@[simp]
theorem fiberProdPullbackCone_pt :
    (fiberProdPullbackCone f g).pt = of (SymRack.FiberProd f.hom g.hom) := rfl

/-- The first projection leg of `fiberProdPullbackCone f g`. -/
@[simp]
theorem fiberProdPullbackCone_fst :
    (fiberProdPullbackCone f g).fst = ofHom (SymRack.FiberProd.fst f.hom g.hom) := rfl

/-- The second projection leg of `fiberProdPullbackCone f g`. -/
@[simp]
theorem fiberProdPullbackCone_snd :
    (fiberProdPullbackCone f g).snd = ofHom (SymRack.FiberProd.snd f.hom g.hom) := rfl

/-- `fiberProdPullbackCone f g` is a limit pullback cone in `Quandle.SymRackCat`. -/
@[expose]
def fiberProdIsLimit : IsLimit (fiberProdPullbackCone f g) :=
  PullbackCone.IsLimit.mk (hom_ext (SymRack.FiberProd.condition f.hom g.hom))
    (fun s ↦ ofHom (SymRack.FiberProd.lift s.fst.hom s.snd.hom (congrArg Hom.hom s.condition)))
    (fun s ↦ hom_ext (SymRack.FiberProd.lift_fst s.fst.hom s.snd.hom
      (congrArg Hom.hom s.condition)))
    (fun s ↦ hom_ext (SymRack.FiberProd.lift_snd s.fst.hom s.snd.hom
      (congrArg Hom.hom s.condition)))
    (fun s _ hm₁ hm₂ ↦ hom_ext (SymRack.FiberProd.hom_ext
      ((congrArg Hom.hom hm₁).trans
        (SymRack.FiberProd.lift_fst s.fst.hom s.snd.hom (congrArg Hom.hom s.condition)).symm)
      ((congrArg Hom.hom hm₂).trans
        (SymRack.FiberProd.lift_snd s.fst.hom s.snd.hom (congrArg Hom.hom s.condition)).symm)))

/-- Canonical isomorphism `pullback f g ≅ of (SymRack.FiberProd f.hom g.hom)` in `SymRackCat`. -/
@[expose]
noncomputable def pullbackIsoFiberProd :
    pullback f g ≅ of (SymRack.FiberProd f.hom g.hom) :=
  (limit.isLimit (cospan f g)).conePointUniqueUpToIso (fiberProdIsLimit f g)

/-- Composing `pullbackIsoFiberProd.hom` with the first fiber-product projection recovers
`pullback.fst`. -/
@[reassoc (attr := simp)]
theorem pullbackIsoFiberProd_hom_fst :
    (pullbackIsoFiberProd f g).hom ≫ ofHom (SymRack.FiberProd.fst f.hom g.hom) =
      pullback.fst f g :=
  (limit.isLimit (cospan f g)).conePointUniqueUpToIso_hom_comp (fiberProdIsLimit f g) .left

/-- Composing `pullbackIsoFiberProd.hom` with the second fiber-product projection recovers
`pullback.snd`. -/
@[reassoc (attr := simp)]
theorem pullbackIsoFiberProd_hom_snd :
    (pullbackIsoFiberProd f g).hom ≫ ofHom (SymRack.FiberProd.snd f.hom g.hom) =
      pullback.snd f g :=
  (limit.isLimit (cospan f g)).conePointUniqueUpToIso_hom_comp (fiberProdIsLimit f g) .right

/-- Composing `pullbackIsoFiberProd.inv` with `pullback.fst` recovers the first fiber-product
projection. -/
@[reassoc (attr := simp)]
theorem pullbackIsoFiberProd_inv_fst :
    (pullbackIsoFiberProd f g).inv ≫ pullback.fst f g =
      ofHom (SymRack.FiberProd.fst f.hom g.hom) :=
  (limit.isLimit (cospan f g)).conePointUniqueUpToIso_inv_comp (fiberProdIsLimit f g) .left

/-- Composing `pullbackIsoFiberProd.inv` with `pullback.snd` recovers the second fiber-product
projection. -/
@[reassoc (attr := simp)]
theorem pullbackIsoFiberProd_inv_snd :
    (pullbackIsoFiberProd f g).inv ≫ pullback.snd f g =
      ofHom (SymRack.FiberProd.snd f.hom g.hom) :=
  (limit.isLimit (cospan f g)).conePointUniqueUpToIso_inv_comp (fiberProdIsLimit f g) .right

/-- Pointwise evaluation of `(pullbackIsoFiberProd f g).hom` on underlying pairs. -/
@[simp]
theorem pullbackIsoFiberProd_hom_apply_val (x : ↑(pullback f g)) :
    ((pullbackIsoFiberProd f g).hom x).val = (pullback.fst f g x, pullback.snd f g x) :=
  Prod.ext (ConcreteCategory.congr_hom (pullbackIsoFiberProd_hom_fst f g) x)
    (ConcreteCategory.congr_hom (pullbackIsoFiberProd_hom_snd f g) x)

end Pullbacks

/-- Universal pullback lifts correspond to algebraic fiber-product lifts under
`pullbackIsoFiberProd`. -/
@[simp]
theorem lift_comp_pullbackIsoFiberProd_hom {T A B X : SymRackCat.{v}}
    {f : A ⟶ X} {g : B ⟶ X} (h : T ⟶ A) (k : T ⟶ B) (w : h ≫ f = k ≫ g) :
    pullback.lift h k w ≫ (pullbackIsoFiberProd f g).hom =
      ofHom (SymRack.FiberProd.lift h.hom k.hom (congrArg Hom.hom w)) := by
  apply hom_ext
  apply SymRack.FiberProd.hom_ext
  · rw [← hom_ofHom (SymRack.FiberProd.fst f.hom g.hom), ← hom_comp, Category.assoc,
      pullbackIsoFiberProd_hom_fst, pullback.lift_fst]
    exact (SymRack.FiberProd.lift_fst h.hom k.hom (congrArg Hom.hom w)).symm
  · rw [← hom_ofHom (SymRack.FiberProd.snd f.hom g.hom), ← hom_comp, Category.assoc,
      pullbackIsoFiberProd_hom_snd, pullback.lift_snd]
    exact (SymRack.FiberProd.lift_snd h.hom k.hom (congrArg Hom.hom w)).symm

/-- Scoped Cartesian monoidal structure on `Over X` for `X : SymRackCat`, via pullbacks. -/
@[instance_reducible]
noncomputable scoped instance instOverCartesianMonoidalCategory (X : SymRackCat.{v}) :
    CartesianMonoidalCategory (Over X) := Over.cartesianMonoidalCategory X

/-- Scoped braided monoidal structure on `Over X` for `X : SymRackCat`. -/
@[instance_reducible]
noncomputable scoped instance instOverBraidedCategory (X : SymRackCat.{v}) :
    BraidedCategory (Over X) := Over.braidedCategory X

section OverTensor

open MonoidalCategory

variable {A B X : Type v} [SymmetricRack A] [SymmetricRack B] [SymmetricRack X]
  (f : SymRackHom A X) (g : SymRackHom B X)

/-- Canonical isomorphism in `Over (SymRackCat.of X)` between
`Over.mk (ofHom f) ⊗ Over.mk (ofHom g)` and `Over.mk (ofHom (SymRack.FiberProd.hom f g))`. -/
@[expose]
noncomputable def overTensorIsoFiberProd :
    Over.mk (ofHom f) ⊗ Over.mk (ofHom g) ≅ Over.mk (ofHom (SymRack.FiberProd.hom f g)) :=
  Over.isoMk (pullbackIsoFiberProd (ofHom f) (ofHom g))
    (by
      change (pullbackIsoFiberProd (ofHom f) (ofHom g)).hom ≫
        ofHom (SymRack.FiberProd.hom f g) = pullback.fst (ofHom f) (ofHom g) ≫ ofHom f
      rw [SymRack.FiberProd.hom_def, ofHom_comp, pullbackIsoFiberProd_hom_fst_assoc])

/-- Underlying forward morphism of `overTensorIsoFiberProd f g`. -/
theorem overTensorIsoFiberProd_hom_left :
    (overTensorIsoFiberProd f g).hom.left = (pullbackIsoFiberProd (ofHom f) (ofHom g)).hom := rfl

/-- Underlying inverse morphism of `overTensorIsoFiberProd f g`. -/
theorem overTensorIsoFiberProd_inv_left :
    (overTensorIsoFiberProd f g).inv.left = (pullbackIsoFiberProd (ofHom f) (ofHom g)).inv := rfl

/-- Compatibility of `(overTensorIsoFiberProd f g).hom.left` with the first projection. -/
@[reassoc (attr := simp)]
theorem overTensorIsoFiberProd_hom_left_fst :
    (overTensorIsoFiberProd f g).hom.left ≫ ofHom (SymRack.FiberProd.fst f g) =
      pullback.fst (ofHom f) (ofHom g) := pullbackIsoFiberProd_hom_fst (ofHom f) (ofHom g)

/-- Compatibility of `(overTensorIsoFiberProd f g).hom.left` with the second projection. -/
@[reassoc (attr := simp)]
theorem overTensorIsoFiberProd_hom_left_snd :
    (overTensorIsoFiberProd f g).hom.left ≫ ofHom (SymRack.FiberProd.snd f g) =
      pullback.snd (ofHom f) (ofHom g) := pullbackIsoFiberProd_hom_snd (ofHom f) (ofHom g)

/-- Compatibility of `(overTensorIsoFiberProd f g).inv.left` with the first projection. -/
@[reassoc (attr := simp)]
theorem overTensorIsoFiberProd_inv_left_fst :
    (overTensorIsoFiberProd f g).inv.left ≫ pullback.fst (ofHom f) (ofHom g) =
      ofHom (SymRack.FiberProd.fst f g) := pullbackIsoFiberProd_inv_fst (ofHom f) (ofHom g)

/-- Compatibility of `(overTensorIsoFiberProd f g).inv.left` with the second projection. -/
@[reassoc (attr := simp)]
theorem overTensorIsoFiberProd_inv_left_snd :
    (overTensorIsoFiberProd f g).inv.left ≫ pullback.snd (ofHom f) (ofHom g) =
      ofHom (SymRack.FiberProd.snd f g) := pullbackIsoFiberProd_inv_snd (ofHom f) (ofHom g)

end OverTensor

/-- Trivial commutative group object in `Over (SymRackCat.of X)`. -/
@[expose]
noncomputable def commGrpOverTrivial (X : Type v) [SymmetricRack X] : CommGrp (Over (of X)) :=
  CommGrp.trivial (Over (of X))

end SymRackCat

namespace SymQuandleCat

section Pullbacks

variable {A B X : SymQuandleCat.{v}} (f : A ⟶ X) (g : B ⟶ X)

/-- Explicit pullback cone on `of (SymRack.FiberProd f.hom g.hom)` in `Quandle.SymQuandleCat`. -/
@[expose]
def fiberProdPullbackCone : PullbackCone f g :=
  PullbackCone.mk (W := of (SymRack.FiberProd f.hom g.hom))
    (ofHom (SymRack.FiberProd.fst f.hom g.hom)) (ofHom (SymRack.FiberProd.snd f.hom g.hom))
    (hom_ext (SymRack.FiberProd.condition f.hom g.hom))

/-- The cone point of `fiberProdPullbackCone f g` is `of (SymRack.FiberProd f.hom g.hom)`. -/
@[simp]
theorem fiberProdPullbackCone_pt :
    (fiberProdPullbackCone f g).pt = of (SymRack.FiberProd f.hom g.hom) := rfl

/-- The first projection leg of `fiberProdPullbackCone f g`. -/
@[simp]
theorem fiberProdPullbackCone_fst :
    (fiberProdPullbackCone f g).fst = ofHom (SymRack.FiberProd.fst f.hom g.hom) := rfl

/-- The second projection leg of `fiberProdPullbackCone f g`. -/
@[simp]
theorem fiberProdPullbackCone_snd :
    (fiberProdPullbackCone f g).snd = ofHom (SymRack.FiberProd.snd f.hom g.hom) := rfl

/-- `fiberProdPullbackCone f g` is a limit pullback cone in `Quandle.SymQuandleCat`. -/
@[expose]
def fiberProdIsLimit : IsLimit (fiberProdPullbackCone f g) :=
  PullbackCone.IsLimit.mk (hom_ext (SymRack.FiberProd.condition f.hom g.hom))
    (fun s ↦ ofHom (SymRack.FiberProd.lift s.fst.hom s.snd.hom (congrArg Hom.hom s.condition)))
    (fun s ↦ hom_ext (SymRack.FiberProd.lift_fst s.fst.hom s.snd.hom
      (congrArg Hom.hom s.condition)))
    (fun s ↦ hom_ext (SymRack.FiberProd.lift_snd s.fst.hom s.snd.hom
      (congrArg Hom.hom s.condition)))
    (fun s _ hm₁ hm₂ ↦ hom_ext (SymRack.FiberProd.hom_ext
      ((congrArg Hom.hom hm₁).trans
        (SymRack.FiberProd.lift_fst s.fst.hom s.snd.hom (congrArg Hom.hom s.condition)).symm)
      ((congrArg Hom.hom hm₂).trans
        (SymRack.FiberProd.lift_snd s.fst.hom s.snd.hom (congrArg Hom.hom s.condition)).symm)))

/-- Canonical isomorphism `pullback f g ≅ of (SymRack.FiberProd f.hom g.hom)` in
`SymQuandleCat`. -/
@[expose]
noncomputable def pullbackIsoFiberProd :
    pullback f g ≅ of (SymRack.FiberProd f.hom g.hom) :=
  (limit.isLimit (cospan f g)).conePointUniqueUpToIso (fiberProdIsLimit f g)

/-- Composing `pullbackIsoFiberProd.hom` with the first fiber-product projection recovers
`pullback.fst`. -/
@[reassoc (attr := simp)]
theorem pullbackIsoFiberProd_hom_fst :
    (pullbackIsoFiberProd f g).hom ≫ ofHom (SymRack.FiberProd.fst f.hom g.hom) =
      pullback.fst f g :=
  (limit.isLimit (cospan f g)).conePointUniqueUpToIso_hom_comp (fiberProdIsLimit f g) .left

/-- Composing `pullbackIsoFiberProd.hom` with the second fiber-product projection recovers
`pullback.snd`. -/
@[reassoc (attr := simp)]
theorem pullbackIsoFiberProd_hom_snd :
    (pullbackIsoFiberProd f g).hom ≫ ofHom (SymRack.FiberProd.snd f.hom g.hom) =
      pullback.snd f g :=
  (limit.isLimit (cospan f g)).conePointUniqueUpToIso_hom_comp (fiberProdIsLimit f g) .right

/-- Composing `pullbackIsoFiberProd.inv` with `pullback.fst` recovers the first fiber-product
projection. -/
@[reassoc (attr := simp)]
theorem pullbackIsoFiberProd_inv_fst :
    (pullbackIsoFiberProd f g).inv ≫ pullback.fst f g =
      ofHom (SymRack.FiberProd.fst f.hom g.hom) :=
  (limit.isLimit (cospan f g)).conePointUniqueUpToIso_inv_comp (fiberProdIsLimit f g) .left

/-- Composing `pullbackIsoFiberProd.inv` with `pullback.snd` recovers the second fiber-product
projection. -/
@[reassoc (attr := simp)]
theorem pullbackIsoFiberProd_inv_snd :
    (pullbackIsoFiberProd f g).inv ≫ pullback.snd f g =
      ofHom (SymRack.FiberProd.snd f.hom g.hom) :=
  (limit.isLimit (cospan f g)).conePointUniqueUpToIso_inv_comp (fiberProdIsLimit f g) .right

/-- Pointwise evaluation of `(pullbackIsoFiberProd f g).hom` on underlying pairs. -/
@[simp]
theorem pullbackIsoFiberProd_hom_apply_val (x : ↑(pullback f g)) :
    ((pullbackIsoFiberProd f g).hom x).val = (pullback.fst f g x, pullback.snd f g x) :=
  Prod.ext (ConcreteCategory.congr_hom (pullbackIsoFiberProd_hom_fst f g) x)
    (ConcreteCategory.congr_hom (pullbackIsoFiberProd_hom_snd f g) x)

end Pullbacks

/-- Universal pullback lifts correspond to algebraic fiber-product lifts under
`pullbackIsoFiberProd`. -/
@[simp]
theorem lift_comp_pullbackIsoFiberProd_hom {T A B X : SymQuandleCat.{v}}
    {f : A ⟶ X} {g : B ⟶ X} (h : T ⟶ A) (k : T ⟶ B) (w : h ≫ f = k ≫ g) :
    pullback.lift h k w ≫ (pullbackIsoFiberProd f g).hom =
      ofHom (SymRack.FiberProd.lift h.hom k.hom (congrArg Hom.hom w)) := by
  apply hom_ext
  apply SymRack.FiberProd.hom_ext
  · rw [← hom_ofHom (SymRack.FiberProd.fst f.hom g.hom), ← hom_comp, Category.assoc,
      pullbackIsoFiberProd_hom_fst, pullback.lift_fst]
    exact (SymRack.FiberProd.lift_fst h.hom k.hom (congrArg Hom.hom w)).symm
  · rw [← hom_ofHom (SymRack.FiberProd.snd f.hom g.hom), ← hom_comp, Category.assoc,
      pullbackIsoFiberProd_hom_snd, pullback.lift_snd]
    exact (SymRack.FiberProd.lift_snd h.hom k.hom (congrArg Hom.hom w)).symm

/-- Scoped Cartesian monoidal structure on `Over X` for `X : SymQuandleCat`, via pullbacks. -/
@[instance_reducible]
noncomputable scoped instance instOverCartesianMonoidalCategory (X : SymQuandleCat.{v}) :
    CartesianMonoidalCategory (Over X) := Over.cartesianMonoidalCategory X

/-- Scoped braided monoidal structure on `Over X` for `X : SymQuandleCat`. -/
@[instance_reducible]
noncomputable scoped instance instOverBraidedCategory (X : SymQuandleCat.{v}) :
    BraidedCategory (Over X) := Over.braidedCategory X

section OverTensor

open MonoidalCategory

variable {A B X : Type v} [SymmetricQuandle A] [SymmetricQuandle B] [SymmetricQuandle X]
  (f : SymRackHom A X) (g : SymRackHom B X)

/-- Canonical isomorphism in `Over (SymQuandleCat.of X)` between
`Over.mk (ofHom f) ⊗ Over.mk (ofHom g)` and `Over.mk (ofHom (SymRack.FiberProd.hom f g))`. -/
@[expose]
noncomputable def overTensorIsoFiberProd :
    Over.mk (ofHom f) ⊗ Over.mk (ofHom g) ≅ Over.mk (ofHom (SymRack.FiberProd.hom f g)) :=
  Over.isoMk (pullbackIsoFiberProd (ofHom f) (ofHom g))
    (by
      change (pullbackIsoFiberProd (ofHom f) (ofHom g)).hom ≫
        ofHom (SymRack.FiberProd.hom f g) = pullback.fst (ofHom f) (ofHom g) ≫ ofHom f
      rw [SymRack.FiberProd.hom_def, ofHom_comp, pullbackIsoFiberProd_hom_fst_assoc])

/-- Underlying forward morphism of `overTensorIsoFiberProd f g`. -/
theorem overTensorIsoFiberProd_hom_left :
    (overTensorIsoFiberProd f g).hom.left = (pullbackIsoFiberProd (ofHom f) (ofHom g)).hom := rfl

/-- Underlying inverse morphism of `overTensorIsoFiberProd f g`. -/
theorem overTensorIsoFiberProd_inv_left :
    (overTensorIsoFiberProd f g).inv.left = (pullbackIsoFiberProd (ofHom f) (ofHom g)).inv := rfl

/-- Compatibility of `(overTensorIsoFiberProd f g).hom.left` with the first projection. -/
@[reassoc (attr := simp)]
theorem overTensorIsoFiberProd_hom_left_fst :
    (overTensorIsoFiberProd f g).hom.left ≫ ofHom (SymRack.FiberProd.fst f g) =
      pullback.fst (ofHom f) (ofHom g) := pullbackIsoFiberProd_hom_fst (ofHom f) (ofHom g)

/-- Compatibility of `(overTensorIsoFiberProd f g).hom.left` with the second projection. -/
@[reassoc (attr := simp)]
theorem overTensorIsoFiberProd_hom_left_snd :
    (overTensorIsoFiberProd f g).hom.left ≫ ofHom (SymRack.FiberProd.snd f g) =
      pullback.snd (ofHom f) (ofHom g) := pullbackIsoFiberProd_hom_snd (ofHom f) (ofHom g)

/-- Compatibility of `(overTensorIsoFiberProd f g).inv.left` with the first projection. -/
@[reassoc (attr := simp)]
theorem overTensorIsoFiberProd_inv_left_fst :
    (overTensorIsoFiberProd f g).inv.left ≫ pullback.fst (ofHom f) (ofHom g) =
      ofHom (SymRack.FiberProd.fst f g) := pullbackIsoFiberProd_inv_fst (ofHom f) (ofHom g)

/-- Compatibility of `(overTensorIsoFiberProd f g).inv.left` with the second projection. -/
@[reassoc (attr := simp)]
theorem overTensorIsoFiberProd_inv_left_snd :
    (overTensorIsoFiberProd f g).inv.left ≫ pullback.snd (ofHom f) (ofHom g) =
      ofHom (SymRack.FiberProd.snd f g) := pullbackIsoFiberProd_inv_snd (ofHom f) (ofHom g)

end OverTensor

/-- Trivial commutative group object in `Over (SymQuandleCat.of X)`. -/
@[expose]
noncomputable def commGrpOverTrivial (X : Type v) [SymmetricQuandle X] : CommGrp (Over (of X)) :=
  CommGrp.trivial (Over (of X))

end SymQuandleCat

/-! ### Nontriviality Examples -/

namespace SymRack

/-- The fiber product of `Quandle.SymQuandle.TrivialSwapBool` and
`Quandle.Conj (Equiv.Perm (Fin 3))` over `PUnit` is a nontrivial, non-involutory
symmetric quandle whose good involution is fixed-point-free. -/
theorem exists_nontrivial_fiberProd_punit_nonInvolutory :
    ∃ (Q₁ Q₂ Q₃ : Type) (_ : SymmetricQuandle Q₁) (_ : SymmetricQuandle Q₂)
        (_ : SymmetricQuandle Q₃) (f : SymRackHom Q₁ Q₃) (g : SymRackHom Q₂ Q₃),
      Nontrivial (FiberProd f g) ∧ ¬ Rack.IsInvolutory (FiberProd f g) ∧
        ∀ x : FiberProd f g, SymmetricRack.symm x ≠ x := by
  let f : SymRackHom SymQuandle.TrivialSwapBool PUnit :=
    { toFun _ := PUnit.unit, map_act' := rfl, map_symm' _ := rfl }
  let g : SymRackHom (Conj (Equiv.Perm (Fin 3))) PUnit :=
    { toFun _ := PUnit.unit, map_act' := rfl, map_symm' _ := rfl }
  refine ⟨SymQuandle.TrivialSwapBool, Conj (Equiv.Perm (Fin 3)), PUnit,
    inferInstance, inferInstance, inferInstance, f, g, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨(.ofVal false, (1 : Equiv.Perm (Fin 3))), rfl⟩,
      ⟨(.ofVal true, (1 : Equiv.Perm (Fin 3))), rfl⟩, fun h ↦ ?_⟩⟩
    exact Bool.noConfusion (congrArg (fun p : FiberProd f g ↦ p.val.1.val) h)
  · intro hinv
    apply not_isInvolutory_conj_perm_fin3
    rw [Rack.isInvolutory_iff]
    intro x y
    have h := congrArg (fun p : FiberProd f g ↦ p.val.2)
      ((Rack.isInvolutory_iff.mp hinv) ⟨(.ofVal false, x), rfl⟩ ⟨(.ofVal false, y), rfl⟩)
    simpa only [FiberProd.val_act, Shelf.snd_act] using h
  · intro x hx
    have hv := congrArg (fun p : FiberProd f g ↦ p.val.1) hx
    simp only [FiberProd.val_symm, SymmetricRack.fst_symm] at hv
    exact SymQuandle.trivialSwapBool_symm_ne x.val.1 hv

/-- The fiber product of two copies of `Quandle.Conj (Equiv.Perm (Fin 3))` over `Quandle.Conj ℤˣ`
via `Equiv.Perm.sign` is a nontrivial, non-involutory symmetric quandle strictly smaller than the
full product. -/
theorem exists_nontrivial_fiberProd_proper :
    ∃ (Q₁ Q₂ Q₃ : Type) (_ : SymmetricQuandle Q₁) (_ : SymmetricQuandle Q₂)
        (_ : SymmetricQuandle Q₃) (f : SymRackHom Q₁ Q₃) (g : SymRackHom Q₂ Q₃),
      Nontrivial (FiberProd f g) ∧ ¬ Rack.IsInvolutory (FiberProd f g) ∧
        (∃ p : Q₁ × Q₂, f p.1 ≠ g p.2) := by
  let signHom : SymRackHom (Conj (Equiv.Perm (Fin 3))) (Conj ℤˣ) :=
    { toFun σ := (Equiv.Perm.sign (σ : Equiv.Perm (Fin 3)) : Conj ℤˣ)
      map_act' := by
        intro x y
        change ((Equiv.Perm.sign ((x : Equiv.Perm (Fin 3)) * (y : Equiv.Perm (Fin 3)) *
          (x : Equiv.Perm (Fin 3))⁻¹) : ℤˣ) : Conj ℤˣ) = _
        rw [conj_act_eq_conj, map_mul, map_mul, map_inv]
      map_symm' σ := by
        change ((Equiv.Perm.sign (σ : Equiv.Perm (Fin 3))⁻¹ : ℤˣ) : Conj ℤˣ) = _
        rw [map_inv, conj_symm_eq] }
  refine ⟨Conj (Equiv.Perm (Fin 3)), Conj (Equiv.Perm (Fin 3)),
    Conj ℤˣ, inferInstance, inferInstance, inferInstance, signHom, signHom, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3))), rfl⟩,
      ⟨(Equiv.swap (0 : Fin 3) 1, Equiv.swap (0 : Fin 3) 1), rfl⟩, fun h ↦ ?_⟩⟩
    have hv := congrArg (fun p : FiberProd signHom signHom ↦ (p.val.1 : Equiv.Perm (Fin 3))) h
    exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hv) (by decide)
  · intro hinv
    let c : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2
    let x : FiberProd signHom signHom := ⟨((c : Conj _), (c : Conj _)), rfl⟩
    let y : FiberProd signHom signHom :=
      ⟨((Equiv.swap (0 : Fin 3) 1 : Conj _), (Equiv.swap (0 : Fin 3) 1 : Conj _)), rfl⟩
    have h := congrArg (fun p : FiberProd signHom signHom ↦
      ((p.val.1 : Equiv.Perm (Fin 3)) (0 : Fin 3))) ((Rack.isInvolutory_iff.mp hinv) x y)
    simp only [FiberProd.val_act, Shelf.fst_act, x, y, c, conj_act_eq_conj] at h
    exact absurd h (by decide)
  · refine ⟨((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 3) 1), ?_⟩
    change ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) : ℤˣ) : Conj ℤˣ) ≠
      ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤˣ) : Conj ℤˣ)
    rw [map_one, Equiv.Perm.sign_swap (by decide)]
    exact fun h ↦ absurd (h : (1 : ℤˣ) = -1) (by decide)

/-- Equalizing the identity and conjugation by `(0 1)` on `Quandle.Conj (Equiv.Perm (Fin 3))`
yields a nontrivial proper subquandle. -/
theorem exists_nontrivial_equalizer_proper :
    ∃ (Q₁ Q₂ : Type) (_ : SymmetricQuandle Q₁) (_ : SymmetricQuandle Q₂)
        (f g : SymRackHom Q₁ Q₂),
      Nontrivial (Equalizer f g) ∧ ∃ x : Q₁, f x ≠ g x := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  let conjBySwap : SymRackHom (Conj (Equiv.Perm (Fin 3))) (Conj (Equiv.Perm (Fin 3))) :=
    { toFun x := ((s * (x : Equiv.Perm (Fin 3)) * s⁻¹ : Equiv.Perm (Fin 3)) : Conj _)
      map_act' := by
        intro x y
        let x' : Equiv.Perm (Fin 3) := x
        let y' : Equiv.Perm (Fin 3) := y
        change (s * (x' * y' * x'⁻¹) * s⁻¹ : Equiv.Perm (Fin 3)) =
          (s * x' * s⁻¹) * (s * y' * s⁻¹) * (s * x' * s⁻¹)⁻¹
        simp [mul_assoc]
      map_symm' x := by
        let x' : Equiv.Perm (Fin 3) := x
        change (s * x'⁻¹ * s⁻¹ : Equiv.Perm (Fin 3)) = (s * x' * s⁻¹)⁻¹
        simp [mul_assoc] }
  refine ⟨Conj (Equiv.Perm (Fin 3)), Conj (Equiv.Perm (Fin 3)),
    inferInstance, inferInstance, SymRackHom.id _, conjBySwap, ?_, ?_⟩
  · have hs : SymRackHom.id (Conj (Equiv.Perm (Fin 3))) (s : Conj _) =
        conjBySwap (s : Conj _) := by
      change (s : Equiv.Perm (Fin 3)) = s * s * s⁻¹
      simp [mul_assoc]
    refine ⟨⟨⟨(1 : Equiv.Perm (Fin 3)), by
      change (1 : Equiv.Perm (Fin 3)) = s * 1 * s⁻¹
      simp⟩, ⟨s, hs⟩, fun h ↦ ?_⟩⟩
    have hv : (1 : Equiv.Perm (Fin 3)) 0 = Equiv.swap (0 : Fin 3) 1 0 :=
      congrArg (fun e : Equalizer (SymRackHom.id _) conjBySwap ↦
        ((e.val : Equiv.Perm (Fin 3)) 0)) h
    exact absurd hv (by decide)
  · exact ⟨(Equiv.swap (1 : Fin 3) 2 : Conj _), fun h ↦
      absurd (congrArg (fun x : Conj (Equiv.Perm (Fin 3)) ↦
        ((x : Equiv.Perm (Fin 3)) 0)) h) (by decide)⟩

end SymRack

namespace SymQuandleCat

section Examples

open scoped Quandle.SymQuandleCat
open MonoidalCategory

private lemma bool_involutive_id : Function.Involutive (_root_.id : Bool → Bool) := fun _ ↦ rfl

private abbrev BoolId : Type := SymQuandle.TrivialWith _root_.id bool_involutive_id

private abbrev trivialBoolObj (Q : Type) [SymmetricQuandle Q] : Over (of Q) :=
  Over.mk (ofHom (SymRackHom.fst Q BoolId))

private noncomputable def trivialBoolSection (Q : Type) [SymmetricQuandle Q] (b : Bool) :
    𝟙_ (Over (of Q)) ⟶ trivialBoolObj Q :=
  Over.homMk (ofHom (SymRackHom.prod (SymRackHom.id Q)
      { toFun _ := SymQuandle.TrivialWith.ofVal b, map_act' := rfl, map_symm' _ := rfl }))
    (hom_ext (SymRackHom.ext fun _ ↦ rfl))

private lemma trivialBoolSection_left_apply (Q : Type) [SymmetricQuandle Q] (b : Bool) (q : Q) :
    (trivialBoolSection Q b).left q = (q, SymQuandle.TrivialWith.ofVal b) := rfl

private def trivialBoolMulMap (Q : Type) [SymmetricQuandle Q] :
    SymRackHom (SymRack.FiberProd (SymRackHom.fst Q BoolId) (SymRackHom.fst Q BoolId))
      (Q × BoolId) :=
  { toFun p := (p.val.1.1, .ofVal (xor p.val.1.2.val p.val.2.2.val))
    map_act' := rfl, map_symm' _ := rfl }

private noncomputable def trivialBoolMul (Q : Type) [SymmetricQuandle Q] :
    trivialBoolObj Q ⊗ trivialBoolObj Q ⟶ trivialBoolObj Q :=
  (overTensorIsoFiberProd (SymRackHom.fst Q BoolId) (SymRackHom.fst Q BoolId)).hom ≫
    Over.homMk (ofHom (trivialBoolMulMap Q)) (hom_ext (SymRackHom.ext fun _ ↦ rfl))

private lemma trivialBoolMul_left_comp {Q : Type} [SymmetricQuandle Q] {T : SymQuandleCat.{0}}
    (h : T ⟶ (trivialBoolObj Q ⊗ trivialBoolObj Q).left) (x : T) :
    (h ≫ (trivialBoolMul Q).left) x =
      (((h ≫ pullback.fst (trivialBoolObj Q).hom (trivialBoolObj Q).hom) x).1,
        .ofVal (xor ((h ≫ pullback.fst (trivialBoolObj Q).hom (trivialBoolObj Q).hom) x).2.val
          ((h ≫ pullback.snd (trivialBoolObj Q).hom (trivialBoolObj Q).hom) x).2.val)) := by
  have hp := pullbackIsoFiberProd_hom_apply_val
    (trivialBoolObj Q).hom (trivialBoolObj Q).hom (h x)
  change (((pullbackIsoFiberProd (trivialBoolObj Q).hom (trivialBoolObj Q).hom).hom
        (h x)).val.1.1,
      SymQuandle.TrivialWith.ofVal
        (xor ((pullbackIsoFiberProd (trivialBoolObj Q).hom (trivialBoolObj Q).hom).hom
            (h x)).val.1.2.val
          ((pullbackIsoFiberProd (trivialBoolObj Q).hom (trivialBoolObj Q).hom).hom
            (h x)).val.2.2.val)) = _
  rw [hp]
  rfl

private lemma trivialBool_diag_inv (Q : Type) [SymmetricQuandle Q] :
    CartesianMonoidalCategory.lift (𝟙 (trivialBoolObj Q)) (𝟙 (trivialBoolObj Q)) ≫
      trivialBoolMul Q =
    CartesianMonoidalCategory.toUnit (trivialBoolObj Q) ≫ trivialBoolSection Q false := by
  ext x
  change (Over.Hom.left (CartesianMonoidalCategory.lift
        (𝟙 (trivialBoolObj Q)) (𝟙 (trivialBoolObj Q))) ≫
      (trivialBoolMul Q).left) x =
    (trivialBoolSection Q false).left ((trivialBoolObj Q).hom x)
  rw [trivialBoolMul_left_comp]
  simp only [Over.lift_left, pullback.lift_fst, pullback.lift_snd, Over.id_left,
    trivialBoolSection_left_apply]
  exact Prod.ext rfl (SymQuandle.TrivialWith.ext (by simp))

private noncomputable abbrev trivialBoolCommGrp (Q : Type) [SymmetricQuandle Q] :
    CommGrp (Over (of Q)) :=
  let hm : MonObj (trivialBoolObj Q) :=
    { one := trivialBoolSection Q false, mul := trivialBoolMul Q
      one_mul := by
        ext x
        have hw : pullback.fst (𝟙 (of Q)) (trivialBoolObj Q).hom x =
            (pullback.snd (𝟙 (of Q)) (trivialBoolObj Q).hom x).1 :=
          ConcreteCategory.congr_hom
            (pullback.condition (f := 𝟙 (of Q)) (g := (trivialBoolObj Q).hom)) x
        change ((trivialBoolSection Q false ▷ trivialBoolObj Q).left ≫
          (trivialBoolMul Q).left) x = _
        rw [trivialBoolMul_left_comp]
        simp only [Over.whiskerRight_left_fst, Over.whiskerRight_left_snd,
          Over.leftUnitor_hom_left, ConcreteCategory.comp_apply, trivialBoolSection_left_apply]
        exact Prod.ext hw (SymQuandle.TrivialWith.ext (by simp))
      mul_one := by
        ext x
        change ((trivialBoolObj Q ◁ trivialBoolSection Q false).left ≫
          (trivialBoolMul Q).left) x = _
        rw [trivialBoolMul_left_comp]
        simp only [Over.whiskerLeft_left_fst, Over.whiskerLeft_left_snd,
          Over.rightUnitor_hom_left, ConcreteCategory.comp_apply, trivialBoolSection_left_apply]
        exact Prod.ext rfl (SymQuandle.TrivialWith.ext (by simp))
      mul_assoc := by
        ext x
        change ((trivialBoolMul Q ▷ trivialBoolObj Q).left ≫ (trivialBoolMul Q).left) x =
          ((Over.Hom.left (α_ (trivialBoolObj Q) (trivialBoolObj Q) (trivialBoolObj Q)).hom ≫
            (trivialBoolObj Q ◁ trivialBoolMul Q).left) ≫ (trivialBoolMul Q).left) x
        rw [trivialBoolMul_left_comp, trivialBoolMul_left_comp]
        have hR1 :
            (Over.Hom.left (α_ (trivialBoolObj Q) (trivialBoolObj Q) (trivialBoolObj Q)).hom ≫
              (trivialBoolObj Q ◁ trivialBoolMul Q).left) ≫
              pullback.fst (trivialBoolObj Q).hom (trivialBoolObj Q).hom =
            pullback.fst _ _ ≫ pullback.fst _ _ := by
          rw [Category.assoc, Over.whiskerLeft_left_fst]
          exact Over.associator_hom_left_fst _ _ _
        have hR2 :
            (Over.Hom.left (α_ (trivialBoolObj Q) (trivialBoolObj Q) (trivialBoolObj Q)).hom ≫
              (trivialBoolObj Q ◁ trivialBoolMul Q).left) ≫
              pullback.snd (trivialBoolObj Q).hom (trivialBoolObj Q).hom =
            (Over.Hom.left (α_ (trivialBoolObj Q) (trivialBoolObj Q) (trivialBoolObj Q)).hom ≫
              pullback.snd _ _) ≫ (trivialBoolMul Q).left := by
          rw [Category.assoc, Over.whiskerLeft_left_snd, ← Category.assoc]
        rw [Over.whiskerRight_left_fst, Over.whiskerRight_left_snd, hR1, hR2,
          trivialBoolMul_left_comp, trivialBoolMul_left_comp]
        simp only [Category.assoc, Over.tensorObj_hom, Over.associator_hom_left_snd_fst,
          Over.associator_hom_left_snd_snd, ConcreteCategory.comp_apply]
        exact Prod.ext rfl (SymQuandle.TrivialWith.ext (by simp)) }
  let hc : @IsCommMonObj (Over (of Q)) _ _ _ (trivialBoolObj Q) hm :=
    { mul_comm := by
        ext x
        have hw : (pullback.fst (trivialBoolObj Q).hom (trivialBoolObj Q).hom x).1 =
            (pullback.snd (trivialBoolObj Q).hom (trivialBoolObj Q).hom x).1 :=
          ConcreteCategory.congr_hom (pullback.condition
            (f := (trivialBoolObj Q).hom) (g := (trivialBoolObj Q).hom)) x
        change (Over.Hom.left (β_ (trivialBoolObj Q) (trivialBoolObj Q)).hom ≫
            (trivialBoolMul Q).left) x =
          (𝟙 (trivialBoolObj Q ⊗ trivialBoolObj Q).left ≫ (trivialBoolMul Q).left) x
        rw [trivialBoolMul_left_comp, trivialBoolMul_left_comp]
        exact Prod.ext (by simpa using hw.symm)
          (SymQuandle.TrivialWith.ext (by simp [Bool.xor_comm])) }
  let hg : @GrpObj (Over (of Q)) _ _ (trivialBoolObj Q) :=
    { toMonObj := hm, inv := 𝟙 (trivialBoolObj Q),
      left_inv := trivialBool_diag_inv Q, right_inv := trivialBool_diag_inv Q }
  { X := trivialBoolObj Q, grp := hg, comm := hc }

/-- For `Q = Conj (Perm (Fin 3))`, there exists a nontrivial commutative group object
`G : CommGrp (Over (of Q))` admitting two distinct global sections `𝟙_ (Over (of Q)) ⟶ G.X`. -/
theorem exists_nontrivial_commGrpOver :
    ∃ (Q : Type) (_ : SymmetricQuandle Q) (G : CommGrp (Over (of Q))),
      ∃ s₁ s₂ : 𝟙_ (Over (of Q)) ⟶ G.X, s₁ ≠ s₂ := by
  let Q := Conj (Equiv.Perm (Fin 3))
  refine ⟨Q, inferInstance, trivialBoolCommGrp Q,
    trivialBoolSection Q false, trivialBoolSection Q true, fun h ↦ ?_⟩
  have hv := congrArg (fun (φ : 𝟙_ (Over (of Q)) ⟶ (trivialBoolCommGrp Q).X) ↦
    (φ.left (1 : Equiv.Perm (Fin 3))).2.val) h
  exact absurd hv (by decide)

end Examples

end SymQuandleCat

end Quandle

end
