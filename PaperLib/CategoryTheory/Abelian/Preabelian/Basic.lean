module

public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Opposite

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

/-!
# Preabelian, Semi-Abelian, Integral, and Quasi-Abelian Categories

This module introduces preabelian categories (`PaperLib.CategoryTheory.Preabelian.IsPreabelian`)
on top of Mathlib's `Preadditive` categories, establishes biproduct kernel–cokernel
characterizations of pullback and pushout squares, defines Rump's nine structural classes
(`IsLeftSemiAbelian`, `IsRightSemiAbelian`, `IsSemiAbelian`, `IsLeftIntegral`,
`IsRightIntegral`, `IsIntegral`, `IsLeftQuasiAbelian`, `IsRightQuasiAbelian`, `IsQuasiAbelian`),
and proves opposite-category duality and equivalence invariance under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Note: `PaperLib.CategoryTheory.Preabelian.IsSemiAbelian` is Rump's preabelian semi-abelian notion
(pullbacks of cokernels are epimorphisms and pushouts of kernels are monomorphisms), distinct from
the Barr-exact pointed-protomodular `CategoryTheory.IsSemiAbelian` in
`PaperLib.CategoryTheory.RegularCategory.SemiAbelian`.

## Main definitions

- `PaperLib.CategoryTheory.Preabelian.IsPreabelian`: preadditive category with finite products,
  all kernels, and all cokernels.
- `PaperLib.CategoryTheory.Preabelian.IsPullback.isLimitKernelFork`,
  `PaperLib.CategoryTheory.Preabelian.IsPushout.isColimitCokernelCofork`: limit kernel fork and
  colimit cokernel cofork induced by a pullback or pushout square via binary biproducts.
- `PaperLib.CategoryTheory.Preabelian.IsLeftSemiAbelian`,
  `PaperLib.CategoryTheory.Preabelian.IsRightSemiAbelian`,
  `PaperLib.CategoryTheory.Preabelian.IsSemiAbelian`,
  `PaperLib.CategoryTheory.Preabelian.IsLeftIntegral`,
  `PaperLib.CategoryTheory.Preabelian.IsRightIntegral`,
  `PaperLib.CategoryTheory.Preabelian.IsIntegral`,
  `PaperLib.CategoryTheory.Preabelian.IsLeftQuasiAbelian`,
  `PaperLib.CategoryTheory.Preabelian.IsRightQuasiAbelian`,
  `PaperLib.CategoryTheory.Preabelian.IsQuasiAbelian`: Rump's nine stability classes.

## Main results

- `PaperLib.CategoryTheory.Preabelian.isPreabelian_iff`,
  `PaperLib.CategoryTheory.Preabelian.IsPreabelian.of_hasBinaryBiproducts`,
  `PaperLib.CategoryTheory.Preabelian.instIsPreabelianOfAbelian`,
  `PaperLib.CategoryTheory.Preabelian.hasFiniteBiproducts`,
  `PaperLib.CategoryTheory.Preabelian.instIsPreabelianOpposite`,
  `PaperLib.CategoryTheory.Preabelian.isPreabelian_opposite_iff`: finite (co)limit inheritance and
  opposite duality for preabelian categories.
- `PaperLib.CategoryTheory.Preabelian.biprod_lift_desc_neg_eq_zero_iff`,
  `PaperLib.CategoryTheory.Preabelian.isPullback_iff_isLimit_kernelFork`,
  `PaperLib.CategoryTheory.Preabelian.isPushout_iff_isColimit_cokernelCofork`: biproduct kernel
  and cokernel characterizations of pullback and pushout squares.
- `PaperLib.CategoryTheory.Preabelian.isLeftSemiAbelian_opposite_iff` through
  `PaperLib.CategoryTheory.Preabelian.isQuasiAbelian_opposite_iff`, and
  `PaperLib.CategoryTheory.Equivalence.isPreabelian` through
  `PaperLib.CategoryTheory.Equivalence.isQuasiAbelian_iff`: opposite duality and equivalence
  invariance for preabelian categories and Rump's nine classes.

## Implementation notes

Derived limit and colimit instances on `IsPreabelian C` are scoped to
`PaperLib.CategoryTheory.Preabelian` (`open scoped PaperLib.CategoryTheory.Preabelian`) to avoid
polluting global typeclass search on upstream `Preadditive` categories.

## References

* W. Rump, *Almost abelian categories*, Cahiers de Topologie et Géométrie Différentielle
  Catégoriques **42** (2001), 163–225.
* J.-P. Schneiders, *Quasi-abelian categories and sheaves*, Mémoires de la Société Mathématique de
  France **76** (1999), doi:10.24033/msmf.389.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer,
  doi:10.1007/3-540-27950-4.
* Yu Liu, Panyue Zhou, *Hearts of twin cotorsion pairs revisited: integral and abelian hearts*,
  arXiv:2306.16603 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib

namespace CategoryTheory.Preabelian

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive Opposite

universe v v₁ v₂ u u₁ u₂

section Preabelian

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- A preadditive category `C` is preabelian if it has all finite products, all kernels, and all
cokernels. -/
class IsPreabelian : Prop where
  [hasFiniteProducts : HasFiniteProducts C]
  [hasKernels : HasKernels C]
  [hasCokernels : HasCokernels C]

scoped[PaperLib.CategoryTheory.Preabelian] attribute [instance 100]
  IsPreabelian.hasFiniteProducts
scoped[PaperLib.CategoryTheory.Preabelian] attribute [instance 100]
  IsPreabelian.hasKernels IsPreabelian.hasCokernels

variable {C}

/-- Definitional characterization of `IsPreabelian C`. -/
lemma isPreabelian_iff :
    IsPreabelian C ↔ HasFiniteProducts C ∧ HasKernels C ∧ HasCokernels C :=
  ⟨fun h ↦ ⟨h.hasFiniteProducts, h.hasKernels, h.hasCokernels⟩, fun ⟨_, _, _⟩ ↦ ⟨⟩⟩

/-- Construct `IsPreabelian C` from a zero object, binary biproducts, kernels, and cokernels. -/
theorem IsPreabelian.of_hasBinaryBiproducts [HasZeroObject C] [HasBinaryBiproducts C]
    [HasKernels C] [HasCokernels C] : IsPreabelian C :=
  have : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  ⟨⟩

/-- Every abelian category is preabelian. -/
instance (priority := 100) instIsPreabelianOfAbelian {D : Type u} [Category.{v} D] [Abelian D] :
    IsPreabelian D where
  hasFiniteProducts := inferInstance
  hasKernels := inferInstance
  hasCokernels := inferInstance

variable (C) [IsPreabelian C]

/-- A preabelian category has finite biproducts. -/
theorem hasFiniteBiproducts : HasFiniteBiproducts C :=
  HasFiniteBiproducts.of_hasFiniteProducts

section DerivedLimits

attribute [local instance] hasFiniteBiproducts

scoped instance (priority := 50) hasBinaryBiproducts : HasBinaryBiproducts C :=
  Limits.hasBinaryBiproducts_of_finite_biproducts _

scoped instance (priority := 50) hasZeroObject : HasZeroObject C :=
  Limits.hasZeroObject_of_hasFiniteBiproducts _

scoped instance (priority := 50) hasEqualizers : HasEqualizers C :=
  Preadditive.hasEqualizers_of_hasKernels

scoped instance (priority := 50) hasCoequalizers : HasCoequalizers C :=
  Preadditive.hasCoequalizers_of_hasCokernels

scoped instance (priority := 50) hasPullbacks : HasPullbacks C :=
  hasPullbacks_of_hasBinaryProducts_of_hasEqualizers C

scoped instance (priority := 50) hasPushouts : HasPushouts C :=
  hasPushouts_of_hasBinaryCoproducts_of_hasCoequalizers C

scoped instance (priority := 50) hasFiniteLimits : HasFiniteLimits C :=
  Limits.hasFiniteLimits_of_hasEqualizers_and_finite_products

scoped instance (priority := 50) hasFiniteColimits : HasFiniteColimits C :=
  Limits.hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

end DerivedLimits

end Preabelian

section OppositePreabelian

variable {C : Type u} [Category.{v} C] [Preadditive C]

private lemma hasKernels_of_hasCokernels_op [HasCokernels Cᵒᵖ] : HasKernels C where
  has_limit {_ _} f :=
    HasLimit.mk
      { cone := KernelFork.ofι (cokernel.π f.op).unop
          (Quiver.Hom.op_inj (by simp [cokernel.condition]))
        isLimit := CokernelCofork.IsColimit.ofπUnop (cokernel.π f.op) (cokernel.condition f.op)
          (cokernelIsCokernel f.op) }

private lemma hasCokernels_of_hasKernels_op [HasKernels Cᵒᵖ] : HasCokernels C where
  has_colimit {_ _} f :=
    HasColimit.mk
      { cocone := CokernelCofork.ofπ (kernel.ι f.op).unop
          (Quiver.Hom.op_inj (by simp [kernel.condition]))
        isColimit := KernelFork.IsLimit.ofιUnop (kernel.ι f.op) (kernel.condition f.op)
          (kernelIsKernel f.op) }

/-- The opposite of a preabelian category is preabelian. -/
instance (priority := 100) instIsPreabelianOpposite [IsPreabelian C] : IsPreabelian Cᵒᵖ where
  hasFiniteProducts := inferInstance
  hasKernels := inferInstance
  hasCokernels := inferInstance

/-- A preadditive category is preabelian if and only if its opposite category is preabelian. -/
theorem isPreabelian_opposite_iff : IsPreabelian Cᵒᵖ ↔ IsPreabelian C := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have : HasFiniteCoproducts C := hasFiniteCoproducts_of_opposite
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteCoproducts
  have : HasFiniteProducts C := inferInstance
  have : HasKernels C := hasKernels_of_hasCokernels_op
  have : HasCokernels C := hasCokernels_of_hasKernels_op
  exact ⟨⟩

end OppositePreabelian

section PullbackPushoutKernelCokernel

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Equivalence between `biprod.lift a b ≫ biprod.desc c (-d) = 0` and commutativity
`a ≫ c = b ≫ d`. -/
lemma biprod_lift_desc_neg_eq_zero_iff {A B E D : C} [HasBinaryBiproduct B E]
    (a : A ⟶ B) (b : A ⟶ E) (c : B ⟶ D) (d : E ⟶ D) :
    biprod.lift a b ≫ biprod.desc c (-d) = 0 ↔ a ≫ c = b ≫ d := by
  rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero]

/-- A pullback square induces a limit kernel fork for `biprod.desc c (-d)` with inclusion
`biprod.lift a b`. -/
@[expose] def IsPullback.isLimitKernelFork {A B E D : C} {a : A ⟶ B} {b : A ⟶ E} {c : B ⟶ D}
    {d : E ⟶ D} [HasBinaryBiproduct B E] (hp : CategoryTheory.IsPullback a b c d) :
    IsLimit (KernelFork.ofι (biprod.lift a b)
      ((biprod_lift_desc_neg_eq_zero_iff a b c d).mpr hp.w)) :=
  CategoryTheory.IsPullback.isLimitKernelFork hp

@[simp]
lemma isLimitKernelFork_lift {A B E D : C} {a : A ⟶ B} {b : A ⟶ E} {c : B ⟶ D} {d : E ⟶ D}
    [HasBinaryBiproduct B E] (hp : CategoryTheory.IsPullback a b c d)
    (s : KernelFork (biprod.desc c (-d))) :
    (IsPullback.isLimitKernelFork hp).lift s ≫ biprod.lift a b = s.ι :=
  (IsPullback.isLimitKernelFork hp).fac s .zero

/-- If `biprod.lift a b` is a kernel of `biprod.desc c (-d)`, then `(a, b, c, d)` is a pullback
square. -/
lemma isPullback_of_isLimit_kernelFork {A B E D : C} {a : A ⟶ B} {b : A ⟶ E} {c : B ⟶ D}
    {d : E ⟶ D} [HasBinaryBiproduct B E] {w : biprod.lift a b ≫ biprod.desc c (-d) = 0}
    (hk : IsLimit (KernelFork.ofι (biprod.lift a b) w)) :
    CategoryTheory.IsPullback a b c d := by
  have hw : a ≫ c = b ≫ d := (biprod_lift_desc_neg_eq_zero_iff a b c d).mp w
  exact CategoryTheory.IsPullback.of_isLimit' ⟨hw⟩
    ((CommSq.isLimitEquivIsLimitKernelFork ⟨hw⟩).symm hk)

/-- A commutative square `(a, b, c, d)` in a preadditive category with binary biproducts is a
pullback square if and only if `biprod.lift a b` is a kernel of `biprod.desc c (-d)`. -/
theorem isPullback_iff_isLimit_kernelFork {A B E D : C} {a : A ⟶ B} {b : A ⟶ E} {c : B ⟶ D}
    {d : E ⟶ D} [HasBinaryBiproduct B E] (h : a ≫ c = b ≫ d) :
    CategoryTheory.IsPullback a b c d ↔ Nonempty (IsLimit (KernelFork.ofι (biprod.lift a b)
      ((biprod_lift_desc_neg_eq_zero_iff a b c d).mpr h))) :=
  ⟨fun hp ↦ ⟨IsPullback.isLimitKernelFork hp⟩,
    fun ⟨hk⟩ ↦ isPullback_of_isLimit_kernelFork hk⟩

/-- A pushout square induces a colimit cokernel cofork for `biprod.lift a b` with projection
`biprod.desc c (-d)`. -/
@[expose] def IsPushout.isColimitCokernelCofork {A B E D : C} {a : A ⟶ B} {b : A ⟶ E}
    {c : B ⟶ D} {d : E ⟶ D} [HasBinaryBiproduct B E] (hp : CategoryTheory.IsPushout a b c d) :
    IsColimit (CokernelCofork.ofπ (biprod.desc c (-d))
      ((biprod_lift_desc_neg_eq_zero_iff a b c d).mpr hp.w)) :=
  Cofork.IsColimit.mk _
    (fun s ↦ hp.desc (biprod.inl ≫ s.π) (-(biprod.inr ≫ s.π)) (by
      have hsub : biprod.lift a b ≫ 𝟙 (B ⊞ E) ≫ s.π = 0 := by simp
      rw [← biprod.total] at hsub
      simp only [Preadditive.add_comp, Preadditive.comp_add, ← Category.assoc,
        biprod.lift_fst, biprod.lift_snd] at hsub
      simp only [Preadditive.comp_neg]
      exact eq_neg_of_add_eq_zero_left (by simpa [Category.assoc] using hsub)))
    (fun s ↦ by
      ext
      · simp
      · simp)
    (fun s m hm ↦ by
      apply hp.hom_ext
      · simpa using biprod.inl ≫= hm
      · have h := biprod.inr ≫= hm
        simp only [Cofork.π_ofπ, biprod.inr_desc_assoc, Preadditive.neg_comp] at h
        exact neg_inj.mp (by simpa [Preadditive.comp_neg] using h))

@[simp]
lemma isColimitCokernelCofork_desc {A B E D : C} {a : A ⟶ B} {b : A ⟶ E} {c : B ⟶ D}
    {d : E ⟶ D} [HasBinaryBiproduct B E] (hp : CategoryTheory.IsPushout a b c d)
    (s : CokernelCofork (biprod.lift a b)) :
    biprod.desc c (-d) ≫ (IsPushout.isColimitCokernelCofork hp).desc s = s.π :=
  (IsPushout.isColimitCokernelCofork hp).fac s .one

/-- If `biprod.desc c (-d)` is a cokernel of `biprod.lift a b`, then `(a, b, c, d)` is a pushout
square. -/
lemma isPushout_of_isColimit_cokernelCofork {A B E D : C} {a : A ⟶ B} {b : A ⟶ E} {c : B ⟶ D}
    {d : E ⟶ D} [HasBinaryBiproduct B E] {w : biprod.lift a b ≫ biprod.desc c (-d) = 0}
    (hc : IsColimit (CokernelCofork.ofπ (biprod.desc c (-d)) w)) :
    CategoryTheory.IsPushout a b c d := by
  have hw : a ≫ c = b ≫ d := (biprod_lift_desc_neg_eq_zero_iff a b c d).mp w
  refine CategoryTheory.IsPushout.of_isColimit' ⟨hw⟩ (PushoutCocone.IsColimit.mk hw
    (fun s ↦ hc.desc (CokernelCofork.ofπ (biprod.desc s.inl (-s.inr))
      ((biprod_lift_desc_neg_eq_zero_iff a b s.inl s.inr).mpr s.condition)))
    (fun s ↦ by
      simpa using biprod.inl ≫= hc.fac (CokernelCofork.ofπ (biprod.desc s.inl (-s.inr))
        ((biprod_lift_desc_neg_eq_zero_iff a b s.inl s.inr).mpr s.condition)) .one)
    (fun s ↦ by
      have h := biprod.inr ≫= hc.fac (CokernelCofork.ofπ (biprod.desc s.inl (-s.inr))
        ((biprod_lift_desc_neg_eq_zero_iff a b s.inl s.inr).mpr s.condition)) .one
      simp only [Cofork.app_one_eq_π, CokernelCofork.π_ofπ, biprod.inr_desc_assoc,
        Preadditive.neg_comp, biprod.inr_desc] at h
      exact neg_inj.mp h)
    (fun s m hm₁ hm₂ ↦ by
      apply Cofork.IsColimit.hom_ext hc
      have hfac := hc.fac (CokernelCofork.ofπ (biprod.desc s.inl (-s.inr))
        ((biprod_lift_desc_neg_eq_zero_iff a b s.inl s.inr).mpr s.condition)) .one
      simp only [Cofork.app_one_eq_π, CokernelCofork.π_ofπ] at hfac ⊢
      rw [hfac]
      ext <;> simp [hm₁, hm₂]))

/-- A commutative square `(a, b, c, d)` in a preadditive category with binary biproducts is a
pushout square if and only if `biprod.desc c (-d)` is a cokernel of `biprod.lift a b`. -/
theorem isPushout_iff_isColimit_cokernelCofork {A B E D : C} {a : A ⟶ B} {b : A ⟶ E} {c : B ⟶ D}
    {d : E ⟶ D} [HasBinaryBiproduct B E] (h : a ≫ c = b ≫ d) :
    CategoryTheory.IsPushout a b c d ↔ Nonempty (IsColimit (CokernelCofork.ofπ (biprod.desc c (-d))
      ((biprod_lift_desc_neg_eq_zero_iff a b c d).mpr h))) :=
  ⟨fun hp ↦ ⟨IsPushout.isColimitCokernelCofork hp⟩,
    fun ⟨hc⟩ ↦ isPushout_of_isColimit_cokernelCofork hc⟩

end PullbackPushoutKernelCokernel

section RumpClasses

section Classes
variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- A preabelian category is left semi-abelian (Rump) if every pullback of a normal epimorphism
(cokernel) is an epimorphism. -/
class IsLeftSemiAbelian : Prop where
  /-- Every pullback of a normal epimorphism is an epimorphism. -/
  epi_of_isPullback_of_normalEpi :
    ∀ {A B D E : C} {a : A ⟶ B} {b : A ⟶ D} {c : B ⟶ E} {d : D ⟶ E},
      CategoryTheory.IsPullback a b c d → Nonempty (NormalEpi d) → Epi a

/-- A preabelian category is right semi-abelian (Rump) if every pushout of a normal monomorphism
(kernel) is a monomorphism. -/
class IsRightSemiAbelian : Prop where
  /-- Every pushout of a normal monomorphism is a monomorphism. -/
  mono_of_isPushout_of_normalMono :
    ∀ {A B D E : C} {a : A ⟶ B} {b : A ⟶ D} {c : B ⟶ E} {d : D ⟶ E},
      CategoryTheory.IsPushout a b c d → Nonempty (NormalMono a) → Mono d

/-- A preabelian category is semi-abelian (in the sense of Rump) if it is both left and right
semi-abelian. -/
class IsSemiAbelian : Prop extends IsLeftSemiAbelian C, IsRightSemiAbelian C

end Classes

/-- A category is left integral if every pullback of an epimorphism is an epimorphism. -/
class IsLeftIntegral (C : Type u) [Category.{v} C] : Prop where
  /-- Every pullback of an epimorphism is an epimorphism. -/
  epi_of_isPullback_of_epi :
    ∀ {A B D E : C} {a : A ⟶ B} {b : A ⟶ D} {c : B ⟶ E} {d : D ⟶ E},
      CategoryTheory.IsPullback a b c d → Epi d → Epi a

/-- A category is right integral if every pushout of a monomorphism is a monomorphism. -/
class IsRightIntegral (C : Type u) [Category.{v} C] : Prop where
  /-- Every pushout of a monomorphism is a monomorphism. -/
  mono_of_isPushout_of_mono :
    ∀ {A B D E : C} {a : A ⟶ B} {b : A ⟶ D} {c : B ⟶ E} {d : D ⟶ E},
      CategoryTheory.IsPushout a b c d → Mono a → Mono d

/-- A category is integral if it is both left and right integral. -/
class IsIntegral (C : Type u) [Category.{v} C] : Prop extends IsLeftIntegral C, IsRightIntegral C

/-- A preabelian category is left quasi-abelian if every pullback of a normal epimorphism
(cokernel) is a normal epimorphism. -/
class IsLeftQuasiAbelian (C : Type u) [Category.{v} C] [Preadditive C] : Prop where
  /-- Every pullback of a normal epimorphism is a normal epimorphism. -/
  normalEpi_of_isPullback_of_normalEpi :
    ∀ {A B D E : C} {a : A ⟶ B} {b : A ⟶ D} {c : B ⟶ E} {d : D ⟶ E},
      CategoryTheory.IsPullback a b c d → Nonempty (NormalEpi d) → Nonempty (NormalEpi a)

/-- A preabelian category is right quasi-abelian if every pushout of a normal monomorphism
(kernel) is a normal monomorphism. -/
class IsRightQuasiAbelian (C : Type u) [Category.{v} C] [Preadditive C] : Prop where
  /-- Every pushout of a normal monomorphism is a normal monomorphism. -/
  normalMono_of_isPushout_of_normalMono :
    ∀ {A B D E : C} {a : A ⟶ B} {b : A ⟶ D} {c : B ⟶ E} {d : D ⟶ E},
      CategoryTheory.IsPushout a b c d → Nonempty (NormalMono a) → Nonempty (NormalMono d)

/-- A preabelian category is quasi-abelian if it is both left and right quasi-abelian. -/
class IsQuasiAbelian (C : Type u) [Category.{v} C] [Preadditive C] : Prop extends
    IsLeftQuasiAbelian C, IsRightQuasiAbelian C

section Iff

/-- Definitional characterization of `IsLeftSemiAbelian C`. -/
lemma isLeftSemiAbelian_iff {C : Type u} [Category.{v} C] [Preadditive C] :
    IsLeftSemiAbelian C ↔
      ∀ {A B D E : C} {a : A ⟶ B} {b : A ⟶ D} {c : B ⟶ E} {d : D ⟶ E},
        CategoryTheory.IsPullback a b c d → Nonempty (NormalEpi d) → Epi a :=
  ⟨fun h ↦ h.epi_of_isPullback_of_normalEpi, fun h ↦ ⟨h⟩⟩

/-- Definitional characterization of `IsRightSemiAbelian C`. -/
lemma isRightSemiAbelian_iff {C : Type u} [Category.{v} C] [Preadditive C] :
    IsRightSemiAbelian C ↔
      ∀ {A B D E : C} {a : A ⟶ B} {b : A ⟶ D} {c : B ⟶ E} {d : D ⟶ E},
        CategoryTheory.IsPushout a b c d → Nonempty (NormalMono a) → Mono d :=
  ⟨fun h ↦ h.mono_of_isPushout_of_normalMono, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsSemiAbelian C` as the conjunction of left and right semi-abelianity. -/
lemma isSemiAbelian_iff {C : Type u} [Category.{v} C] [Preadditive C] :
    IsSemiAbelian C ↔ IsLeftSemiAbelian C ∧ IsRightSemiAbelian C :=
  ⟨fun h ↦ ⟨h.toIsLeftSemiAbelian, h.toIsRightSemiAbelian⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- Definitional characterization of `IsLeftIntegral C`. -/
lemma isLeftIntegral_iff {C : Type u} [Category.{v} C] :
    IsLeftIntegral C ↔
      ∀ {A B D E : C} {a : A ⟶ B} {b : A ⟶ D} {c : B ⟶ E} {d : D ⟶ E},
        CategoryTheory.IsPullback a b c d → Epi d → Epi a :=
  ⟨fun h ↦ h.epi_of_isPullback_of_epi, fun h ↦ ⟨h⟩⟩

/-- Definitional characterization of `IsRightIntegral C`. -/
lemma isRightIntegral_iff {C : Type u} [Category.{v} C] :
    IsRightIntegral C ↔
      ∀ {A B D E : C} {a : A ⟶ B} {b : A ⟶ D} {c : B ⟶ E} {d : D ⟶ E},
        CategoryTheory.IsPushout a b c d → Mono a → Mono d :=
  ⟨fun h ↦ h.mono_of_isPushout_of_mono, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsIntegral C` as the conjunction of left and right integrality. -/
lemma isIntegral_iff {C : Type u} [Category.{v} C] :
    IsIntegral C ↔ IsLeftIntegral C ∧ IsRightIntegral C :=
  ⟨fun h ↦ ⟨h.toIsLeftIntegral, h.toIsRightIntegral⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- Definitional characterization of `IsLeftQuasiAbelian C`. -/
lemma isLeftQuasiAbelian_iff {C : Type u} [Category.{v} C] [Preadditive C] :
    IsLeftQuasiAbelian C ↔
      ∀ {A B D E : C} {a : A ⟶ B} {b : A ⟶ D} {c : B ⟶ E} {d : D ⟶ E},
        CategoryTheory.IsPullback a b c d → Nonempty (NormalEpi d) → Nonempty (NormalEpi a) :=
  ⟨fun h ↦ h.normalEpi_of_isPullback_of_normalEpi, fun h ↦ ⟨h⟩⟩

/-- Definitional characterization of `IsRightQuasiAbelian C`. -/
lemma isRightQuasiAbelian_iff {C : Type u} [Category.{v} C] [Preadditive C] :
    IsRightQuasiAbelian C ↔
      ∀ {A B D E : C} {a : A ⟶ B} {b : A ⟶ D} {c : B ⟶ E} {d : D ⟶ E},
        CategoryTheory.IsPushout a b c d → Nonempty (NormalMono a) → Nonempty (NormalMono d) :=
  ⟨fun h ↦ h.normalMono_of_isPushout_of_normalMono, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsQuasiAbelian C` as the conjunction of left and right
quasi-abelianity. -/
lemma isQuasiAbelian_iff {C : Type u} [Category.{v} C] [Preadditive C] :
    IsQuasiAbelian C ↔ IsLeftQuasiAbelian C ∧ IsRightQuasiAbelian C :=
  ⟨fun h ↦ ⟨h.toIsLeftQuasiAbelian, h.toIsRightQuasiAbelian⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

end Iff

section PullbackPushoutHelpers

/-- In a left semi-abelian category, the second projection of a pullback square whose left leg is
a normal epimorphism is an epimorphism. -/
lemma epi_snd_of_isPullback_of_normalEpi {C : Type u} [Category.{v} C] [Preadditive C]
    [IsLeftSemiAbelian C] {A B D E : C} {a : A ⟶ B} {b : A ⟶ D}
    {c : B ⟶ E} {d : D ⟶ E} (hp : CategoryTheory.IsPullback a b c d)
    (hc : Nonempty (NormalEpi c)) : Epi b :=
  IsLeftSemiAbelian.epi_of_isPullback_of_normalEpi hp.flip hc

/-- In a right semi-abelian category, the left pushout leg of a pushout square whose left leg is
a normal monomorphism is a monomorphism. -/
lemma mono_inl_of_isPushout_of_normalMono {C : Type u} [Category.{v} C] [Preadditive C]
    [IsRightSemiAbelian C] {A B D E : C} {a : A ⟶ B} {b : A ⟶ D}
    {c : B ⟶ E} {d : D ⟶ E} (hp : CategoryTheory.IsPushout a b c d)
    (hb : Nonempty (NormalMono b)) : Mono c :=
  IsRightSemiAbelian.mono_of_isPushout_of_normalMono hp.flip hb

/-- In a left integral category, the second projection of a pullback square whose left leg is an
epimorphism is an epimorphism. -/
lemma epi_snd_of_isPullback_of_epi {C : Type u} [Category.{v} C]
    [IsLeftIntegral C] {A B D E : C} {a : A ⟶ B} {b : A ⟶ D}
    {c : B ⟶ E} {d : D ⟶ E} (hp : CategoryTheory.IsPullback a b c d) (hc : Epi c) : Epi b :=
  IsLeftIntegral.epi_of_isPullback_of_epi hp.flip hc

/-- In a right integral category, the left pushout leg of a pushout square whose left leg is a
monomorphism is a monomorphism. -/
lemma mono_inl_of_isPushout_of_mono {C : Type u} [Category.{v} C]
    [IsRightIntegral C] {A B D E : C} {a : A ⟶ B} {b : A ⟶ D}
    {c : B ⟶ E} {d : D ⟶ E} (hp : CategoryTheory.IsPushout a b c d) (hb : Mono b) : Mono c :=
  IsRightIntegral.mono_of_isPushout_of_mono hp.flip hb

/-- In a left quasi-abelian category, the second projection of a pullback square whose left leg is
a normal epimorphism is a normal epimorphism. -/
lemma normalEpi_snd_of_isPullback_of_normalEpi {C : Type u} [Category.{v} C] [Preadditive C]
    [IsLeftQuasiAbelian C] {A B D E : C} {a : A ⟶ B} {b : A ⟶ D}
    {c : B ⟶ E} {d : D ⟶ E} (hp : CategoryTheory.IsPullback a b c d)
    (hc : Nonempty (NormalEpi c)) : Nonempty (NormalEpi b) :=
  IsLeftQuasiAbelian.normalEpi_of_isPullback_of_normalEpi hp.flip hc

/-- In a right quasi-abelian category, the left pushout leg of a pushout square whose left leg is
a normal monomorphism is a normal monomorphism. -/
lemma normalMono_inl_of_isPushout_of_normalMono {C : Type u} [Category.{v} C] [Preadditive C]
    [IsRightQuasiAbelian C] {A B D E : C} {a : A ⟶ B} {b : A ⟶ D}
    {c : B ⟶ E} {d : D ⟶ E} (hp : CategoryTheory.IsPushout a b c d)
    (hb : Nonempty (NormalMono b)) : Nonempty (NormalMono c) :=
  IsRightQuasiAbelian.normalMono_of_isPushout_of_normalMono hp.flip hb

end PullbackPushoutHelpers

end RumpClasses

section OppositeDuality

section NormalOp

private lemma nonempty_normalEpi_op_iff {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X Y : C} (f : X ⟶ Y) :
    Nonempty (NormalEpi f.op) ↔ Nonempty (NormalMono f) :=
  ⟨fun ⟨h⟩ ↦ ⟨{
    Z := h.W.unop
    g := h.g.unop
    w := Quiver.Hom.op_inj (by simpa using h.w)
    isLimit := CokernelCofork.IsColimit.ofπUnop f.op h.w h.isColimit }⟩,
   fun ⟨h⟩ ↦ ⟨normalEpiOfNormalMonoUnop f.op h⟩⟩

private lemma nonempty_normalMono_op_iff {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X Y : C} (f : X ⟶ Y) :
    Nonempty (NormalMono f.op) ↔ Nonempty (NormalEpi f) :=
  ⟨fun ⟨h⟩ ↦ ⟨{
    W := h.Z.unop
    g := h.g.unop
    w := Quiver.Hom.op_inj (by simpa using h.w)
    isColimit := KernelFork.IsLimit.ofιUnop f.op h.w h.isLimit }⟩,
   fun ⟨h⟩ ↦ ⟨normalMonoOfNormalEpiUnop f.op h⟩⟩

end NormalOp

/-- `Cᵒᵖ` is left semi-abelian if and only if `C` is right semi-abelian. -/
theorem isLeftSemiAbelian_opposite_iff {C : Type u} [Category.{v} C] [Preadditive C] :
    IsLeftSemiAbelian Cᵒᵖ ↔ IsRightSemiAbelian C := by
  refine ⟨fun h ↦ ⟨fun {A B D E a b c d} hp ha ↦ ?_⟩,
    fun h ↦ ⟨fun {A B D E a b c d} hp hd ↦ ?_⟩⟩
  · have hEpi : Epi d.op := h.epi_of_isPullback_of_normalEpi hp.op
      ((nonempty_normalEpi_op_iff a).mpr ha)
    exact (op_epi_iff d).mp hEpi
  · have hMono : Mono a.unop := h.mono_of_isPushout_of_normalMono hp.unop
      ((nonempty_normalEpi_op_iff d.unop).mp (by simpa using hd))
    exact (unop_mono_iff a).mp hMono

/-- `Cᵒᵖ` is right semi-abelian if and only if `C` is left semi-abelian. -/
theorem isRightSemiAbelian_opposite_iff {C : Type u} [Category.{v} C] [Preadditive C] :
    IsRightSemiAbelian Cᵒᵖ ↔ IsLeftSemiAbelian C := by
  refine ⟨fun h ↦ ⟨fun {A B D E a b c d} hp hd ↦ ?_⟩,
    fun h ↦ ⟨fun {A B D E a b c d} hp ha ↦ ?_⟩⟩
  · have hMono : Mono a.op := h.mono_of_isPushout_of_normalMono hp.op
      ((nonempty_normalMono_op_iff d).mpr hd)
    exact (op_mono_iff a).mp hMono
  · have hEpi : Epi d.unop := h.epi_of_isPullback_of_normalEpi hp.unop
      ((nonempty_normalMono_op_iff a.unop).mp (by simpa using ha))
    exact (unop_epi_iff d).mp hEpi

/-- `Cᵒᵖ` is semi-abelian if and only if `C` is semi-abelian. -/
theorem isSemiAbelian_opposite_iff {C : Type u} [Category.{v} C] [Preadditive C] :
    IsSemiAbelian Cᵒᵖ ↔ IsSemiAbelian C := by
  rw [isSemiAbelian_iff, isSemiAbelian_iff, isLeftSemiAbelian_opposite_iff,
    isRightSemiAbelian_opposite_iff, and_comm]

/-- `Cᵒᵖ` is left integral if and only if `C` is right integral. -/
theorem isLeftIntegral_opposite_iff {C : Type u} [Category.{v} C] :
    IsLeftIntegral Cᵒᵖ ↔ IsRightIntegral C := by
  refine ⟨fun h ↦ ⟨fun {A B D E a b c d} hp ha ↦ ?_⟩,
    fun h ↦ ⟨fun {A B D E a b c d} hp hd ↦ ?_⟩⟩
  · have := ha
    have hEpi : Epi d.op := h.epi_of_isPullback_of_epi hp.op inferInstance
    exact (op_epi_iff d).mp hEpi
  · have := hd
    have hMono : Mono a.unop := h.mono_of_isPushout_of_mono hp.unop inferInstance
    exact (unop_mono_iff a).mp hMono

/-- `Cᵒᵖ` is right integral if and only if `C` is left integral. -/
theorem isRightIntegral_opposite_iff {C : Type u} [Category.{v} C] :
    IsRightIntegral Cᵒᵖ ↔ IsLeftIntegral C := by
  refine ⟨fun h ↦ ⟨fun {A B D E a b c d} hp hd ↦ ?_⟩,
    fun h ↦ ⟨fun {A B D E a b c d} hp ha ↦ ?_⟩⟩
  · have := hd
    have hMono : Mono a.op := h.mono_of_isPushout_of_mono hp.op inferInstance
    exact (op_mono_iff a).mp hMono
  · have := ha
    have hEpi : Epi d.unop := h.epi_of_isPullback_of_epi hp.unop inferInstance
    exact (unop_epi_iff d).mp hEpi

/-- `Cᵒᵖ` is integral if and only if `C` is integral. -/
theorem isIntegral_opposite_iff {C : Type u} [Category.{v} C] :
    IsIntegral Cᵒᵖ ↔ IsIntegral C := by
  rw [isIntegral_iff, isIntegral_iff, isLeftIntegral_opposite_iff, isRightIntegral_opposite_iff,
    and_comm]

/-- `Cᵒᵖ` is left quasi-abelian if and only if `C` is right quasi-abelian. -/
theorem isLeftQuasiAbelian_opposite_iff {C : Type u} [Category.{v} C] [Preadditive C] :
    IsLeftQuasiAbelian Cᵒᵖ ↔ IsRightQuasiAbelian C := by
  refine ⟨fun h ↦ ⟨fun {A B D E a b c d} hp ha ↦ ?_⟩,
    fun h ↦ ⟨fun {A B D E a b c d} hp hd ↦ ?_⟩⟩
  · exact (nonempty_normalEpi_op_iff d).mp
      (h.normalEpi_of_isPullback_of_normalEpi hp.op ((nonempty_normalEpi_op_iff a).mpr ha))
  · have hNM : Nonempty (NormalMono a.unop) :=
      h.normalMono_of_isPushout_of_normalMono hp.unop
        ((nonempty_normalEpi_op_iff d.unop).mp (by simpa using hd))
    simpa using (nonempty_normalEpi_op_iff a.unop).mpr hNM

/-- `Cᵒᵖ` is right quasi-abelian if and only if `C` is left quasi-abelian. -/
theorem isRightQuasiAbelian_opposite_iff {C : Type u} [Category.{v} C] [Preadditive C] :
    IsRightQuasiAbelian Cᵒᵖ ↔ IsLeftQuasiAbelian C := by
  refine ⟨fun h ↦ ⟨fun {A B D E a b c d} hp hd ↦ ?_⟩,
    fun h ↦ ⟨fun {A B D E a b c d} hp ha ↦ ?_⟩⟩
  · exact (nonempty_normalMono_op_iff a).mp
      (h.normalMono_of_isPushout_of_normalMono hp.op ((nonempty_normalMono_op_iff d).mpr hd))
  · have hNE : Nonempty (NormalEpi d.unop) :=
      h.normalEpi_of_isPullback_of_normalEpi hp.unop
        ((nonempty_normalMono_op_iff a.unop).mp (by simpa using ha))
    simpa using (nonempty_normalMono_op_iff d.unop).mpr hNE

/-- `Cᵒᵖ` is quasi-abelian if and only if `C` is quasi-abelian. -/
theorem isQuasiAbelian_opposite_iff {C : Type u} [Category.{v} C] [Preadditive C] :
    IsQuasiAbelian Cᵒᵖ ↔ IsQuasiAbelian C := by
  rw [isQuasiAbelian_iff, isQuasiAbelian_iff, isLeftQuasiAbelian_opposite_iff,
    isRightQuasiAbelian_opposite_iff, and_comm]

section OppositeInstances

instance (priority := 100) instIsRightIntegralOpposite {C : Type u} [Category.{v} C]
    [IsLeftIntegral C] : IsRightIntegral Cᵒᵖ :=
  isRightIntegral_opposite_iff.mpr inferInstance

instance (priority := 100) instIsLeftIntegralOpposite {C : Type u} [Category.{v} C]
    [IsRightIntegral C] : IsLeftIntegral Cᵒᵖ :=
  isLeftIntegral_opposite_iff.mpr inferInstance

instance (priority := 100) instIsIntegralOpposite {C : Type u} [Category.{v} C]
    [IsIntegral C] : IsIntegral Cᵒᵖ :=
  isIntegral_opposite_iff.mpr inferInstance

variable {C : Type u} [Category.{v} C] [Preadditive C]

instance (priority := 100) instIsRightSemiAbelianOpposite [IsLeftSemiAbelian C] :
    IsRightSemiAbelian Cᵒᵖ :=
  isRightSemiAbelian_opposite_iff.mpr inferInstance

instance (priority := 100) instIsLeftSemiAbelianOpposite [IsRightSemiAbelian C] :
    IsLeftSemiAbelian Cᵒᵖ :=
  isLeftSemiAbelian_opposite_iff.mpr inferInstance

instance (priority := 100) instIsSemiAbelianOpposite [IsSemiAbelian C] : IsSemiAbelian Cᵒᵖ :=
  isSemiAbelian_opposite_iff.mpr inferInstance

instance (priority := 100) instIsRightQuasiAbelianOpposite [IsLeftQuasiAbelian C] :
    IsRightQuasiAbelian Cᵒᵖ :=
  isRightQuasiAbelian_opposite_iff.mpr inferInstance

instance (priority := 100) instIsLeftQuasiAbelianOpposite [IsRightQuasiAbelian C] :
    IsLeftQuasiAbelian Cᵒᵖ :=
  isLeftQuasiAbelian_opposite_iff.mpr inferInstance

instance (priority := 100) instIsQuasiAbelianOpposite [IsQuasiAbelian C] : IsQuasiAbelian Cᵒᵖ :=
  isQuasiAbelian_opposite_iff.mpr inferInstance

end OppositeInstances

end OppositeDuality

end CategoryTheory.Preabelian

namespace CategoryTheory.Equivalence

open _root_.CategoryTheory _root_.CategoryTheory.Limits CategoryTheory.Preabelian

universe v₁ v₂ u₁ u₂

@[instance_reducible]
private def normalMono_of_normalMono_map {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (e : C ≌ D) {X Y : D} {f : X ⟶ Y} (hf : NormalMono (e.inverse.map f)) : NormalMono f where
  Z := e.functor.obj hf.Z
  g := e.counitIso.inv.app Y ≫ e.functor.map hf.g
  w := by
    have hnat := e.counitIso.inv.naturality f
    dsimp only [Functor.comp_map, Functor.id_map] at hnat
    rw [← Category.assoc, hnat, Category.assoc, ← e.functor.map_comp, hf.w,
      e.functor.map_zero, comp_zero]
  isLimit := by
    have hk_eq {W : D} (k : W ⟶ Y)
        (hk : k ≫ e.counitIso.inv.app Y ≫ e.functor.map hf.g = 0) :
        e.inverse.map k ≫ hf.g = 0 := by
      apply e.functor.map_injective
      rw [e.functor.map_comp, e.functor.map_zero]
      have hnat := e.counitIso.hom.naturality k
      dsimp only [Functor.comp_map, Functor.id_map] at hnat
      calc
        e.functor.map (e.inverse.map k) ≫ e.functor.map hf.g
          = (e.functor.map (e.inverse.map k) ≫ 𝟙 (e.functor.obj (e.inverse.obj Y))) ≫
              e.functor.map hf.g := by rw [Category.comp_id]
        _ = (e.functor.map (e.inverse.map k) ≫ (e.counitIso.hom.app Y ≫
              e.counitIso.inv.app Y)) ≫ e.functor.map hf.g := by
            simp
        _ = (e.counitIso.hom.app W ≫ k ≫ e.counitIso.inv.app Y) ≫ e.functor.map hf.g := by
            rw [← Category.assoc, hnat]; simp only [Category.assoc]
        _ = e.counitIso.hom.app W ≫ k ≫ e.counitIso.inv.app Y ≫ e.functor.map hf.g := by
            simp only [Category.assoc]
        _ = 0 := by rw [hk, comp_zero]
    let lift {W : D} (k : W ⟶ Y)
        (hk : k ≫ e.counitIso.inv.app Y ≫ e.functor.map hf.g = 0) : W ⟶ X :=
      e.counitIso.inv.app W ≫
        e.functor.map (KernelFork.IsLimit.lift' hf.isLimit (e.inverse.map k) (hk_eq k hk)).val ≫
        e.counitIso.hom.app X
    refine KernelFork.IsLimit.ofι f _ lift ?_ ?_
    · intro W k hk
      dsimp [lift]
      have hnat1 := e.counitIso.hom.naturality f
      have hnat2 := e.counitIso.inv.naturality k
      dsimp only [Functor.comp_map, Functor.id_map] at hnat1 hnat2
      let l := KernelFork.IsLimit.lift' hf.isLimit (e.inverse.map k) (hk_eq k hk)
      have hl : l.val ≫ e.inverse.map f = e.inverse.map k := l.property
      calc
        (e.counitIso.inv.app W ≫ e.functor.map l.val ≫ e.counitIso.hom.app X) ≫ f
          = e.counitIso.inv.app W ≫ e.functor.map (l.val ≫ e.inverse.map f) ≫
              e.counitIso.hom.app Y := by
            simp only [Category.assoc, ← hnat1, e.functor.map_comp]
        _ = e.counitIso.inv.app W ≫ e.functor.map (e.inverse.map k) ≫
              e.counitIso.hom.app Y := by
            rw [hl]
        _ = (k ≫ e.counitIso.inv.app Y) ≫ e.counitIso.hom.app Y := by
            rw [← Category.assoc, ← hnat2]
        _ = k := by simp
    · intro W k hk m hm
      dsimp [lift]
      have hl : e.inverse.map m =
          (KernelFork.IsLimit.lift' hf.isLimit (e.inverse.map k) (hk_eq k hk)).val :=
        Fork.IsLimit.hom_ext hf.isLimit (by
          simpa [← e.inverse.map_comp, hm] using
            (KernelFork.IsLimit.lift' hf.isLimit (e.inverse.map k) (hk_eq k hk)).property.symm)
      have hnat := e.counitIso.inv.naturality m
      dsimp only [Functor.comp_map, Functor.id_map] at hnat
      rw [← hl, ← Category.assoc, ← hnat]
      simp

@[instance_reducible]
private def normalEpi_of_normalEpi_map {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (e : C ≌ D) {X Y : D} {f : X ⟶ Y} (hf : NormalEpi (e.inverse.map f)) : NormalEpi f where
  W := e.functor.obj hf.W
  g := e.functor.map hf.g ≫ e.counitIso.hom.app X
  w := by
    have hnat := e.counitIso.hom.naturality f
    dsimp only [Functor.comp_map, Functor.id_map] at hnat
    rw [Category.assoc, ← hnat, ← Category.assoc, ← e.functor.map_comp, hf.w,
      e.functor.map_zero, zero_comp]
  isColimit := by
    have hk_eq {Z : D} (k : X ⟶ Z)
        (hk : (e.functor.map hf.g ≫ e.counitIso.hom.app X) ≫ k = 0) :
        hf.g ≫ e.inverse.map k = 0 := by
      apply e.functor.map_injective
      rw [e.functor.map_comp, e.functor.map_zero]
      have hnat := e.counitIso.hom.naturality k
      dsimp only [Functor.comp_map, Functor.id_map] at hnat
      calc
        e.functor.map hf.g ≫ e.functor.map (e.inverse.map k)
          = e.functor.map hf.g ≫ e.functor.map (e.inverse.map k) ≫
              𝟙 (e.functor.obj (e.inverse.obj Z)) := by rw [Category.comp_id]
        _ = e.functor.map hf.g ≫ e.functor.map (e.inverse.map k) ≫
              e.counitIso.hom.app Z ≫ e.counitIso.inv.app Z := by
            simp
        _ = ((e.functor.map hf.g ≫ e.counitIso.hom.app X) ≫ k) ≫ e.counitIso.inv.app Z := by
            rw [← Category.assoc (e.functor.map (e.inverse.map k)), hnat]
            simp only [Category.assoc]
        _ = 0 := by rw [hk, zero_comp]
    let desc {Z : D} (k : X ⟶ Z)
        (hk : (e.functor.map hf.g ≫ e.counitIso.hom.app X) ≫ k = 0) : Y ⟶ Z :=
      e.counitIso.inv.app Y ≫
        e.functor.map (CokernelCofork.IsColimit.desc' hf.isColimit (e.inverse.map k)
          (hk_eq k hk)).val ≫
        e.counitIso.hom.app Z
    refine CokernelCofork.IsColimit.ofπ f _ desc ?_ ?_
    · intro Z k hk
      dsimp [desc]
      have hnat1 := e.counitIso.inv.naturality f
      have hnat2 := e.counitIso.inv.naturality k
      dsimp only [Functor.comp_map, Functor.id_map] at hnat1 hnat2
      have hl := (CokernelCofork.IsColimit.desc' hf.isColimit (e.inverse.map k)
        (hk_eq k hk)).property
      dsimp only [CokernelCofork.π_ofπ] at hl
      calc
        f ≫ e.counitIso.inv.app Y ≫
            e.functor.map (CokernelCofork.IsColimit.desc' hf.isColimit (e.inverse.map k)
              (hk_eq k hk)).val ≫
            e.counitIso.hom.app Z
          = e.counitIso.inv.app X ≫
              e.functor.map (e.inverse.map f ≫
                (CokernelCofork.IsColimit.desc' hf.isColimit (e.inverse.map k) (hk_eq k hk)).val) ≫
              e.counitIso.hom.app Z := by
            rw [← Category.assoc, hnat1]
            simp only [Category.assoc, e.functor.map_comp]
        _ = e.counitIso.inv.app X ≫ e.functor.map (e.inverse.map k) ≫ e.counitIso.hom.app Z := by
            rw [hl]
        _ = (k ≫ e.counitIso.inv.app Z) ≫ e.counitIso.hom.app Z := by
            rw [← Category.assoc, ← hnat2]
        _ = k := by simp
    · intro Z k hk m hm
      dsimp [desc]
      have hl : e.inverse.map m =
          (CokernelCofork.IsColimit.desc' hf.isColimit (e.inverse.map k) (hk_eq k hk)).val :=
        Cofork.IsColimit.hom_ext hf.isColimit (by
          simpa [← e.inverse.map_comp, hm] using
            (CokernelCofork.IsColimit.desc' hf.isColimit (e.inverse.map k)
              (hk_eq k hk)).property.symm)
      have hnat := e.counitIso.inv.naturality m
      dsimp only [Functor.comp_map, Functor.id_map] at hnat
      rw [← hl, ← Category.assoc, ← hnat]
      simp

private lemma nonempty_normalMono_map_iff {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (e : C ≌ D) {X Y : D} (f : X ⟶ Y) :
    Nonempty (NormalMono (e.inverse.map f)) ↔ Nonempty (NormalMono f) := by
  refine ⟨fun ⟨h⟩ ↦ ⟨normalMono_of_normalMono_map e h⟩, fun ⟨h⟩ ↦ ?_⟩
  have h1 : NormalMono (e.symm.inverse.map (e.inverse.map f)) := by
    refine NormalMono.ofArrowIso h (Arrow.isoMk (e.counitIso.app X).symm
      (e.counitIso.app Y).symm ?_)
    have hnat := e.counitIso.inv.naturality f
    dsimp [Arrow.mk] at hnat ⊢
    exact hnat.symm
  exact ⟨normalMono_of_normalMono_map e.symm h1⟩

private lemma nonempty_normalEpi_map_iff {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (e : C ≌ D) {X Y : D} (f : X ⟶ Y) :
    Nonempty (NormalEpi (e.inverse.map f)) ↔ Nonempty (NormalEpi f) := by
  refine ⟨fun ⟨h⟩ ↦ ⟨normalEpi_of_normalEpi_map e h⟩, fun ⟨h⟩ ↦ ?_⟩
  have h1 : NormalEpi (e.symm.inverse.map (e.inverse.map f)) := by
    refine NormalEpi.ofArrowIso h (Arrow.isoMk (e.counitIso.app X).symm
      (e.counitIso.app Y).symm ?_)
    have hnat := e.counitIso.inv.naturality f
    dsimp [Arrow.mk] at hnat ⊢
    exact hnat.symm
  exact ⟨normalEpi_of_normalEpi_map e.symm h1⟩

section Transfer

/-- Transfer `IsPreabelian` across a category equivalence between preadditive categories. -/
theorem isPreabelian {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] (e : C ≌ D) [IsPreabelian C] :
    IsPreabelian D := by
  have : HasFiniteProducts D := ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  have : HasEqualizers C := hasEqualizers C
  have : HasCoequalizers C := hasCoequalizers C
  have : HasEqualizers D := Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  have : HasCoequalizers D := Adjunction.hasColimitsOfShape_of_equivalence e.inverse
  have : HasKernels D := ⟨fun _ ↦ inferInstance⟩
  have : HasCokernels D := ⟨fun _ ↦ inferInstance⟩
  exact ⟨⟩

/-- Equivalence invariance of `IsPreabelian`. -/
theorem isPreabelian_iff {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] (e : C ≌ D) :
    IsPreabelian C ↔ IsPreabelian D :=
  ⟨fun _ ↦ isPreabelian e, fun _ ↦ isPreabelian e.symm⟩

/-- Transfer `IsLeftSemiAbelian` across an equivalence. -/
theorem isLeftSemiAbelian {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    (e : C ≌ D) [IsLeftSemiAbelian C] : IsLeftSemiAbelian D where
  epi_of_isPullback_of_normalEpi {_ _ _ _ _ _ _ d} hp hd :=
    e.inverse.epi_of_epi_map <| IsLeftSemiAbelian.epi_of_isPullback_of_normalEpi
      (IsPullback.of_isLimit (isLimitPullbackConeMapOfIsLimit e.inverse hp.w hp.isLimit))
      ((nonempty_normalEpi_map_iff e d).mpr hd)

/-- Equivalence invariance of `IsLeftSemiAbelian`. -/
theorem isLeftSemiAbelian_iff {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] (e : C ≌ D) :
    IsLeftSemiAbelian C ↔ IsLeftSemiAbelian D :=
  ⟨fun _ ↦ isLeftSemiAbelian e, fun _ ↦ isLeftSemiAbelian e.symm⟩

/-- Transfer `IsRightSemiAbelian` across an equivalence. -/
theorem isRightSemiAbelian {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    (e : C ≌ D) [IsRightSemiAbelian C] : IsRightSemiAbelian D where
  mono_of_isPushout_of_normalMono {_ _ _ _ a _ _ _} hp ha :=
    e.inverse.mono_of_mono_map <| IsRightSemiAbelian.mono_of_isPushout_of_normalMono
      (IsPushout.of_isColimit (isColimitPushoutCoconeMapOfIsColimit e.inverse hp.w hp.isColimit))
      ((nonempty_normalMono_map_iff e a).mpr ha)

/-- Equivalence invariance of `IsRightSemiAbelian`. -/
theorem isRightSemiAbelian_iff {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] (e : C ≌ D) :
    IsRightSemiAbelian C ↔ IsRightSemiAbelian D :=
  ⟨fun _ ↦ isRightSemiAbelian e, fun _ ↦ isRightSemiAbelian e.symm⟩

/-- Transfer `IsSemiAbelian` across an equivalence. -/
theorem isSemiAbelian {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    (e : C ≌ D) [IsSemiAbelian C] : IsSemiAbelian D :=
  have := isLeftSemiAbelian e
  have := isRightSemiAbelian e
  ⟨⟩

/-- Equivalence invariance of `IsSemiAbelian`. -/
theorem isSemiAbelian_iff {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] (e : C ≌ D) :
    IsSemiAbelian C ↔ IsSemiAbelian D :=
  ⟨fun _ ↦ isSemiAbelian e, fun _ ↦ isSemiAbelian e.symm⟩

/-- Transfer `IsLeftIntegral` across an equivalence. -/
theorem isLeftIntegral {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) [IsLeftIntegral C] : IsLeftIntegral D where
  epi_of_isPullback_of_epi {_ _ _ _ _ _ _ d} hp _ :=
    e.inverse.epi_of_epi_map <| IsLeftIntegral.epi_of_isPullback_of_epi
      (IsPullback.of_isLimit (isLimitPullbackConeMapOfIsLimit e.inverse hp.w hp.isLimit))
      (inferInstance : Epi (e.inverse.map d))

/-- Equivalence invariance of `IsLeftIntegral`. -/
theorem isLeftIntegral_iff {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (e : C ≌ D) :
    IsLeftIntegral C ↔ IsLeftIntegral D :=
  ⟨fun _ ↦ isLeftIntegral e, fun _ ↦ isLeftIntegral e.symm⟩

/-- Transfer `IsRightIntegral` across an equivalence. -/
theorem isRightIntegral {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) [IsRightIntegral C] : IsRightIntegral D where
  mono_of_isPushout_of_mono {_ _ _ _ a _ _ _} hp _ :=
    e.inverse.mono_of_mono_map <| IsRightIntegral.mono_of_isPushout_of_mono
      (IsPushout.of_isColimit (isColimitPushoutCoconeMapOfIsColimit e.inverse hp.w hp.isColimit))
      (inferInstance : Mono (e.inverse.map a))

/-- Equivalence invariance of `IsRightIntegral`. -/
theorem isRightIntegral_iff {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (e : C ≌ D) :
    IsRightIntegral C ↔ IsRightIntegral D :=
  ⟨fun _ ↦ isRightIntegral e, fun _ ↦ isRightIntegral e.symm⟩

/-- Transfer `IsIntegral` across an equivalence. -/
theorem isIntegral {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) [IsIntegral C] : IsIntegral D :=
  have := isLeftIntegral e
  have := isRightIntegral e
  ⟨⟩

/-- Equivalence invariance of `IsIntegral`. -/
theorem isIntegral_iff {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (e : C ≌ D) :
    IsIntegral C ↔ IsIntegral D :=
  ⟨fun _ ↦ isIntegral e, fun _ ↦ isIntegral e.symm⟩

/-- Transfer `IsLeftQuasiAbelian` across an equivalence. -/
theorem isLeftQuasiAbelian {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    (e : C ≌ D) [IsLeftQuasiAbelian C] : IsLeftQuasiAbelian D where
  normalEpi_of_isPullback_of_normalEpi {_ _ _ _ a _ _ d} hp hd :=
    (nonempty_normalEpi_map_iff e a).mp <|
      IsLeftQuasiAbelian.normalEpi_of_isPullback_of_normalEpi
        (IsPullback.of_isLimit (isLimitPullbackConeMapOfIsLimit e.inverse hp.w hp.isLimit))
        ((nonempty_normalEpi_map_iff e d).mpr hd)

/-- Equivalence invariance of `IsLeftQuasiAbelian`. -/
theorem isLeftQuasiAbelian_iff {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] (e : C ≌ D) :
    IsLeftQuasiAbelian C ↔ IsLeftQuasiAbelian D :=
  ⟨fun _ ↦ isLeftQuasiAbelian e, fun _ ↦ isLeftQuasiAbelian e.symm⟩

/-- Transfer `IsRightQuasiAbelian` across an equivalence. -/
theorem isRightQuasiAbelian {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    (e : C ≌ D) [IsRightQuasiAbelian C] : IsRightQuasiAbelian D where
  normalMono_of_isPushout_of_normalMono {_ _ _ _ a _ _ d} hp ha :=
    (nonempty_normalMono_map_iff e d).mp <|
      IsRightQuasiAbelian.normalMono_of_isPushout_of_normalMono
        (IsPushout.of_isColimit (isColimitPushoutCoconeMapOfIsColimit e.inverse hp.w hp.isColimit))
        ((nonempty_normalMono_map_iff e a).mpr ha)

/-- Equivalence invariance of `IsRightQuasiAbelian`. -/
theorem isRightQuasiAbelian_iff {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] (e : C ≌ D) :
    IsRightQuasiAbelian C ↔ IsRightQuasiAbelian D :=
  ⟨fun _ ↦ isRightQuasiAbelian e, fun _ ↦ isRightQuasiAbelian e.symm⟩

/-- Transfer `IsQuasiAbelian` across an equivalence. -/
theorem isQuasiAbelian {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    (e : C ≌ D) [IsQuasiAbelian C] : IsQuasiAbelian D :=
  have := isLeftQuasiAbelian e
  have := isRightQuasiAbelian e
  ⟨⟩

/-- Equivalence invariance of `IsQuasiAbelian`. -/
theorem isQuasiAbelian_iff {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] (e : C ≌ D) :
    IsQuasiAbelian C ↔ IsQuasiAbelian D :=
  ⟨fun _ ↦ isQuasiAbelian e, fun _ ↦ isQuasiAbelian e.symm⟩

end Transfer

end CategoryTheory.Equivalence

end PaperLib
