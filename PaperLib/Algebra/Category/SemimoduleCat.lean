/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Algebra.Category.SemimoduleCat.Sections

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Categories of Semimodules, Scalar-Change Triples, and Additive Non-Balancedness

Categorical limits, free–forgetful adjunction, scalar-change adjoint triple, and non-balancedness
for `SemimoduleCat R` and `AddCommMonCat`.

## Main declarations

- `SemimoduleCat.isIso_iff_bijective`, `SemimoduleCat.mono_iff_injective`,
  `SemimoduleCat.epi_of_surjective`, `SemimoduleCat.isZero_of_punit`,
  `SemimoduleCat.binaryBiproductData`, `SemimoduleCat.limitCone`, `SemimoduleCat.limitConeIsLimit`:
  morphism criteria, biproducts, and small limit cones via `SemimoduleCat.sectionsSubmodule`.
- `SemimoduleCat.free`, `SemimoduleCat.adj`, `SemimoduleCat.nontrivial_free_obj`: free–forgetful
  adjunction on `SemimoduleCat R`.
- `SemimoduleCat.restrictScalars`, `SemimoduleCat.extendScalars`, `SemimoduleCat.CoextendHom`,
  `SemimoduleCat.coextendScalars`, `SemimoduleCat.extendScalarsRestrictScalarsAdj`,
  `SemimoduleCat.restrictScalarsCoextendScalarsAdj`: scalar-change functors and adjoint triple.
- `AddCommMonCat.natToInt`, `AddCommMonCat.not_balanced`, `SemimoduleCat.natToInt`,
  `SemimoduleCat.not_balanced_nat`, `SemimoduleCat.exists_mono_epi_not_isIso_nat`: epimorphic
  inclusion `ℕ ↪ ℤ` and failure of balancedness.

## References

* James Borger, Jaiung Jun, *Facets of module theory over semirings*, arXiv:2405.18645 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct

universe t u u₁ u₂ v w

private lemma addMonoidHom_uliftInt_eq_of_nat {M : Type*} [AddCommMonoid M] (g h : ULift.{u} ℤ →+ M)
    (hnat : ∀ n : ℕ, g ⟨(n : ℤ)⟩ = h ⟨(n : ℤ)⟩) (z : ULift.{u} ℤ) : g z = h z := by
  rcases z with ⟨z⟩
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · exact hnat n
  · have hs : (⟨(n : ℤ)⟩ : ULift.{u} ℤ) + ⟨-(n : ℤ)⟩ = 0 := ULift.ext (add_neg_cancel (n : ℤ))
    calc g ⟨-(n : ℤ)⟩ = g ⟨-(n : ℤ)⟩ + (h ⟨(n : ℤ)⟩ + h ⟨-(n : ℤ)⟩) := by
          rw [← map_add, hs, map_zero, add_zero]
      _ = (g ⟨(n : ℤ)⟩ + g ⟨-(n : ℤ)⟩) + h ⟨-(n : ℤ)⟩ := by
          rw [← hnat n, ← add_assoc, add_comm (g ⟨-(n : ℤ)⟩)]
      _ = h ⟨-(n : ℤ)⟩ := by rw [← map_add, hs, map_zero, zero_add]

namespace SemimoduleCat

section Morphisms
variable {R : Type u} [Semiring R] {M N : SemimoduleCat.{v} R}
/-- A morphism in `SemimoduleCat R` is an isomorphism iff its underlying map is bijective. -/
theorem isIso_iff_bijective (f : M ⟶ N) : IsIso f ↔ Function.Bijective f.hom :=
  ConcreteCategory.isIso_iff_bijective f

/-- Over any semiring `R`, `f : M ⟶ N` in `SemimoduleCat R` is monic iff `f.hom` is injective. -/
theorem mono_iff_injective (f : M ⟶ N) : Mono f ↔ Function.Injective f.hom := by
  refine ⟨fun hf x y hxy ↦ ?_, fun hinj ↦ ⟨fun _ _ hgh ↦ hom_ext <| DFunLike.ext _ _ fun z ↦
    hinj (congrArg (fun k : _ ⟶ N ↦ k.hom z) hgh)⟩⟩
  let K : Submodule R (M × M) :=
    { carrier := {p : M × M | f.hom p.1 = f.hom p.2}, zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ (map_add f.hom a.1 b.1).trans
        ((congrArg₂ (· + ·) ha hb).trans (map_add f.hom a.2 b.2).symm)
      smul_mem' := fun r {a} ha ↦ (map_smul f.hom r a.1).trans
        ((congrArg (r • ·) ha).trans (map_smul f.hom r a.2).symm) }
  have hcomp : (ofHom ((LinearMap.fst R M M).comp K.subtype) : of R K ⟶ M) ≫ f =
      ofHom ((LinearMap.snd R M M).comp K.subtype) ≫ f :=
        hom_ext (DFunLike.ext _ _ fun p ↦ p.property)
  exact congrArg (fun k : of R K ⟶ M ↦ k.hom ⟨(x, y), hxy⟩) ((cancel_mono f).mp hcomp)

/-- The forgetful functor `SemimoduleCat.{v} R ⥤ Type v` preserves monomorphisms. -/
instance instPreservesMonomorphismsForget :
    (forget (SemimoduleCat.{v} R)).PreservesMonomorphisms where
  preserves f hf := (CategoryTheory.mono_iff_injective _).mpr ((mono_iff_injective f).mp hf)

/-- Any morphism in `SemimoduleCat R` with surjective underlying map is an epimorphism. -/
theorem epi_of_surjective (f : M ⟶ N) (hf : Function.Surjective f.hom) : Epi f :=
  ⟨fun _ _ hgh ↦ hom_ext <| DFunLike.ext _ _ fun y ↦ let ⟨x, hx⟩ := hf y
    hx ▸ congrArg (fun k : M ⟶ _ ↦ k.hom x) hgh⟩
end Morphisms

section BinaryBiproducts
variable {R : Type u} [Semiring R] (M N : SemimoduleCat.{v} R)
/-- The single-point `R`-semimodule `of R PUnit` is a zero object in `SemimoduleCat.{v} R`. -/
theorem isZero_of_punit : IsZero (of R PUnit.{v + 1}) := isZero_of_subsingleton _

/-- Canonical binary bicone on `of R (M × N)` in `SemimoduleCat R`. -/
def binaryBicone : BinaryBicone M N :=
  { pt := of R (M × N), fst := ofHom (LinearMap.fst R M N), snd := ofHom (LinearMap.snd R M N)
    inl := ofHom (LinearMap.inl R M N), inr := ofHom (LinearMap.inr R M N)
    inl_fst := rfl, inl_snd := rfl, inr_fst := rfl, inr_snd := rfl }

/-- Cone point of `binaryBicone M N`. -/
theorem binaryBicone_pt_def : (binaryBicone M N).pt = of R (M × N) := rfl

/-- First projection of `binaryBicone M N` evaluated on a pair. -/
@[simp, grind =]
theorem binaryBicone_fst_apply (p : M × N) : (binaryBicone M N).fst.hom p = p.1 := rfl

/-- Second projection of `binaryBicone M N` evaluated on a pair. -/
@[simp, grind =]
theorem binaryBicone_snd_apply (p : M × N) : (binaryBicone M N).snd.hom p = p.2 := rfl

/-- Left inclusion of `binaryBicone M N` evaluated at `m : M`. -/
@[simp, grind =]
theorem binaryBicone_inl_apply (m : M) : (binaryBicone M N).inl.hom m = (m, 0) := rfl

/-- Right inclusion of `binaryBicone M N` evaluated at `n : N`. -/
@[simp, grind =]
theorem binaryBicone_inr_apply (n : N) : (binaryBicone M N).inr.hom n = (0, n) := rfl

/-- Explicit binary biproduct data on `of R (M × N)` in `SemimoduleCat R`. -/
def binaryBiproductData : BinaryBiproductData M N where
  bicone := binaryBicone M N
  isBilimit :=
    { isLimit := BinaryFan.IsLimit.mk _ (fun f g ↦ ofHom (f.hom.prod g.hom)) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) fun _ _ _ h₁ h₂ ↦ hom_ext <| DFunLike.ext _ _ fun x ↦
          Prod.ext (congrArg (fun k : _ ⟶ M ↦ k.hom x) h₁) (congrArg (fun k : _ ⟶ N ↦ k.hom x) h₂)
      isColimit := BinaryCofan.IsColimit.mk _ (fun f g ↦ ofHom (f.hom.coprod g.hom))
        (fun f g ↦ hom_ext <| DFunLike.ext _ _ fun x ↦
          (congrArg (f.hom x + ·) (map_zero g.hom)).trans (add_zero _))
        (fun f g ↦ hom_ext <| DFunLike.ext _ _ fun y ↦
          (congrArg (· + g.hom y) (map_zero f.hom)).trans (zero_add _))
        fun _ _ m h₁ h₂ ↦ hom_ext <| DFunLike.ext _ _ fun ⟨x, y⟩ ↦
          let hpair : ((x, y) : M × N) = (x, (0 : N)) + ((0 : M), y) := by simp
          (congrArg m.hom hpair).trans ((map_add m.hom _ _).trans (congrArg₂ (· + ·)
            (congrArg (fun k : M ⟶ _ ↦ k.hom x) h₁) (congrArg (fun k : N ⟶ _ ↦ k.hom y) h₂))) }

/-- Underlying bicone of `binaryBiproductData M N`. -/
@[simp, grind =] theorem binaryBiproductData_bicone :
    (binaryBiproductData M N).bicone = binaryBicone M N := rfl

/-- `SemimoduleCat R` has all binary biproducts. -/
instance instHasBinaryBiproducts : HasBinaryBiproducts (SemimoduleCat.{v} R) :=
  ⟨fun M N ↦ HasBinaryBiproduct.mk (binaryBiproductData M N)⟩
end BinaryBiproducts

section SmallLimits
variable {R : Type u} [Semiring R] {J : Type v} [Category.{t} J] (F : J ⥤ SemimoduleCat.{w} R)
/-- Bijection between `(F ⋙ forget (SemimoduleCat R)).sections` and `sectionsSubmodule F`. -/
def sectionsEquiv : (F ⋙ forget (SemimoduleCat.{w} R)).sections ≃ sectionsSubmodule F :=
  { toFun := fun s ↦ ⟨s.val, mem_sectionsSubmodule.mpr fun f ↦ s.property f⟩
    invFun := fun s ↦ ⟨s.val, fun f ↦ mem_sectionsSubmodule.mp s.property f⟩
    left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Underlying family of `sectionsEquiv F s`. -/
theorem sectionsEquiv_def (s : (F ⋙ forget (SemimoduleCat.{w} R)).sections) :
    (sectionsEquiv F s).val = s.val := rfl

/-- Coordinate evaluation of `sectionsEquiv F s` at `j : J`. -/
@[simp, grind =] theorem sectionsEquiv_apply_coe (s : (F ⋙ forget (SemimoduleCat.{w} R)).sections)
    (j : J) : (sectionsEquiv F s).val j = s.val j := rfl

/-- Coordinate evaluation of `(sectionsEquiv F).symm s` at `j : J`. -/
@[simp, grind =] theorem sectionsEquiv_symm_apply_coe (s : sectionsSubmodule F) (j : J) :
    ((sectionsEquiv F).symm s).val j = s.val j := rfl
section GivenSmallSections
variable [Small.{w} (F ⋙ forget (SemimoduleCat.{w} R)).sections]
/-- Smallness of `(F ⋙ forget (SemimoduleCat R)).sections` transfers to `sectionsSubmodule F`. -/
instance instSmallSectionsSubmodule : Small.{w} (sectionsSubmodule F) :=
  small_map (sectionsEquiv F).symm

/-- Explicit small limit cone for `F : J ⥤ SemimoduleCat R` on `Shrink (sectionsSubmodule F)`. -/
noncomputable def limitCone : Cone F where
  pt := of R (Shrink.{w} (sectionsSubmodule F))
  π := { app := fun j ↦ ofHom ((LinearMap.proj j).comp ((sectionsSubmodule F).subtype.comp
           (Shrink.linearEquiv R (sectionsSubmodule F)).toLinearMap))
         naturality := fun _ _ u ↦ hom_ext <| DFunLike.ext _ _ fun x ↦
           (mem_sectionsSubmodule.mp
             ((Shrink.linearEquiv R (sectionsSubmodule F)) x).property (f := u)).symm }

/-- Cone point of `limitCone F`. -/
theorem limitCone_pt_def : (limitCone F).pt = of R (Shrink.{w} (sectionsSubmodule F)) := rfl

/-- Evaluation of the `j`-th projection of `limitCone F`. -/
@[simp, grind =] theorem limitCone_π_apply (j : J) (x : (limitCone F).pt) :
    dsimp% ((limitCone F).π.app j).hom x = ((Shrink.linearEquiv R _) x).val j := rfl

/-- Universal lift of a cone `s : Cone F` into `limitCone F`. -/
noncomputable def limitConeLift (s : Cone F) : s.pt ⟶ (limitCone F).pt :=
  ofHom (Y := of R (Shrink.{w} (sectionsSubmodule F))) <|
    (Shrink.linearEquiv R (sectionsSubmodule F)).symm.toLinearMap.comp
      ({ toFun := fun x ↦ ⟨fun j ↦ (s.π.app j).hom x, mem_sectionsSubmodule.mpr fun {_ j} u ↦
           congrArg (fun k : s.pt ⟶ F.obj j ↦ k.hom x) (s.w u)⟩
         map_add' := fun x y ↦ Subtype.ext <| funext fun j ↦ map_add (s.π.app j).hom x y
         map_smul' := fun (r : R) x ↦ Subtype.ext <| funext fun j ↦
           map_smul (s.π.app j).hom r x } : s.pt →ₗ[R] sectionsSubmodule F)

/-- Applying `Shrink.linearEquiv` to `limitConeLift F s` recovers the cone legs `(s.π.app j)`. -/
@[simp, grind =] theorem limitConeLift_symm_apply (s : Cone F) (x : s.pt) (j : J) :
    ((Shrink.linearEquiv R (sectionsSubmodule F)) ((limitConeLift F s).hom x)).val j =
      (s.π.app j).hom x :=
  congrArg (fun z : sectionsSubmodule F ↦ z.val j) ((Shrink.linearEquiv R _).apply_symm_apply _)

/-- `limitCone F` is a limit cone in `SemimoduleCat.{w} R`. -/
noncomputable def limitConeIsLimit : IsLimit (limitCone F) where
  lift := limitConeLift F
  fac s j := hom_ext <| DFunLike.ext _ _ fun x ↦ limitConeLift_symm_apply F s x j
  uniq s _ hm := hom_ext <| DFunLike.ext _ _ fun x ↦
    (Shrink.linearEquiv R (sectionsSubmodule F)).injective <| Subtype.ext <| funext fun j ↦
      (congrArg (fun k : s.pt ⟶ F.obj j ↦ k.hom x) (hm j)).trans
        (limitConeLift_symm_apply F s x j).symm

/-- The lift of `limitConeIsLimit F` is `limitConeLift F`. -/
@[simp, grind =] theorem limitConeIsLimit_lift (s : Cone F) :
    (limitConeIsLimit F).lift s = limitConeLift F s := rfl

/-- Any diagram in `SemimoduleCat.{w} R` with `w`-small sections has a limit. -/
instance instHasLimitOfSmallSections : HasLimit F := HasLimit.mk ⟨limitCone F, limitConeIsLimit F⟩

/-- Isomorphism between `(forget (SemimoduleCat R)).mapCone (limitCone F)` and the `Type` limit. -/
noncomputable def forgetMapConeLimitConeIso :
    (forget (SemimoduleCat.{w} R)).mapCone (limitCone F) ≅
      Types.Small.limitCone (F ⋙ forget (SemimoduleCat.{w} R)) :=
  Cone.ext (((Shrink.linearEquiv R (sectionsSubmodule F)).toEquiv.trans
    (sectionsEquiv F).symm).trans (equivShrink.{w} _)).toIso fun j ↦ by
      ext x
      change ((Shrink.linearEquiv R (sectionsSubmodule F)) x).val j =
        ((equivShrink.{w} (F ⋙ forget (SemimoduleCat.{w} R)).sections).symm
          (equivShrink.{w} _ ((sectionsEquiv F).symm ((Shrink.linearEquiv R _) x)))).val j
      rw [Equiv.symm_apply_apply]
      rfl

/-- Pointwise formula for the forward component of `forgetMapConeLimitConeIso F`. -/
theorem forgetMapConeLimitConeIso_hom_def (x : (limitCone F).pt) :
    (forgetMapConeLimitConeIso F).hom.hom x = equivShrink.{w} _
      ((sectionsEquiv F).symm ((Shrink.linearEquiv R (sectionsSubmodule F)) x)) := rfl

/-- `forget (SemimoduleCat.{w} R)` preserves the limit of any diagram with `w`-small sections. -/
instance instPreservesLimitForget : PreservesLimit F (forget (SemimoduleCat.{w} R)) :=
  preservesLimit_of_preserves_limit_cone (limitConeIsLimit F) (IsLimit.ofIsoLimit
    (Types.Small.limitConeIsLimit (F ⋙ forget _)) (forgetMapConeLimitConeIso F).symm)
end GivenSmallSections
/-- `SemimoduleCat.{w} R` has limits of every `w`-small shape `J`. -/
instance instHasLimitsOfShape [Small.{w} J] : HasLimitsOfShape J (SemimoduleCat.{w} R) :=
  ⟨fun _ ↦ inferInstance⟩

/-- `SemimoduleCat.{w} R` has all limits of size `{t, v}` whenever `UnivLE.{v, w}`. -/
instance instHasLimitsOfSize [UnivLE.{v, w}] : HasLimitsOfSize.{t, v} (SemimoduleCat.{w} R) :=
  ⟨fun _ ↦ inferInstance⟩

/-- `SemimoduleCat.{w} R` has all small limits. -/
instance instHasLimits : HasLimits (SemimoduleCat.{w} R) :=
  SemimoduleCat.instHasLimitsOfSize.{w, u, w, w}

/-- `forget (SemimoduleCat.{w} R)` preserves limits of every `w`-small shape `J`. -/
instance instPreservesLimitsOfShapeForget [Small.{w} J] :
    PreservesLimitsOfShape J (forget (SemimoduleCat.{w} R)) := ⟨inferInstance⟩

/-- `forget (SemimoduleCat.{w} R)` preserves all limits of size `{t, v}` when `UnivLE.{v, w}`. -/
instance instPreservesLimitsOfSizeForget [UnivLE.{v, w}] :
    PreservesLimitsOfSize.{t, v} (forget (SemimoduleCat.{w} R)) := ⟨inferInstance⟩

/-- `forget (SemimoduleCat.{w} R)` preserves all small limits. -/
instance instPreservesLimitsForget : PreservesLimits (forget (SemimoduleCat.{w} R)) :=
  SemimoduleCat.instPreservesLimitsOfSizeForget.{w, u, w, w}

/-- `forget (SemimoduleCat.{w} R)` reflects limits of arbitrary diagrams `F`. -/
instance instReflectsLimitForget : ReflectsLimit F (forget (SemimoduleCat.{w} R)) where
  reflects {c} hc := ⟨by
    have : Small.{w} (F ⋙ forget (SemimoduleCat.{w} R)).sections :=
      (Types.hasLimit_iff_small_sections _).mp (HasLimit.mk ⟨(forget _).mapCone c, hc⟩)
    have := reflectsLimit_of_reflectsIsomorphisms F (forget (SemimoduleCat.{w} R))
    exact isLimitOfReflects (forget (SemimoduleCat.{w} R)) hc⟩

/-- `forget (SemimoduleCat.{w} R)` reflects limits of every shape `J`. -/
instance instReflectsLimitsOfShapeForget :
    ReflectsLimitsOfShape J (forget (SemimoduleCat.{w} R)) := ⟨inferInstance⟩

/-- `forget (SemimoduleCat.{w} R)` reflects limits of every size `{t, v}`. -/
instance instReflectsLimitsOfSizeForget :
    ReflectsLimitsOfSize.{t, v} (forget (SemimoduleCat.{w} R)) := ⟨inferInstance⟩

/-- `forget (SemimoduleCat.{w} R)` reflects all small limits. -/
instance instReflectsLimitsForget : ReflectsLimits (forget (SemimoduleCat.{w} R)) :=
  SemimoduleCat.instReflectsLimitsOfSizeForget.{w, u, w, w}
end SmallLimits

section FreeAdjunction
variable (R : Type u) [Semiring R]
/-- Free `R`-semimodule functor `Type u ⥤ SemimoduleCat.{u} R` sending `X` to `X →₀ R`. -/
noncomputable def free : Type u ⥤ SemimoduleCat.{u} R where
  obj X := of R (X →₀ R)
  map {X Y} σ := ofHom (Finsupp.lmapDomain R R (σ : X → Y))
  map_id _ := hom_ext <| Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring Finsupp.mapDomain_single
  map_comp _ _ := hom_ext <| Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by simp

/-- Object action of `free R`. -/
theorem free_obj_def (X : Type u) : (free R).obj X = of R (X →₀ R) := rfl

/-- Morphism action of `free R`. -/
theorem free_map_def {X Y : Type u} (σ : X ⟶ Y) :
    (free R).map σ = ofHom (Finsupp.lmapDomain R R (σ : X → Y)) := rfl
variable {R} {X Y : Type u} {M : SemimoduleCat.{u} R}
/-- Standard basis generator `e_x = Finsupp.single x 1` in `(free R).obj X`. -/
noncomputable def freeMk (x : X) : (free R).obj X := Finsupp.single x 1

/-- Definitional unfolding of `freeMk x`. -/
theorem freeMk_def (x : X) : freeMk (R := R) x = Finsupp.single x 1 := rfl

/-- Action of `(free R).map σ` on a standard basis generator `freeMk x`. -/
@[simp, grind =] theorem free_map_freeMk (σ : X ⟶ Y) (x : X) :
    ((free R).map σ).hom (freeMk x) = freeMk (σ x) := Finsupp.mapDomain_single

/-- Two morphisms out of `(free R).obj X` are equal if they agree on all basis generators. -/
@[ext] theorem free_hom_ext {f g : (free R).obj X ⟶ M}
    (h : ∀ x : X, f.hom (freeMk x) = g.hom (freeMk x)) : f = g :=
  hom_ext (Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (h x))

/-- Linear extension `(free R).obj X ⟶ M` of `α : X ⟶ (forget (SemimoduleCat R)).obj M`. -/
noncomputable def freeDesc (α : X ⟶ (forget (SemimoduleCat.{u} R)).obj M) : (free R).obj X ⟶ M :=
  ofHom (Finsupp.linearCombination R (α : X → M))

/-- Definitional unfolding of `freeDesc α`. -/
theorem freeDesc_def (α : X ⟶ (forget (SemimoduleCat.{u} R)).obj M) :
    freeDesc α = ofHom (Finsupp.linearCombination R (α : X → M)) := rfl

/-- Evaluating `freeDesc α` on a basis generator `freeMk x` returns `α x`. -/
@[simp, grind =] theorem freeDesc_apply_freeMk (α : X ⟶ (forget (SemimoduleCat.{u} R)).obj M)
    (x : X) : (freeDesc α).hom (freeMk x) = α x := by
  change Finsupp.linearCombination R (α : X → M) (Finsupp.single x 1) = α x
  rw [Finsupp.linearCombination_single, one_smul]

/-- Natural hom-set equivalence `((free R).obj X ⟶ M) ≃ (X ⟶ (forget (SemimoduleCat R)).obj M)`. -/
noncomputable def freeHomEquiv :
    ((free R).obj X ⟶ M) ≃ (X ⟶ (forget (SemimoduleCat.{u} R)).obj M) where
  toFun f := TypeCat.ofHom fun x ↦ f.hom (freeMk x)
  invFun := freeDesc
  left_inv f := free_hom_ext (freeDesc_apply_freeMk (TypeCat.ofHom fun y ↦ f.hom (freeMk y)))
  right_inv α := ConcreteCategory.hom_ext _ _ (freeDesc_apply_freeMk α)

/-- Definitional unfolding of `freeHomEquiv f`. -/
theorem freeHomEquiv_def (f : (free R).obj X ⟶ M) :
    freeHomEquiv f = TypeCat.ofHom fun x ↦ f.hom (freeMk x) := rfl

/-- Forward evaluation of `freeHomEquiv f` at `x : X`. -/
@[simp, grind =] theorem freeHomEquiv_apply (f : (free R).obj X ⟶ M) (x : X) :
    freeHomEquiv f x = f.hom (freeMk x) := rfl

/-- Inverse of `freeHomEquiv` is `freeDesc`. -/
@[simp, grind =] theorem freeHomEquiv_symm_apply (α : X ⟶ (forget (SemimoduleCat.{u} R)).obj M) :
    freeHomEquiv.symm α = freeDesc α := rfl
variable (R)
/-- Free–forgetful adjunction `free R ⊣ forget (SemimoduleCat.{u} R)` for a semiring `R`. -/
noncomputable def adj : free R ⊣ forget (SemimoduleCat.{u} R) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦ freeHomEquiv
      homEquiv_naturality_left_symm := fun {_ _ _} σ α ↦ free_hom_ext fun x ↦ by
        change (freeDesc (σ ≫ α)).hom (freeMk x) = (freeDesc α).hom (((free R).map σ).hom _)
        rw [free_map_freeMk, freeDesc_apply_freeMk, freeDesc_apply_freeMk]
        rfl
      homEquiv_naturality_right := fun {_ _ _} _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }

/-- Hom-set bijection of `adj R` equals `freeHomEquiv`. -/
@[simp, grind =] theorem adj_homEquiv (X : Type u) (M : SemimoduleCat.{u} R) :
    (adj R).homEquiv X M = freeHomEquiv :=
  congrFun₂ (Adjunction.mkOfHomEquiv_homEquiv _) X M

/-- Evaluation of the unit of `adj R` at `x : X`. -/
@[simp, grind =] theorem adj_unit_app_apply (X : Type u) (x : X) :
    dsimp% (adj R).unit.app X x = freeMk x := by
  rw [← (adj R).homEquiv_id X, adj_homEquiv]
  rfl

/-- Evaluation of the counit of `adj R` on basis generators `freeMk x`. -/
@[simp, grind =] theorem adj_counit_app_apply_freeMk (M : SemimoduleCat.{u} R) (x : M) :
    dsimp% ((adj R).counit.app M).hom (freeMk x) = x := by
  rw [← (adj R).homEquiv_symm_id M, adj_homEquiv, freeHomEquiv_symm_apply, freeDesc_apply_freeMk]
  rfl

/-- `free R` is a left adjoint functor. -/
instance instIsLeftAdjointFree : (free R).IsLeftAdjoint := (adj R).isLeftAdjoint

/-- `forget (SemimoduleCat.{u} R)` is a right adjoint functor. -/
instance instIsRightAdjointForget : (forget (SemimoduleCat.{u} R)).IsRightAdjoint :=
  (adj R).isRightAdjoint

/-- Over a nontrivial semiring `R`, the free `R`-semimodule on any nonempty type is nontrivial. -/
theorem nontrivial_free_obj [Nontrivial R] [Nonempty X] : Nontrivial ((free R).obj X) := by
  rcases ‹Nonempty X› with ⟨x⟩
  refine ⟨⟨freeMk (R := R) x, 0, fun h ↦ one_ne_zero (α := R) ?_⟩⟩
  have hx : (Finsupp.single x (1 : R) : X →₀ R) x = (0 : X →₀ R) x :=
    congrArg (fun f : X →₀ R ↦ f x) h
  rwa [Finsupp.single_eq_same, FunLike.coe_zero, Pi.zero_apply] at hx
end FreeAdjunction

section ScalarChange
variable {R : Type u₁} {S : Type u₂} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
/-- Restriction of scalars along `φ : R →+* S`, sending `N` to `RestrictScalars R S N`. -/
def restrictScalars : SemimoduleCat.{v} S ⥤ SemimoduleCat.{v} R where
  obj N := let _ := RingHom.toAlgebra φ
    of R (RestrictScalars R S N)
  map {N₁ N₂} g := let _ := RingHom.toAlgebra φ
    ofHom (X := of R (RestrictScalars R S N₁)) (Y := of R (RestrictScalars R S N₂))
      { toFun := fun n ↦ (RestrictScalars.addEquiv R S N₂).symm
          (g.hom (RestrictScalars.addEquiv R S N₁ n))
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ (RestrictScalars.addEquiv R S N₂).injective <| by
          simp [RestrictScalars.addEquiv_map_smul] }

/-- Object action of `restrictScalars φ`. -/
theorem restrictScalars_obj_def (N : SemimoduleCat.{v} S) : (restrictScalars φ).obj N =
    (let _ := RingHom.toAlgebra φ
     of R (RestrictScalars R S N)) := rfl

/-- Additive equivalence identifying `(restrictScalars φ).obj N` with `N`. -/
def restrictScalarsAddEquiv (N : SemimoduleCat.{v} S) : (restrictScalars φ).obj N ≃+ N :=
  let _ := RingHom.toAlgebra φ
  RestrictScalars.addEquiv R S N

/-- Definitional unfolding of `restrictScalarsAddEquiv φ N`. -/
theorem restrictScalarsAddEquiv_def (N : SemimoduleCat.{v} S) : restrictScalarsAddEquiv φ N =
    (let _ := RingHom.toAlgebra φ
     RestrictScalars.addEquiv R S N) := rfl

/-- Scalar action of `r : R` on `(restrictScalars φ).obj N` corresponds to `φ r • -` on `N`. -/
@[simp, grind =] theorem restrictScalars_smul_def (N : SemimoduleCat.{v} S) (r : R)
    (n : (restrictScalars φ).obj N) :
    restrictScalarsAddEquiv φ N (r • n) = φ r • restrictScalarsAddEquiv φ N n := rfl

/-- Pointwise action of `(restrictScalars φ).map g` under `restrictScalarsAddEquiv`. -/
@[simp, grind =] theorem restrictScalars_map_apply {N₁ N₂ : SemimoduleCat.{v} S} (g : N₁ ⟶ N₂)
    (n : (restrictScalars φ).obj N₁) :
    restrictScalarsAddEquiv φ N₂ (((restrictScalars φ).map g).hom n) =
      g.hom (restrictScalarsAddEquiv φ N₁ n) := rfl
section FixedUniverse
/-- Extension of scalars along `φ : R →+* S`, sending `M` to `S ⊗[R] M` and `f` to `id_S ⊗[R] f`. -/
noncomputable def extendScalars : SemimoduleCat.{max u₂ v} R ⥤ SemimoduleCat.{max u₂ v} S where
  obj M := let _ := RingHom.toAlgebra φ
    of S (S ⊗[R] M)
  map {M₁ M₂} f := let _ := RingHom.toAlgebra φ
    ofHom (X := of S (S ⊗[R] M₁)) (Y := of S (S ⊗[R] M₂))
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) f.hom)
  map_id _ := let _ := RingHom.toAlgebra φ
    hom_ext (TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl)
  map_comp _ _ := let _ := RingHom.toAlgebra φ
    hom_ext (TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl)

/-- Object action of `extendScalars φ`. -/
theorem extendScalars_obj_def (M : SemimoduleCat.{max u₂ v} R) : (extendScalars φ).obj M =
    (let _ := RingHom.toAlgebra φ
     of S (S ⊗[R] M)) := rfl
section ExtendObj
variable (M : SemimoduleCat.{max u₂ v} R)
/-- Pure tensor `s ⊗ₜ m` as an element of `(extendScalars φ).obj M`. -/
noncomputable def extendScalarsTmul (s : S) (m : M) : (extendScalars φ).obj M :=
  let _ := RingHom.toAlgebra φ
  (s ⊗ₜ[R] m : S ⊗[R] M)

/-- Definitional unfolding of `extendScalarsTmul φ M s m`. -/
theorem extendScalarsTmul_def (s : S) (m : M) : extendScalarsTmul φ M s m =
    (let _ := RingHom.toAlgebra φ
     (s ⊗ₜ[R] m : S ⊗[R] M)) := rfl

/-- Right additivity of `extendScalarsTmul φ M`. -/
@[simp, grind =] theorem extendScalarsTmul_add (s : S) (m₁ m₂ : M) :
    extendScalarsTmul φ M s (m₁ + m₂) = extendScalarsTmul φ M s m₁ + extendScalarsTmul φ M s m₂ :=
  let _ := RingHom.toAlgebra φ
  TensorProduct.tmul_add s m₁ m₂

/-- Balancing of `R`-scalar multiplication across `extendScalarsTmul φ M`. -/
@[simp, grind =] theorem extendScalarsTmul_smul_right (s : S) (r : R) (m : M) :
    extendScalarsTmul φ M s (r • m) = extendScalarsTmul φ M (φ r * s) m := by
  let _ := RingHom.toAlgebra φ
  exact (TensorProduct.smul_tmul r s m).symm.trans (congrArg (· ⊗ₜ[R] m) (Algebra.smul_def r s))

/-- Left `S`-scalar multiplication on a pure tensor `extendScalarsTmul φ M t m`. -/
@[simp, grind =] theorem extendScalars_smul_tmul (s t : S) (m : M) :
    s • extendScalarsTmul φ M t m = extendScalarsTmul φ M (s * t) m :=
  let _ := RingHom.toAlgebra φ
  TensorProduct.smul_tmul' s t m
end ExtendObj
/-- Action of `(extendScalars φ).map f` on a pure tensor `extendScalarsTmul φ M₁ s m`. -/
@[simp, grind =] theorem extendScalars_map_tmul {M₁ M₂ : SemimoduleCat.{max u₂ v} R}
    (f : M₁ ⟶ M₂) (s : S) (m : M₁) : ((extendScalars φ).map f).hom (extendScalarsTmul φ M₁ s m) =
      extendScalarsTmul φ M₂ s (f.hom m) := rfl
section ExtendHom
variable {M : SemimoduleCat.{max u₂ v} R} {N : SemimoduleCat.{max u₂ v} S}
/-- Morphisms out of `(extendScalars φ).obj M` are determined by their values on `1 ⊗ₜ m`. -/
theorem extendScalars_hom_ext {f g : (extendScalars φ).obj M ⟶ N}
    (h : ∀ m : M, f.hom (extendScalarsTmul φ M 1 m) = g.hom (extendScalarsTmul φ M 1 m)) :
    f = g := by
  let _ := RingHom.toAlgebra φ
  let _ : Module R N := Module.compHom N φ
  let _ : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  refine hom_ext (TensorProduct.AlgebraTensorModule.ext fun s m ↦ ?_)
  change f.hom (extendScalarsTmul φ M s m) = g.hom (extendScalarsTmul φ M s m)
  rw [← mul_one s, ← extendScalars_smul_tmul, f.hom.map_smul, g.hom.map_smul, h m]

/-- Natural hom-set bijection `((extendScalars φ).obj M ⟶ N) ≃ (M ⟶ (restrictScalars φ).obj N)`. -/
noncomputable def extendRestrictHomEquiv :
    ((extendScalars φ).obj M ⟶ N) ≃ (M ⟶ (restrictScalars φ).obj N) where
  toFun f := ofHom (X := M) (Y := (restrictScalars φ).obj N)
    { toFun := fun m ↦ (restrictScalarsAddEquiv φ N).symm (f.hom (extendScalarsTmul φ M 1 m))
      map_add' := fun _ _ ↦ by rw [extendScalarsTmul_add, map_add, map_add]
      map_smul' := fun r m ↦ (restrictScalarsAddEquiv φ N).injective <| by
        change restrictScalarsAddEquiv φ N ((restrictScalarsAddEquiv φ N).symm _) =
          restrictScalarsAddEquiv φ N (r • (restrictScalarsAddEquiv φ N).symm _)
        rw [restrictScalars_smul_def, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
          extendScalarsTmul_smul_right, mul_one, ← f.hom.map_smul, extendScalars_smul_tmul,
          mul_one] }
  invFun g :=
    let _ := RingHom.toAlgebra φ
    let _ : Module R N := Module.compHom N φ
    let _ : IsScalarTower R S N := IsScalarTower.of_compHom R S N
    ofHom (X := of S (S ⊗[R] M)) (Y := N) <| TensorProduct.AlgebraTensorModule.lift
      { toFun := fun s ↦ { toFun := fun m ↦ s • restrictScalarsAddEquiv φ N (g.hom m)
                           map_add' := fun _ _ ↦ by rw [map_add, map_add, smul_add]
                           map_smul' := fun r m ↦ by
                             change s • restrictScalarsAddEquiv φ N (g.hom (r • m)) =
                               φ r • (s • restrictScalarsAddEquiv φ N (g.hom m))
                             rw [g.hom.map_smul, restrictScalars_smul_def, smul_comm] }
        map_add' := fun s₁ s₂ ↦ LinearMap.ext fun _ ↦ add_smul s₁ s₂ _
        map_smul' := fun s₁ s₂ ↦ LinearMap.ext fun _ ↦ mul_smul s₁ s₂ _ }
  left_inv f := extendScalars_hom_ext φ fun m ↦ by
    let _ := RingHom.toAlgebra φ
    let _ : Module R N := Module.compHom N φ
    let _ : IsScalarTower R S N := IsScalarTower.of_compHom R S N
    change TensorProduct.AlgebraTensorModule.lift _ (1 ⊗ₜ[R] m) = f.hom (extendScalarsTmul φ M 1 m)
    rw [TensorProduct.AlgebraTensorModule.lift_tmul]
    exact (congrArg ((1 : S) • ·) (AddEquiv.apply_symm_apply _ _)).trans (one_smul S _)
  right_inv g := hom_ext <| DFunLike.ext _ _ fun m ↦ (restrictScalarsAddEquiv φ N).injective <| by
    let _ := RingHom.toAlgebra φ
    let _ : Module R N := Module.compHom N φ
    let _ : IsScalarTower R S N := IsScalarTower.of_compHom R S N
    change restrictScalarsAddEquiv φ N ((restrictScalarsAddEquiv φ N).symm
      (TensorProduct.AlgebraTensorModule.lift _ (1 ⊗ₜ[R] m))) =
        restrictScalarsAddEquiv φ N (g.hom m)
    rw [AddEquiv.apply_symm_apply, TensorProduct.AlgebraTensorModule.lift_tmul]
    exact one_smul S _

/-- Definitional unfolding of `extendRestrictHomEquiv φ f`. -/
theorem extendRestrictHomEquiv_def (f : (extendScalars φ).obj M ⟶ N) (m : M) :
    (extendRestrictHomEquiv φ f).hom m =
      (restrictScalarsAddEquiv φ N).symm (f.hom (extendScalarsTmul φ M 1 m)) := rfl

/-- Evaluating `extendRestrictHomEquiv φ f` at `m : M` under `restrictScalarsAddEquiv`. -/
@[simp, grind =] theorem extendRestrictHomEquiv_apply (f : (extendScalars φ).obj M ⟶ N) (m : M) :
    restrictScalarsAddEquiv φ N ((extendRestrictHomEquiv φ f).hom m) =
      f.hom (extendScalarsTmul φ M 1 m) := AddEquiv.apply_symm_apply _ _

/-- Inverse of `extendRestrictHomEquiv φ` evaluated on a pure tensor `s ⊗ₜ m`. -/
@[simp, grind =] theorem extendRestrictHomEquiv_symm_tmul (g : M ⟶ (restrictScalars φ).obj N)
    (s : S) (m : M) : ((extendRestrictHomEquiv φ).symm g).hom (extendScalarsTmul φ M s m) =
      s • restrictScalarsAddEquiv φ N (g.hom m) :=
  let _ := RingHom.toAlgebra φ
  let _ : Module R N := Module.compHom N φ
  let _ : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  TensorProduct.AlgebraTensorModule.lift_tmul _ s m
end ExtendHom
/-- Left adjunction `extendScalars φ ⊣ restrictScalars φ` along `φ : R →+* S`. -/
noncomputable def extendScalarsRestrictScalarsAdj :
    extendScalars.{u₁, u₂, v} φ ⊣ restrictScalars.{u₁, u₂, max u₂ v} φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦ extendRestrictHomEquiv φ
      homEquiv_naturality_left_symm := fun {M₁ _ _} h g ↦ extendScalars_hom_ext φ fun m ↦ by
        change ((extendRestrictHomEquiv φ).symm (h ≫ g)).hom (extendScalarsTmul φ M₁ 1 m) =
          ((extendRestrictHomEquiv φ).symm g).hom
            (((extendScalars φ).map h).hom (extendScalarsTmul φ M₁ 1 m))
        simp
      homEquiv_naturality_right := fun {_ _ N₂} f k ↦ hom_ext <| DFunLike.ext _ _ fun m ↦
        (restrictScalarsAddEquiv φ N₂).injective <| by
          change restrictScalarsAddEquiv φ N₂ ((extendRestrictHomEquiv φ (f ≫ k)).hom m) =
            restrictScalarsAddEquiv φ N₂
              (((restrictScalars φ).map k).hom ((extendRestrictHomEquiv φ f).hom m))
          simp }

/-- Hom-set bijection of `extendScalarsRestrictScalarsAdj φ` equals `extendRestrictHomEquiv φ`. -/
@[simp, grind =] theorem extendScalarsRestrictScalarsAdj_homEquiv (M : SemimoduleCat.{max u₂ v} R)
    (N : SemimoduleCat.{max u₂ v} S) :
    (extendScalarsRestrictScalarsAdj φ).homEquiv M N = extendRestrictHomEquiv φ :=
  congrFun₂ (Adjunction.mkOfHomEquiv_homEquiv _) M N

/-- Action of the unit of `extendScalarsRestrictScalarsAdj φ` on `m : M`. -/
@[grind =] theorem extendScalarsRestrictScalarsAdj_unit_app_apply
    (M : SemimoduleCat.{max u₂ v} R) (m : M) :
    restrictScalarsAddEquiv φ ((extendScalars φ).obj M)
      (((extendScalarsRestrictScalarsAdj φ).unit.app M).hom m) = extendScalarsTmul φ M 1 m := by
  rw [← (extendScalarsRestrictScalarsAdj φ).homEquiv_id M,
    extendScalarsRestrictScalarsAdj_homEquiv, extendRestrictHomEquiv_apply]
  rfl

/-- Action of the counit of `extendScalarsRestrictScalarsAdj φ` on pure tensors `s ⊗ₜ n`. -/
@[grind =] theorem extendScalarsRestrictScalarsAdj_counit_app_tmul
    (N : SemimoduleCat.{max u₂ v} S) (s : S) (n : (restrictScalars φ).obj N) :
    ((extendScalarsRestrictScalarsAdj φ).counit.app N).hom
      (extendScalarsTmul φ ((restrictScalars φ).obj N) s n) =
      s • restrictScalarsAddEquiv φ N n := by
  rw [← (extendScalarsRestrictScalarsAdj φ).homEquiv_symm_id N,
    extendScalarsRestrictScalarsAdj_homEquiv, extendRestrictHomEquiv_symm_tmul]
  rfl

/-- `extendScalars φ` is a left adjoint functor. -/
instance instIsLeftAdjointExtendScalars : (extendScalars.{u₁, u₂, v} φ).IsLeftAdjoint :=
  (extendScalarsRestrictScalarsAdj φ).isLeftAdjoint

/-- `restrictScalars φ` is a right adjoint functor. -/
instance instIsRightAdjointRestrictScalars :
    (restrictScalars.{u₁, u₂, max u₂ v} φ).IsRightAdjoint :=
  (extendScalarsRestrictScalarsAdj φ).isRightAdjoint
end FixedUniverse
end ScalarChange

section CoextendHom
variable {R : Type u₁} {S : Type u₂} [CommSemiring R] [CommSemiring S]
/-- Bundled `R`-linear homomorphisms `Hom_R(S, M)` with `(s • α)(t) = α(s * t)`. -/
@[ext] structure CoextendHom (φ : R →+* S) (M : Type v) [AddCommMonoid M] [Module R M] where
  /-- The underlying `R`-linear map `(restrictScalars φ).obj (of S S) →ₗ[R] M`. -/
  toLinearMap : (restrictScalars φ).obj (of S S) →ₗ[R] M
variable {φ : R →+* S} {M : Type v} [AddCommMonoid M] [Module R M]
/-- Evaluate `α : CoextendHom φ M` at `s : S`. -/
def CoextendHom.eval (α : CoextendHom φ M) (s : S) : M :=
  α.toLinearMap ((restrictScalarsAddEquiv φ (of S S)).symm s)

/-- Definitional unfolding of `CoextendHom.eval α s`. -/
theorem CoextendHom.eval_def (α : CoextendHom φ M) (s : S) :
    α.eval s = α.toLinearMap ((restrictScalarsAddEquiv φ (of S S)).symm s) := rfl

/-- Elements of `CoextendHom φ M` are determined by their evaluations on all `s : S`. -/
theorem CoextendHom.ext_eval {α β : CoextendHom φ M} (h : ∀ s : S, α.eval s = β.eval s) : α = β :=
  CoextendHom.ext <| LinearMap.ext fun x ↦ by
    simpa [CoextendHom.eval_def] using h (restrictScalarsAddEquiv φ (of S S) x)

/-- Additivity of `CoextendHom.eval α` in its `S`-argument. -/
@[simp, grind =] theorem CoextendHom.eval_add_arg (α : CoextendHom φ M) (s t : S) :
    α.eval (s + t) = α.eval s + α.eval t := by simp [CoextendHom.eval_def]

/-- Evaluating `α : CoextendHom φ M` at `0 : S` yields `0`. -/
@[simp, grind =] theorem CoextendHom.eval_zero_arg (α : CoextendHom φ M) : α.eval 0 = 0 := by
  simp [CoextendHom.eval_def]

/-- `R`-linearity of `CoextendHom.eval α` with respect to multiplication by `φ r`. -/
@[simp, grind =] theorem CoextendHom.eval_map_mul (α : CoextendHom φ M) (r : R) (s : S) :
    α.eval (φ r * s) = r • α.eval s := by
  have hsmul : r • (restrictScalarsAddEquiv φ (of S S)).symm s =
      (restrictScalarsAddEquiv φ (of S S)).symm (φ r * s) :=
    (restrictScalarsAddEquiv φ (of S S)).injective <| by
      rw [restrictScalars_smul_def, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      rfl
  rw [CoextendHom.eval_def, CoextendHom.eval_def, ← hsmul, α.toLinearMap.map_smul]

/-- Build `CoextendHom φ M` from `f : S → M` preserving addition and `R`-scalars via `φ`. -/
def CoextendHom.ofFn (f : S → M) (hadd : ∀ s t : S, f (s + t) = f s + f t)
    (hsmul : ∀ (r : R) (s : S), f (φ r * s) = r • f s) : CoextendHom φ M :=
  ⟨{ toFun := fun x ↦ f (restrictScalarsAddEquiv φ (of S S) x)
     map_add' := fun x y ↦ (congrArg f (map_add _ x y)).trans (hadd _ _)
     map_smul' := fun r x ↦ by
       rw [restrictScalars_smul_def, RingHom.id_apply]
       exact hsmul r (restrictScalarsAddEquiv φ (of S S) x) }⟩

/-- Evaluating `CoextendHom.ofFn f hadd hsmul` at `s : S` recovers `f s`. -/
@[simp, grind =] theorem CoextendHom.eval_ofFn (f : S → M) (hadd : ∀ s t : S, f (s + t) = f s + f t)
    (hsmul : ∀ (r : R) (s : S), f (φ r * s) = r • f s) (s : S) :
    (CoextendHom.ofFn (φ := φ) f hadd hsmul).eval s = f s := by
  simp [CoextendHom.ofFn, CoextendHom.eval_def]

/-- Pointwise additive commutative monoid structure on `CoextendHom φ M`. -/
instance instAddCommMonoidCoextendHom : AddCommMonoid (CoextendHom φ M) :=
  { zero := ⟨0⟩, add := fun α β ↦ ⟨α.toLinearMap + β.toLinearMap⟩, nsmul :=
    fun n α ↦ ⟨n • α.toLinearMap⟩
    add_assoc := fun α β γ ↦ CoextendHom.ext (add_assoc α.toLinearMap β.toLinearMap γ.toLinearMap)
    zero_add := fun α ↦ CoextendHom.ext (zero_add α.toLinearMap), add_zero :=
      fun α ↦ CoextendHom.ext
      (add_zero α.toLinearMap), nsmul_zero := fun α ↦ CoextendHom.ext (zero_smul ℕ α.toLinearMap)
    nsmul_succ := fun n α ↦ CoextendHom.ext (succ_nsmul α.toLinearMap n)
    add_comm := fun α β ↦ CoextendHom.ext (add_comm α.toLinearMap β.toLinearMap) }

/-- Evaluating `0 : CoextendHom φ M` at `s : S` yields `0`. -/
@[simp, grind =] theorem CoextendHom.eval_zero (s : S) : (0 : CoextendHom φ M).eval s = 0 := rfl

/-- Evaluating `(α + β : CoextendHom φ M)` at `s : S` yields `α.eval s + β.eval s`. -/
@[simp, grind =] theorem CoextendHom.eval_add (α β : CoextendHom φ M) (s : S) :
    (α + β).eval s = α.eval s + β.eval s := rfl

/-- Left `S`-scalar action `(s • α)(t) = α(s * t)` on `CoextendHom φ M`. -/
instance instSMulCoextendHom : SMul S (CoextendHom φ M) :=
  ⟨fun s α ↦ CoextendHom.ofFn (fun t ↦ α.eval (s * t))
    (fun _ _ ↦ by rw [mul_add, CoextendHom.eval_add_arg])
    fun r t ↦ by rw [mul_left_comm s (φ r) t, CoextendHom.eval_map_mul]⟩

/-- Evaluating `s • α` at `t : S` yields `α.eval (s * t)`. -/
@[simp, grind =] theorem CoextendHom.eval_smul (s : S) (α : CoextendHom φ M) (t : S) :
    (s • α).eval t = α.eval (s * t) := CoextendHom.eval_ofFn _ _ _ t

/-- Left `S`-semimodule structure on `CoextendHom φ M` induced by `(s • α)(t) = α(s * t)`. -/
instance instModuleCoextendHom : Module S (CoextendHom φ M) :=
  { one_smul := fun _ ↦ CoextendHom.ext_eval fun _ ↦ by simp
    mul_smul := fun s₁ s₂ _ ↦ CoextendHom.ext_eval fun t ↦ by
      simp [mul_assoc, mul_left_comm s₂ s₁ t]
    smul_zero := fun _ ↦ CoextendHom.ext_eval fun _ ↦ by simp, zero_smul := fun _ ↦
      CoextendHom.ext_eval fun _ ↦ by simp, smul_add := fun _ _ _ ↦ CoextendHom.ext_eval fun _ ↦ by
      simp, add_smul := fun _ _ _ ↦ CoextendHom.ext_eval fun _ ↦ by simp [add_mul] }
end CoextendHom

section CoextendScalars
variable {R : Type u₁} {S : Type u₂} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
/-- Coextension of scalars along `φ : R →+* S`, sending `M` to `Hom_R(S, M)`. -/
def coextendScalars : SemimoduleCat.{max u₂ v} R ⥤ SemimoduleCat.{max u₂ v} S where
  obj M := of S (CoextendHom φ M)
  map {M₁ M₂} f := ofHom (X := of S (CoextendHom φ M₁)) (Y := of S (CoextendHom φ M₂))
    { toFun := fun α ↦ ⟨f.hom.comp α.toLinearMap⟩
      map_add' := fun α β ↦ CoextendHom.ext <| LinearMap.ext fun x ↦ map_add f.hom (α.toLinearMap x)
        (β.toLinearMap x)
      map_smul' := fun s α ↦ CoextendHom.ext_eval fun t ↦
        congrArg f.hom (CoextendHom.eval_smul s α t) |>.trans
          (CoextendHom.eval_smul s (⟨f.hom.comp α.toLinearMap⟩ : CoextendHom φ _) t).symm }
  map_id _ := hom_ext <| LinearMap.ext fun _ ↦ CoextendHom.ext rfl
  map_comp _ _ := hom_ext <| LinearMap.ext fun _ ↦ CoextendHom.ext rfl

/-- Object action of `coextendScalars φ`. -/
theorem coextendScalars_obj_def (M : SemimoduleCat.{max u₂ v} R) :
    (coextendScalars φ).obj M = of S (CoextendHom φ M) := rfl
section CoextendObj
variable (M : SemimoduleCat.{max u₂ v} R)
/-- Evaluate `α : (coextendScalars φ).obj M` at `s : S`. -/
def coextendScalarsEval (α : (coextendScalars φ).obj M) (s : S) : M :=
  CoextendHom.eval (φ := φ) α s

/-- Definitional unfolding of `coextendScalarsEval φ M α s`. -/
theorem coextendScalarsEval_def (α : (coextendScalars φ).obj M) (s : S) :
    coextendScalarsEval φ M α s = CoextendHom.eval (φ := φ) α s := rfl

/-- Additivity of `coextendScalarsEval φ M` in the homomorphism argument. -/
@[simp, grind =] theorem coextendScalarsEval_add (α β : (coextendScalars φ).obj M) (s : S) :
    coextendScalarsEval φ M (α + β) s =
      coextendScalarsEval φ M α s + coextendScalarsEval φ M β s := rfl

/-- `S`-scalar multiplication law for `coextendScalarsEval φ M`. -/
@[simp, grind =] theorem coextendScalarsEval_smul (s : S) (α : (coextendScalars φ).obj M) (t : S) :
    coextendScalarsEval φ M (s • α) t = coextendScalarsEval φ M α (s * t) :=
  CoextendHom.eval_smul s α t

/-- `R`-linearity of `coextendScalarsEval φ M α` under multiplication by `φ r`. -/
@[simp, grind =] theorem coextendScalarsEval_map_mul (α : (coextendScalars φ).obj M) (r : R)
    (s : S) : coextendScalarsEval φ M α (φ r * s) = r • coextendScalarsEval φ M α s :=
  CoextendHom.eval_map_mul α r s
end CoextendObj
/-- Evaluation of `(coextendScalars φ).map f` at `s : S`. -/
@[simp, grind =] theorem coextendScalars_map_eval {M₁ M₂ : SemimoduleCat.{max u₂ v} R}
    (f : M₁ ⟶ M₂) (α : (coextendScalars φ).obj M₁) (s : S) :
    coextendScalarsEval φ M₂ (((coextendScalars φ).map f).hom α) s =
      f.hom (coextendScalarsEval φ M₁ α s) := rfl

/-- Elements of `(coextendScalars φ).obj M` are determined by their evaluations on `S`. -/
theorem coextendScalars_elem_ext {M : SemimoduleCat.{max u₂ v} R}
    {α β : (coextendScalars φ).obj M}
    (h : ∀ s : S, coextendScalarsEval φ M α s = coextendScalarsEval φ M β s) : α = β :=
  CoextendHom.ext_eval h
section CoextendHomEquiv
variable {N : SemimoduleCat.{max u₂ v} S} {M : SemimoduleCat.{max u₂ v} R}
/-- Forward map `((restrictScalars φ).obj N ⟶ M) → (N ⟶ (coextendScalars φ).obj M)`. -/
def restrictCoextendToFun (g : (restrictScalars φ).obj N ⟶ M) : N ⟶ (coextendScalars φ).obj M :=
  ofHom (X := N) (Y := (coextendScalars φ).obj M)
    { toFun := fun n ↦ (CoextendHom.ofFn (φ := φ)
        (fun s ↦ g.hom ((restrictScalarsAddEquiv φ N).symm (s • n)))
        (fun _ _ ↦ by rw [add_smul, map_add, map_add])
        (fun r s ↦ by
          have hr : (restrictScalarsAddEquiv φ N).symm ((φ r * s) • n) =
              r • (restrictScalarsAddEquiv φ N).symm (s • n) :=
            (restrictScalarsAddEquiv φ N).injective <| by simp [mul_smul]
          rw [hr, g.hom.map_smul]) : (coextendScalars φ).obj M)
      map_add' := fun _ _ ↦ coextendScalars_elem_ext φ fun s ↦ by
        change (CoextendHom.ofFn _ _ _).eval s =
          ((CoextendHom.ofFn _ _ _ : CoextendHom φ M) + _).eval s
        simp [smul_add]
      map_smul' := fun s₀ n ↦ coextendScalars_elem_ext φ fun t ↦ by
        change (CoextendHom.ofFn _ _ _).eval t =
          (s₀ • (CoextendHom.ofFn _ _ _ : CoextendHom φ M)).eval t
        simp [← mul_smul, mul_comm t s₀] }

/-- Evaluation formula for `restrictCoextendToFun φ g` at `n : N` and `s : S`. -/
@[simp, grind =] theorem restrictCoextendToFun_eval (g : (restrictScalars φ).obj N ⟶ M) (n : N)
    (s : S) : coextendScalarsEval φ M ((restrictCoextendToFun φ g).hom n) s =
      g.hom ((restrictScalarsAddEquiv φ N).symm (s • n)) := CoextendHom.eval_ofFn _ _ _ s

/-- Inverse map `(N ⟶ (coextendScalars φ).obj M) → ((restrictScalars φ).obj N ⟶ M)`. -/
def restrictCoextendInvFun (Ψ : N ⟶ (coextendScalars φ).obj M) : (restrictScalars φ).obj N ⟶ M :=
  ofHom (X := (restrictScalars φ).obj N) (Y := M)
    { toFun := fun n ↦ coextendScalarsEval φ M (Ψ.hom (restrictScalarsAddEquiv φ N n)) 1
      map_add' := fun _ _ ↦ by rw [map_add, map_add, coextendScalarsEval_add]
      map_smul' := fun r n ↦ by
        change coextendScalarsEval φ M (Ψ.hom (restrictScalarsAddEquiv φ N (r • n))) 1 =
          r • coextendScalarsEval φ M (Ψ.hom (restrictScalarsAddEquiv φ N n)) 1
        rw [restrictScalars_smul_def, Ψ.hom.map_smul, coextendScalarsEval_smul,
          mul_one, ← mul_one (φ r), coextendScalarsEval_map_mul] }

/-- Pointwise evaluation of `restrictCoextendInvFun φ Ψ`. -/
@[simp, grind =] theorem restrictCoextendInvFun_apply (Ψ : N ⟶ (coextendScalars φ).obj M)
    (n : (restrictScalars φ).obj N) : (restrictCoextendInvFun φ Ψ).hom n =
      coextendScalarsEval φ M (Ψ.hom (restrictScalarsAddEquiv φ N n)) 1 := rfl

/-- Hom-set bijection `((restrictScalars φ).obj N ⟶ M) ≃ (N ⟶ (coextendScalars φ).obj M)`. -/
def restrictCoextendHomEquiv :
    ((restrictScalars φ).obj N ⟶ M) ≃ (N ⟶ (coextendScalars φ).obj M) where
  toFun := restrictCoextendToFun φ
  invFun := restrictCoextendInvFun φ
  left_inv g := hom_ext <| DFunLike.ext _ _ fun n ↦ by
    rw [restrictCoextendInvFun_apply, restrictCoextendToFun_eval, one_smul,
      AddEquiv.symm_apply_apply]
  right_inv Ψ := hom_ext <| DFunLike.ext _ _ fun n ↦ coextendScalars_elem_ext φ fun s ↦ by
    rw [restrictCoextendToFun_eval, restrictCoextendInvFun_apply, AddEquiv.apply_symm_apply,
      Ψ.hom.map_smul, coextendScalarsEval_smul, mul_one]

/-- Definitional unfolding of `restrictCoextendHomEquiv φ g`. -/
theorem restrictCoextendHomEquiv_def (g : (restrictScalars φ).obj N ⟶ M) :
    restrictCoextendHomEquiv φ g = restrictCoextendToFun φ g := rfl

/-- Forward evaluation of `restrictCoextendHomEquiv φ g` at `n : N` and `s : S`. -/
@[simp, grind =] theorem restrictCoextendHomEquiv_eval (g : (restrictScalars φ).obj N ⟶ M) (n : N)
    (s : S) : coextendScalarsEval φ M ((restrictCoextendHomEquiv φ g).hom n) s =
      g.hom ((restrictScalarsAddEquiv φ N).symm (s • n)) := restrictCoextendToFun_eval φ g n s

/-- Inverse evaluation of `(restrictCoextendHomEquiv φ).symm Ψ`. -/
@[simp, grind =] theorem restrictCoextendHomEquiv_symm_apply (Ψ : N ⟶ (coextendScalars φ).obj M)
    (n : (restrictScalars φ).obj N) : ((restrictCoextendHomEquiv φ).symm Ψ).hom n =
      coextendScalarsEval φ M (Ψ.hom (restrictScalarsAddEquiv φ N n)) 1 := rfl
end CoextendHomEquiv
/-- Right adjunction `restrictScalars φ ⊣ coextendScalars φ` along `φ : R →+* S`. -/
def restrictScalarsCoextendScalarsAdj :
    restrictScalars.{u₁, u₂, max u₂ v} φ ⊣ coextendScalars.{u₁, u₂, v} φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦ restrictCoextendHomEquiv φ
      homEquiv_naturality_left_symm := fun {_ _ _} k Ψ ↦ hom_ext <| DFunLike.ext _ _ fun n ↦ by
        change ((restrictCoextendHomEquiv φ).symm (k ≫ Ψ)).hom n =
          ((restrictCoextendHomEquiv φ).symm Ψ).hom (((restrictScalars φ).map k).hom n)
        simp
      homEquiv_naturality_right := fun {_ _ _} g f ↦ hom_ext <| DFunLike.ext _ _ fun n ↦
        coextendScalars_elem_ext φ fun s ↦ by
          change coextendScalarsEval φ _ ((restrictCoextendHomEquiv φ (g ≫ f)).hom n) s =
            coextendScalarsEval φ _
              (((coextendScalars φ).map f).hom ((restrictCoextendHomEquiv φ g).hom n)) s
          simp }

/-- Hom-set bijection of `restrictScalarsCoextendScalarsAdj φ` is `restrictCoextendHomEquiv φ`. -/
@[simp, grind =] theorem restrictScalarsCoextendScalarsAdj_homEquiv
    (N : SemimoduleCat.{max u₂ v} S) (M : SemimoduleCat.{max u₂ v} R) :
    (restrictScalarsCoextendScalarsAdj φ).homEquiv N M = restrictCoextendHomEquiv φ :=
  congrFun₂ (Adjunction.mkOfHomEquiv_homEquiv _) N M

/-- Evaluation of the unit of `restrictScalarsCoextendScalarsAdj φ` at `n : N` and `s : S`. -/
@[grind =] theorem restrictScalarsCoextendScalarsAdj_unit_app_eval
    (N : SemimoduleCat.{max u₂ v} S) (n : N) (s : S) :
    coextendScalarsEval φ ((restrictScalars φ).obj N)
      (restrictScalarsAddEquiv φ ((coextendScalars φ).obj ((restrictScalars φ).obj N))
        (((restrictScalarsCoextendScalarsAdj φ).unit.app N).hom n)) s =
      (restrictScalarsAddEquiv φ N).symm (s • n) := by
  rw [← (restrictScalarsCoextendScalarsAdj φ).homEquiv_id N,
    restrictScalarsCoextendScalarsAdj_homEquiv]
  exact restrictCoextendHomEquiv_eval φ (𝟙 ((restrictScalars φ).obj N)) n s

/-- Evaluation of the counit of `restrictScalarsCoextendScalarsAdj φ` at `α`. -/
@[grind =] theorem restrictScalarsCoextendScalarsAdj_counit_app_apply
    (M : SemimoduleCat.{max u₂ v} R) (α : (restrictScalars φ).obj ((coextendScalars φ).obj M)) :
    ((restrictScalarsCoextendScalarsAdj φ).counit.app M).hom α =
      coextendScalarsEval φ M (restrictScalarsAddEquiv φ ((coextendScalars φ).obj M) α) 1 := by
  rw [← (restrictScalarsCoextendScalarsAdj φ).homEquiv_symm_id M,
    restrictScalarsCoextendScalarsAdj_homEquiv, restrictCoextendHomEquiv_symm_apply]
  rfl

/-- `restrictScalars φ` is a left adjoint functor. -/
instance instIsLeftAdjointRestrictScalars : (restrictScalars.{u₁, u₂, max u₂ v} φ).IsLeftAdjoint :=
  (restrictScalarsCoextendScalarsAdj φ).isLeftAdjoint

/-- `coextendScalars φ` is a right adjoint functor. -/
instance instIsRightAdjointCoextendScalars : (coextendScalars.{u₁, u₂, v} φ).IsRightAdjoint :=
  (restrictScalarsCoextendScalarsAdj φ).isRightAdjoint
end CoextendScalars

section NonBalanced
/-- Universe-lifted `ℕ`-linear inclusion `ULift.{u} ℕ ⟶ ULift.{u} ℤ` in `SemimoduleCat.{u} ℕ`. -/
def uliftNatToInt : of ℕ (ULift.{u} ℕ) ⟶ of ℕ (ULift.{u} ℤ) :=
  ofHom ({ toFun := fun n ↦ ⟨(n.down : ℤ)⟩, map_zero' := rfl
           map_add' := fun a b ↦ ULift.ext (Int.natCast_add a.down b.down) } :
    AddMonoidHom (ULift.{u} ℕ) (ULift.{u} ℤ)).toNatLinearMap

/-- Definitional unfolding of `SemimoduleCat.uliftNatToInt`. -/
theorem uliftNatToInt_def (n : ULift.{u} ℕ) : uliftNatToInt.{u}.hom n = ⟨(n.down : ℤ)⟩ := rfl

/-- Evaluating `SemimoduleCat.uliftNatToInt` on `⟨n⟩` yields `⟨(n : ℤ)⟩`. -/
@[simp, grind =] theorem uliftNatToInt_apply (n : ℕ) : uliftNatToInt.{u}.hom ⟨n⟩ = ⟨(n : ℤ)⟩ := rfl

/-- Canonical `ℕ`-linear inclusion `ℕ ⟶ ℤ` in `SemimoduleCat.{0} ℕ`. -/
def natToInt : of ℕ ℕ ⟶ of ℕ ℤ := ofHom Int.ofNatHom.toNatLinearMap

/-- Definitional unfolding of `SemimoduleCat.natToInt`. -/
theorem natToInt_def : natToInt = ofHom Int.ofNatHom.toNatLinearMap := rfl

/-- Evaluating `SemimoduleCat.natToInt` on `n : ℕ` yields `(n : ℤ)`. -/
@[simp, grind =] theorem natToInt_apply (n : ℕ) : natToInt.hom n = (n : ℤ) := rfl

/-- `uliftNatToInt` is a monomorphism in `SemimoduleCat.{u} ℕ`. -/
theorem mono_uliftNatToInt : Mono uliftNatToInt.{u} :=
  (mono_iff_injective uliftNatToInt.{u}).mpr fun _ _ hab ↦
    ULift.ext (Int.ofNat.inj (congrArg ULift.down hab))

/-- `uliftNatToInt` is an epimorphism in `SemimoduleCat.{u} ℕ`. -/
theorem epi_uliftNatToInt : Epi uliftNatToInt.{u} :=
  ⟨fun g h hgh ↦ hom_ext <| DFunLike.ext g.hom h.hom <|
    addMonoidHom_uliftInt_eq_of_nat g.hom.toAddMonoidHom h.hom.toAddMonoidHom fun n ↦
      congrArg (fun k : of ℕ (ULift.{u} ℕ) ⟶ _ ↦ k.hom ⟨n⟩) hgh⟩

/-- The underlying map of `uliftNatToInt` is not surjective (`⟨-1⟩` is not in its image). -/
theorem not_surjective_uliftNatToInt : ¬ Function.Surjective uliftNatToInt.{u}.hom := fun hsurj ↦
  let ⟨⟨_⟩, hn⟩ := hsurj ⟨-1⟩
  absurd (congrArg ULift.down hn) (by grind)

/-- `uliftNatToInt` is not an isomorphism in `SemimoduleCat.{u} ℕ`. -/
theorem not_isIso_uliftNatToInt : ¬ IsIso uliftNatToInt.{u} := fun hiso ↦
  not_surjective_uliftNatToInt.{u} ((isIso_iff_bijective uliftNatToInt.{u}).mp hiso).2

/-- `natToInt : of ℕ ℕ ⟶ of ℕ ℤ` is a monomorphism in `SemimoduleCat.{0} ℕ`. -/
theorem mono_natToInt : Mono natToInt :=
  (mono_iff_injective natToInt).mpr fun _ _ h ↦ Int.ofNat.inj h

/-- `natToInt : of ℕ ℕ ⟶ of ℕ ℤ` is an epimorphism in `SemimoduleCat.{0} ℕ`. -/
theorem epi_natToInt : Epi natToInt :=
  let up : ULift.{0} ℤ →+ ℤ := { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  ⟨fun g h hgh ↦ hom_ext <| DFunLike.ext g.hom h.hom fun z ↦
    addMonoidHom_uliftInt_eq_of_nat (g.hom.toAddMonoidHom.comp up) (h.hom.toAddMonoidHom.comp up)
      (fun n ↦ congrArg (fun k : of ℕ ℕ ⟶ _ ↦ k.hom n) hgh) ⟨z⟩⟩

/-- The underlying map of `natToInt` is not surjective (`-1` is not in its image). -/
theorem not_surjective_natToInt : ¬ Function.Surjective natToInt.hom := fun h ↦
  absurd (Classical.choose_spec (h (-1))) (by grind)

/-- `natToInt : of ℕ ℕ ⟶ of ℕ ℤ` is not an isomorphism in `SemimoduleCat.{0} ℕ`. -/
theorem not_isIso_natToInt : ¬ IsIso natToInt := fun hiso ↦
  not_surjective_natToInt ((isIso_iff_bijective natToInt).mp hiso).2

/-- Active witness of a monic and epic non-isomorphism between nontrivial `ℕ`-semimodules. -/
theorem exists_mono_epi_not_isIso_nat : ∃ (M N : SemimoduleCat.{u} ℕ) (f : M ⟶ N),
    Nontrivial M ∧ Nontrivial N ∧ Mono f ∧ Epi f ∧ ¬ IsIso f :=
  ⟨of ℕ (ULift.{u} ℕ), of ℕ (ULift.{u} ℤ), uliftNatToInt.{u},
    ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ Nat.zero_ne_one (congrArg ULift.down h)⟩⟩,
    ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg ULift.down h)⟩⟩,
    mono_uliftNatToInt.{u}, epi_uliftNatToInt.{u}, not_isIso_uliftNatToInt.{u}⟩

/-- For every universe `u`, `SemimoduleCat.{u} ℕ` is not balanced. -/
theorem not_balanced_nat : ¬ Balanced (SemimoduleCat.{u} ℕ) := fun _ ↦
  let _ := mono_uliftNatToInt.{u}
  let _ := epi_uliftNatToInt.{u}
  not_isIso_uliftNatToInt.{u} (Balanced.isIso_of_mono_of_epi uliftNatToInt.{u})
end NonBalanced

end SemimoduleCat

namespace AddCommMonCat
/-- Universe-lifted additive inclusion `ULift.{u} ℕ ⟶ ULift.{u} ℤ` in `AddCommMonCat.{u}`. -/
def uliftNatToInt : of (ULift.{u} ℕ) ⟶ of (ULift.{u} ℤ) :=
  ofHom { toFun := fun n ↦ ⟨(n.down : ℤ)⟩, map_zero' := rfl
          map_add' := fun a b ↦ ULift.ext (Int.natCast_add a.down b.down) }

/-- Definitional unfolding of `AddCommMonCat.uliftNatToInt`. -/
theorem uliftNatToInt_def (n : ULift.{u} ℕ) : uliftNatToInt.{u}.hom n = ⟨(n.down : ℤ)⟩ := rfl

/-- Evaluating `AddCommMonCat.uliftNatToInt` on `⟨n⟩` yields `⟨(n : ℤ)⟩`. -/
@[simp, grind =] theorem uliftNatToInt_apply (n : ℕ) : uliftNatToInt.{u}.hom ⟨n⟩ = ⟨(n : ℤ)⟩ := rfl

/-- Canonical additive inclusion `ℕ ⟶ ℤ` in `AddCommMonCat.{0}`. -/
def natToInt : of ℕ ⟶ of ℤ := ofHom Int.ofNatHom

/-- Definitional unfolding of `AddCommMonCat.natToInt`. -/
theorem natToInt_def : natToInt = ofHom Int.ofNatHom := rfl

/-- Evaluating `AddCommMonCat.natToInt` on `n : ℕ` yields `(n : ℤ)`. -/
@[simp, grind =] theorem natToInt_apply (n : ℕ) : natToInt.hom n = (n : ℤ) := rfl

/-- `AddCommMonCat.uliftNatToInt` is a monomorphism in `AddCommMonCat.{u}`. -/
theorem mono_uliftNatToInt : Mono uliftNatToInt.{u} :=
  ConcreteCategory.mono_of_injective uliftNatToInt.{u} fun _ _ hab ↦
    ULift.ext (Int.ofNat.inj (congrArg ULift.down hab))

/-- `AddCommMonCat.uliftNatToInt` is an epimorphism in `AddCommMonCat.{u}`. -/
theorem epi_uliftNatToInt : Epi uliftNatToInt.{u} :=
  ⟨fun g h hgh ↦ hom_ext <| AddMonoidHom.ext <|
    addMonoidHom_uliftInt_eq_of_nat g.hom h.hom fun n ↦
      congrArg (fun k : of (ULift.{u} ℕ) ⟶ _ ↦ k.hom ⟨n⟩) hgh⟩

/-- The underlying map of `AddCommMonCat.uliftNatToInt` is not surjective. -/
theorem not_surjective_uliftNatToInt : ¬ Function.Surjective uliftNatToInt.{u}.hom := fun hsurj ↦
  let ⟨⟨_⟩, hn⟩ := hsurj ⟨-1⟩
  absurd (congrArg ULift.down hn) (by grind)

/-- `AddCommMonCat.uliftNatToInt` is not an isomorphism in `AddCommMonCat.{u}`. -/
theorem not_isIso_uliftNatToInt : ¬ IsIso uliftNatToInt.{u} := fun hiso ↦
  not_surjective_uliftNatToInt.{u}
    ((ConcreteCategory.isIso_iff_bijective uliftNatToInt.{u}).mp hiso).2

/-- `AddCommMonCat.natToInt` is a monomorphism in `AddCommMonCat.{0}`. -/
theorem mono_natToInt : Mono natToInt :=
  ConcreteCategory.mono_of_injective natToInt fun _ _ h ↦ Int.ofNat.inj h

/-- `AddCommMonCat.natToInt` is an epimorphism in `AddCommMonCat.{0}`. -/
theorem epi_natToInt : Epi natToInt :=
  let up : ULift.{0} ℤ →+ ℤ := { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  ⟨fun g h hgh ↦ hom_ext <| AddMonoidHom.ext fun z ↦
    addMonoidHom_uliftInt_eq_of_nat (g.hom.comp up) (h.hom.comp up)
      (fun n ↦ congrArg (fun k : of ℕ ⟶ _ ↦ k.hom n) hgh) ⟨z⟩⟩

/-- The underlying map of `AddCommMonCat.natToInt` is not surjective. -/
theorem not_surjective_natToInt : ¬ Function.Surjective natToInt.hom := fun h ↦
  absurd (Classical.choose_spec (h (-1))) (by grind)

/-- `AddCommMonCat.natToInt` is not an isomorphism in `AddCommMonCat.{0}`. -/
theorem not_isIso_natToInt : ¬ IsIso natToInt := fun hiso ↦
  not_surjective_natToInt ((ConcreteCategory.isIso_iff_bijective natToInt).mp hiso).2

/-- For every universe `u`, `AddCommMonCat.{u}` is not balanced. -/
theorem not_balanced : ¬ Balanced AddCommMonCat.{u} := fun _ ↦
  let _ := mono_uliftNatToInt.{u}
  let _ := epi_uliftNatToInt.{u}
  not_isIso_uliftNatToInt.{u} (Balanced.isIso_of_mono_of_epi uliftNatToInt.{u})
end AddCommMonCat
