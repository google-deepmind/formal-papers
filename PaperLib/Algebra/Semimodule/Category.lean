/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Category.SemimoduleCat
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Category.MonCat.FilteredColimits
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Presentable.Finite

import Mathlib.CategoryTheory.Presentable.Limits

/-!
# Colimits, Compact Objects, and Monoidal Closed Structure in `SemimoduleCat`

Reusable categorical, congruence-presentation, compactness, and closed symmetric monoidal
infrastructure for `SemimoduleCat R` over a semiring `R`.

## Main declarations

- `ModuleCon.moduleConGen`, `ModuleCon.mkLinearMap`, `ModuleCon.lift`,
  `ModuleCon.moduleConGenLift`, `ModuleCon.moduleConGenLiftEquiv`: generated congruences.
- `SemimoduleCat.coequalizerCofork`, `SemimoduleCat.coequalizerIsCoequalizer`,
  `SemimoduleCat.instHasCoequalizers`, `SemimoduleCat.coproductCofan`,
  `SemimoduleCat.coproductIsCoproduct`, `SemimoduleCat.instHasCoproducts`,
  `SemimoduleCat.instHasColimitsOfSize`, `SemimoduleCat.instHasColimits`: colimits in
  `SemimoduleCat R`.
- `SemimoduleCat.FilteredColimits.colimit`, `SemimoduleCat.FilteredColimits.colimitCoconeIsColimit`,
  `SemimoduleCat.instPreservesFilteredColimitsForget₂AddCommMon`,
  `SemimoduleCat.instPreservesFilteredColimitsForget`: filtered colimits and forgetful preservation.
- `Module.IsFinitelyPresented`, `Module.IsFinitelyPresented.iff_exists_coequalizer`,
  `Module.isFinitelyPresented_iff_finitePresentation`,
  `SemimoduleCat.isFinitelyPresented_iff_isFinitelyPresentable`,
  `SemimoduleCat.finite_iff_preservesFilteredColimits_mono`: finite presentation and compactness.
- `SemimoduleCat.internalHom`, `SemimoduleCat.monoidalClosedHomEquiv`,
  `SemimoduleCat.instMonoidalClosed`: closed symmetric monoidal structure on `SemimoduleCat.{u} R`.

## References

* James Borger, Jaiung Jun, *Facets of module theory over semirings*, arXiv:2405.18645 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory Limits Opposite
open CategoryTheory.IsFiltered renaming max → max'

universe t u v w

/-! ### Generated Semimodule Congruences -/

namespace ModuleCon

section Semiring
variable {R : Type u} [Semiring R] {M : Type v} [AddCommMonoid M] [Module R M]
  {N : Type w} [AddCommMonoid N] [Module R N]
/-- Function-like coercion from `ModuleCon R M` to binary relations `M → M → Prop`. -/
instance instFunLike : FunLike (ModuleCon R M) M (M → Prop) where
  coe c := c.r
  coe_injective c d h := by
    cases c with | mk ac _ =>
    cases d with | mk ad _ =>
    have hac : ac = ad := DFunLike.coe_injective h; subst hac; rfl

theorem rel_eq_coe (c : ModuleCon R M) : c.r = c := rfl

@[simp] theorem coe_toAddCon (c : ModuleCon R M) : (c.toAddCon : M → M → Prop) = c := rfl

@[grind =] theorem toAddCon_apply (c : ModuleCon R M) (x y : M) : c.toAddCon x y ↔ c x y :=
  Iff.rfl

/-- Two semimodule congruences are equal iff they relate the same pairs of elements. -/
@[ext] theorem ext {c d : ModuleCon R M} (h : ∀ x y, c x y ↔ d x y) : c = d :=
  DFunLike.coe_injective <| funext fun x ↦ funext fun y ↦ propext (h x y)

/-- Inclusion order on `ModuleCon R M`. -/
instance instPartialOrder : PartialOrder (ModuleCon R M) where
  le c d := ∀ ⦃x y⦄, c x y → d x y
  le_refl _ _ _ := id
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨@h₁ _ _, @h₂ _ _⟩

theorem le_def {c d : ModuleCon R M} : c ≤ d ↔ ∀ ⦃x y⦄, c x y → d x y := Iff.rfl

variable (R) in
/-- The smallest `ModuleCon R M` containing a binary relation `r : M → M → Prop`. -/
def moduleConGen (r : M → M → Prop) : ModuleCon R M :=
  SMulCon.addConGen' (fun x y ↦ ∃ (s : R) (a b : M), r a b ∧ x = s • a ∧ y = s • b)
    fun t _ _ ⟨s, a, b, hr, hx, hy⟩ ↦
      ⟨t * s, a, b, hr, hx ▸ (mul_smul t s a).symm, hy ▸ (mul_smul t s b).symm⟩

variable (R) in
/-- Definitional unfolding of `ModuleCon.moduleConGen`. -/
theorem moduleConGen_def (r : M → M → Prop) :
    moduleConGen R r =
      SMulCon.addConGen' (fun x y ↦ ∃ (s : R) (a b : M), r a b ∧ x = s • a ∧ y = s • b)
        (fun t _ _ ⟨s, a, b, hr, hx, hy⟩ ↦
          ⟨t * s, a, b, hr, hx ▸ (mul_smul t s a).symm, hy ▸ (mul_smul t s b).symm⟩) := rfl

/-- Any pair satisfying `r` is related by `moduleConGen R r`. -/
theorem le_moduleConGen {r : M → M → Prop} {a b : M} (h : r a b) : moduleConGen R r a b :=
  AddConGen.Rel.of _ _ ⟨1, a, b, h, (one_smul R a).symm, (one_smul R b).symm⟩

/-- Galois-insertion law for `moduleConGen R r`. -/
@[simp, grind =] theorem moduleConGen_le {r : M → M → Prop} {c : ModuleCon R M} :
    moduleConGen R r ≤ c ↔ ∀ a b, r a b → c a b :=
  ⟨fun h _ _ hab ↦ h (le_moduleConGen hab), fun h _ _ hxy ↦
    (AddCon.addConGen_le (c := c.toAddCon)).mpr
      (fun _ _ ⟨s, a, b, hr, hx, hy⟩ ↦ hx ▸ hy ▸ c.smul s (h a b hr)) hxy⟩

/-- Monotonicity of `moduleConGen R` in the generating relation. -/
theorem moduleConGen_mono {r s : M → M → Prop} (h : ∀ a b, r a b → s a b) :
    moduleConGen R r ≤ moduleConGen R s :=
  moduleConGen_le.mpr fun a b hab ↦ le_moduleConGen (h a b hab)

/-- Canonical surjective `R`-linear projection `M →ₗ[R] c.Quotient`. -/
def mkLinearMap (c : ModuleCon R M) : M →ₗ[R] c.Quotient where
  toAddHom := c.toAddCon.mk'.toAddHom
  map_smul' _ _ := rfl

theorem mkLinearMap_def (c : ModuleCon R M) :
    c.mkLinearMap = { toAddHom := c.toAddCon.mk'.toAddHom, map_smul' := fun _ _ ↦ rfl } := rfl

theorem mkLinearMap_apply (c : ModuleCon R M) (x : M) :
    c.mkLinearMap x = Quotient.mk'' x := rfl

/-- `c.mkLinearMap` is surjective. -/
theorem mkLinearMap_surjective (c : ModuleCon R M) : Function.Surjective c.mkLinearMap :=
  Quotient.mk''_surjective

@[simp] theorem apply_self (c : ModuleCon R M) (x : M) : c x x := c.refl x

@[simp, grind =] theorem mkLinearMap_eq_iff (c : ModuleCon R M) {x y : M} :
    c.mkLinearMap x = c.mkLinearMap y ↔ c x y := Quotient.eq''

/-- Universal lift of `g : M →ₗ[R] N` constant on `c`-classes to `c.Quotient →ₗ[R] N`. -/
def lift (c : ModuleCon R M) (g : M →ₗ[R] N) (hg : ∀ a b, c a b → g a = g b) :
    c.Quotient →ₗ[R] N where
  toAddHom := (c.toAddCon.lift g.toAddMonoidHom hg).toAddHom
  map_smul' r := by rintro ⟨x⟩; exact g.map_smul r x

theorem lift_def (c : ModuleCon R M) (g : M →ₗ[R] N) (hg : ∀ a b, c a b → g a = g b) :
    c.lift g hg = { toAddHom := (c.toAddCon.lift g.toAddMonoidHom hg).toAddHom
                    map_smul' := fun r ↦ by rintro ⟨x⟩; exact g.map_smul r x } := rfl

@[simp, grind =] theorem lift_mkLinearMap (c : ModuleCon R M) (g : M →ₗ[R] N)
    (hg : ∀ a b, c a b → g a = g b) (x : M) : c.lift g hg (c.mkLinearMap x) = g x := rfl

@[simp, grind =] theorem lift_comp_mkLinearMap (c : ModuleCon R M) (g : M →ₗ[R] N)
    (hg : ∀ a b, c a b → g a = g b) : (c.lift g hg).comp c.mkLinearMap = g :=
  LinearMap.ext fun _ ↦ rfl

/-- Two `R`-linear maps out of `c.Quotient` are equal if they agree on `c.mkLinearMap`. -/
theorem hom_ext {c : ModuleCon R M} {g₁ g₂ : c.Quotient →ₗ[R] N}
    (h : g₁.comp c.mkLinearMap = g₂.comp c.mkLinearMap) : g₁ = g₂ := by
  ext ⟨x⟩; exact DFunLike.congr_fun h x

/-- Universal lift out of `(moduleConGen R r).Quotient` for any `g : M →ₗ[R] N` equalizing `r`. -/
def moduleConGenLift (r : M → M → Prop) (g : M →ₗ[R] N) (hg : ∀ a b, r a b → g a = g b) :
    (moduleConGen R r).Quotient →ₗ[R] N :=
  (moduleConGen R r).lift g fun _ _ hxy ↦
    @moduleConGen_le R _ M _ _ r (ker g.toDistribMulActionHom) |>.mpr hg hxy

theorem moduleConGenLift_def (r : M → M → Prop) (g : M →ₗ[R] N) (hg : ∀ a b, r a b → g a = g b) :
    moduleConGenLift r g hg = (moduleConGen R r).lift g fun _ _ hxy ↦
      @moduleConGen_le R _ M _ _ r (ker g.toDistribMulActionHom) |>.mpr hg hxy := rfl

@[simp, grind =] theorem moduleConGenLift_mkLinearMap (r : M → M → Prop) (g : M →ₗ[R] N)
    (hg : ∀ a b, r a b → g a = g b) (x : M) :
    moduleConGenLift r g hg ((moduleConGen R r).mkLinearMap x) = g x := rfl

@[simp, grind =] theorem moduleConGenLift_comp_mkLinearMap (r : M → M → Prop) (g : M →ₗ[R] N)
    (hg : ∀ a b, r a b → g a = g b) :
    (moduleConGenLift r g hg).comp (moduleConGen R r).mkLinearMap = g := LinearMap.ext fun _ ↦ rfl

/-- Equivalence between `(moduleConGen R r).Quotient →ₗ[R] N` and `r`-equalizing maps. -/
def moduleConGenLiftEquiv (r : M → M → Prop) :
    ((moduleConGen R r).Quotient →ₗ[R] N) ≃ { g : M →ₗ[R] N // ∀ a b, r a b → g a = g b } where
  toFun f := ⟨f.comp (moduleConGen R r).mkLinearMap, fun _ _ hab ↦
    congrArg f (((moduleConGen R r).mkLinearMap_eq_iff).mpr (le_moduleConGen hab))⟩
  invFun g := moduleConGenLift r g.val g.property
  left_inv _ := hom_ext rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =] theorem moduleConGenLiftEquiv_apply_coe (r : M → M → Prop)
    (f : (moduleConGen R r).Quotient →ₗ[R] N) :
    (moduleConGenLiftEquiv r f).val = f.comp (moduleConGen R r).mkLinearMap := rfl

@[simp, grind =] theorem moduleConGenLiftEquiv_symm_apply (r : M → M → Prop)
    (g : { g : M →ₗ[R] N // ∀ a b, r a b → g a = g b }) :
    (moduleConGenLiftEquiv r).symm g = moduleConGenLift r g.val g.property := rfl
end Semiring

end ModuleCon

/-! ### Coequalizers, Coproducts, and Small Colimits in `SemimoduleCat R` -/

namespace SemimoduleCat

section Colimits
variable {R : Type u} [Semiring R]
/-- Congruence on `N` generated by a parallel pair `f g : M ⟶ N` in `SemimoduleCat R`. -/
def coequalizerCon {M N : SemimoduleCat.{v} R} (f g : M ⟶ N) : ModuleCon R N :=
  ModuleCon.moduleConGen R fun x y ↦ ∃ m : M, x = f.hom m ∧ y = g.hom m

theorem coequalizerCon_def {M N : SemimoduleCat.{v} R} (f g : M ⟶ N) :
    coequalizerCon f g = ModuleCon.moduleConGen R fun x y ↦ ∃ m : M, x = f.hom m ∧ y = g.hom m :=
  rfl

/-- Explicit coequalizer cofork of `f, g : M ⟶ N` on `of R (coequalizerCon f g).Quotient`. -/
def coequalizerCofork {M N : SemimoduleCat.{v} R} (f g : M ⟶ N) : Cofork f g :=
  Cofork.ofπ (ofHom (coequalizerCon f g).mkLinearMap) <|
    hom_ext <| LinearMap.ext fun m ↦ ((coequalizerCon f g).mkLinearMap_eq_iff).mpr
      (ModuleCon.le_moduleConGen ⟨m, rfl, rfl⟩)

theorem coequalizerCofork_pt_def {M N : SemimoduleCat.{v} R} (f g : M ⟶ N) :
    (coequalizerCofork f g).pt = of R (coequalizerCon f g).Quotient := rfl

@[simp, grind =] theorem coequalizerCofork_π {M N : SemimoduleCat.{v} R} (f g : M ⟶ N) :
    (coequalizerCofork f g).π = ofHom (coequalizerCon f g).mkLinearMap := rfl

/-- `coequalizerCofork f g` is a colimit cofork in `SemimoduleCat.{v} R`. -/
def coequalizerIsCoequalizer {M N : SemimoduleCat.{v} R} (f g : M ⟶ N) :
    IsColimit (coequalizerCofork f g) :=
  Cofork.IsColimit.mk _
    (fun s ↦ ofHom <| ModuleCon.moduleConGenLift _ s.π.hom fun _ _ ⟨m, hx, hy⟩ ↦
      hx ▸ hy ▸ congrArg (fun k : M ⟶ s.pt ↦ k.hom m) s.condition)
    (fun _ ↦ hom_ext <| LinearMap.ext fun _ ↦ rfl)
    fun s _ hm ↦ hom_ext <| ModuleCon.hom_ext <| LinearMap.ext fun x ↦
      congrArg (fun k : N ⟶ s.pt ↦ k.hom x) hm

/-- Every parallel pair in `SemimoduleCat.{v} R` has a colimit. -/
instance instHasColimitParallelPair {M N : SemimoduleCat.{v} R} (f g : M ⟶ N) :
    HasColimit (parallelPair f g) :=
  HasColimit.mk ⟨coequalizerCofork f g, coequalizerIsCoequalizer f g⟩

/-- `SemimoduleCat.{v} R` has all coequalizers. -/
instance instHasCoequalizers : HasCoequalizers (SemimoduleCat.{v} R) :=
  hasCoequalizers_of_hasColimit_parallelPair _

/-- Canonical isomorphism between `coequalizer f g` and `of R (coequalizerCon f g).Quotient`. -/
noncomputable def coequalizerIso {M N : SemimoduleCat.{v} R} (f g : M ⟶ N) :
    coequalizer f g ≅ of R (coequalizerCon f g).Quotient :=
  colimit.isoColimitCocone ⟨coequalizerCofork f g, coequalizerIsCoequalizer f g⟩

@[simp, reassoc] theorem π_comp_coequalizerIso_hom {M N : SemimoduleCat.{v} R} (f g : M ⟶ N) :
    coequalizer.π f g ≫ (coequalizerIso f g).hom = ofHom (coequalizerCon f g).mkLinearMap :=
  colimit.isoColimitCocone_ι_hom ⟨coequalizerCofork f g, coequalizerIsCoequalizer f g⟩
    WalkingParallelPair.one

/-- Explicit coproduct cofan for `M : ι → SemimoduleCat.{v} R` with `[Small.{v} ι]`, built on
`Shrink.{v} (Π₀ i, M i)`. -/
noncomputable def coproductCofan {ι : Type w} [Small.{v} ι] (M : ι → SemimoduleCat.{v} R) :
    Cofan M :=
  let := Classical.decEq ι
  Cofan.mk (of R (Shrink.{v} (Π₀ i, (M i : Type v)))) fun i ↦
    ofHom ((Shrink.linearEquiv.{v} R (Π₀ j, (M j : Type v))).symm.toLinearMap.comp
      (DFinsupp.lsingle (R := R) (M := fun j ↦ (M j : Type v)) i))

theorem coproductCofan_pt_def {ι : Type w} [Small.{v} ι] (M : ι → SemimoduleCat.{v} R) :
    (coproductCofan M).pt = of R (Shrink.{v} (Π₀ i, (M i : Type v))) := rfl

/-- `coproductCofan M` is a colimit cofan in `SemimoduleCat.{v} R`. -/
noncomputable def coproductIsCoproduct {ι : Type w} [Small.{v} ι] (M : ι → SemimoduleCat.{v} R) :
    IsColimit (coproductCofan M) := by
  let := Classical.decEq ι; let e := Shrink.linearEquiv.{v} R (Π₀ j, (M j : Type v))
  refine Cofan.IsColimit.mk (coproductCofan M)
    (fun s ↦ ofHom ((DFinsupp.lsum ℕ (R := R) (M := fun j ↦ (M j : Type v))
      fun j ↦ (s.inj j).hom).comp e.toLinearMap))
    (fun s i ↦ hom_ext <| LinearMap.ext fun x ↦ ?_)
    (fun s m hm ↦ hom_ext <| LinearMap.ext fun z ↦ ?_)
  · change DFinsupp.lsum ℕ (fun j ↦ (s.inj j).hom) (e (e.symm (DFinsupp.single i x))) = _
    rw [LinearEquiv.apply_symm_apply, DFinsupp.lsum_single]
  · have hcomp : m.hom.comp e.symm.toLinearMap =
        DFinsupp.lsum ℕ (R := R) (M := fun j ↦ (M j : Type v)) fun j ↦ (s.inj j).hom :=
      DFinsupp.lhom_ext fun i x ↦ (congrArg (fun k : M i ⟶ s.pt ↦ k.hom x) (hm i)).trans
        (DFinsupp.lsum_single ℕ (fun j ↦ (s.inj j).hom) i x).symm
    exact (congrArg m.hom (e.symm_apply_apply z).symm).trans (DFunLike.congr_fun hcomp (e z))

/-- Any `v`-small family in `SemimoduleCat.{v} R` has a coproduct. -/
instance instHasCoproductOfSmall {ι : Type w} [Small.{v} ι] (M : ι → SemimoduleCat.{v} R) :
    HasCoproduct M := HasColimit.mk ⟨coproductCofan M, coproductIsCoproduct M⟩

/-- `SemimoduleCat.{v} R` has all `v`-indexed coproducts. -/
instance instHasCoproducts : HasCoproducts.{v} (SemimoduleCat.{v} R) :=
  ⟨fun _ ↦ ⟨fun _ ↦ hasColimit_of_iso Discrete.natIsoFunctor⟩⟩

/-- `SemimoduleCat.{v} R` has coproducts of every `v`-small shape. -/
instance instHasCoproductsOfShapeOfSmall {ι : Type w} [Small.{v} ι] :
    HasCoproductsOfShape ι (SemimoduleCat.{v} R) :=
  hasCoproductsOfShape_of_small (SemimoduleCat.{v} R) ι

/-- `SemimoduleCat.{v} R` has all colimits of size `{v, v}`. -/
instance instHasColimits : HasColimits (SemimoduleCat.{v} R) :=
  has_colimits_of_hasCoequalizers_and_coproducts

/-- `SemimoduleCat.{v} R` has `{t, w}`-colimits whenever `UnivLE.{t, v}` and `UnivLE.{w, v}`. -/
instance instHasColimitsOfSize [UnivLE.{t, v}] [UnivLE.{w, v}] :
    HasColimitsOfSize.{t, w} (SemimoduleCat.{v} R) :=
  hasColimitsOfSizeOfUnivLE.{v, v, t, w} (SemimoduleCat.{v} R)

/-- `SemimoduleCat.{v} R` has colimits of every `v`-essentially small shape. -/
theorem hasColimitsOfShape_of_small {J : Type w} [Category.{t} J] [EssentiallySmall.{v} J] :
    HasColimitsOfShape J (SemimoduleCat.{v} R) :=
  hasColimitsOfShape_of_essentiallySmall J (SemimoduleCat.{v} R)
end Colimits

/-! ### Filtered Colimits in `SemimoduleCat R` -/

namespace FilteredColimits

section Diagram
variable {R : Type w} [Semiring R] {J : Type v} [SmallCategory J] [IsFiltered J]
variable (F : J ⥤ SemimoduleCat.{max v u} R)
/-- Underlying additive commutative monoid of the filtered colimit of `F`. -/
noncomputable def M : AddCommMonCat.{max v u} :=
  AddCommMonCat.FilteredColimits.colimit.{v, u}
    (F ⋙ forget₂ (SemimoduleCat.{max v u} R) AddCommMonCat.{max v u})

/-- Canonical projection from `Σ j, F.obj j` to `M F`. -/
noncomputable def M.mk (x : Σ j, F.obj j) : M F :=
  (F ⋙ forget (SemimoduleCat.{max v u} R)).ιColimitType x.1 x.2

/-- Joint surjectivity of `M.mk F`. -/
theorem M.mk_surjective (m : M F) : ∃ (j : J) (x : F.obj j), M.mk F ⟨j, x⟩ = m :=
  (F ⋙ forget (SemimoduleCat.{max v u} R)).ιColimitType_jointly_surjective m

/-- Equality criterion in `M F` via common successors in the filtered category `J`. -/
theorem M.mk_eq (x y : Σ j, F.obj j)
    (h : ∃ (k : J) (f : x.1 ⟶ k) (g : y.1 ⟶ k), (F.map f).hom x.2 = (F.map g).hom y.2) :
    M.mk F x = M.mk F y :=
  Quot.eqvGen_sound (Types.FilteredColimit.eqvGen_colimitTypeRel_of_rel
    (F ⋙ forget (SemimoduleCat.{max v u} R)) x y h)

/-- Compatibility of `M.mk F` with diagram morphisms. -/
theorem M.mk_map {j k : J} (f : j ⟶ k) (x : F.obj j) :
    M.mk F ⟨k, (F.map f).hom x⟩ = M.mk F ⟨j, x⟩ := M.mk_eq F _ _ ⟨k, 𝟙 k, f, by simp⟩

/-- Unlifted `R`-scalar multiplication on `Σ j, F.obj j`. -/
noncomputable def colimitSMulAux (r : R) (x : Σ j, F.obj j) : M F := M.mk F ⟨x.1, r • x.2⟩

/-- `colimitSMulAux` respects the filtered-colimit relation. -/
theorem colimitSMulAux_eq_of_rel (r : R) (x y : Σ j, F.obj j)
    (h : Types.FilteredColimit.Rel (F ⋙ forget (SemimoduleCat.{max v u} R)) x y) :
    colimitSMulAux F r x = colimitSMulAux F r y := by
  rcases h with ⟨k, f, g, hfg⟩; have hfg' : (F.map f).hom x.2 = (F.map g).hom y.2 := hfg
  exact M.mk_eq F _ _ ⟨k, f, g, by rw [map_smul, map_smul, hfg']⟩

/-- `R`-scalar multiplication on `M F`. -/
noncomputable instance instSMulColimit : SMul R (M F) where
  smul r x := Quot.lift (colimitSMulAux F r) (fun a b h ↦ colimitSMulAux_eq_of_rel F r a b
    (Types.FilteredColimit.rel_of_colimitTypeRel (F ⋙ forget (SemimoduleCat.{max v u} R)) a b h)) x

@[simp, grind =] theorem colimit_smul_mk_eq (r : R) (x : Σ j, F.obj j) :
    r • M.mk F x = M.mk F ⟨x.1, r • x.2⟩ := rfl

/-- Zero in `M F` is represented by `0 : F.obj j` at any index `j`. -/
theorem colimit_zero_eq (j : J) : (0 : M F) = M.mk F ⟨j, 0⟩ :=
  AddMonCat.FilteredColimits.colimit_zero_eq.{v, u}
    (F ⋙ forget₂ (SemimoduleCat.{max v u} R) AddCommMonCat.{max v u} ⋙
      forget₂ AddCommMonCat AddMonCat) j

/-- Addition in `M F` computed at a common target `k`. -/
theorem colimit_add_mk_eq (x y : Σ j, F.obj j) (k : J) (f : x.1 ⟶ k) (g : y.1 ⟶ k) :
    M.mk F x + M.mk F y = M.mk F ⟨k, (F.map f).hom x.2 + (F.map g).hom y.2⟩ :=
  AddMonCat.FilteredColimits.colimit_add_mk_eq.{v, u}
    (F ⋙ forget₂ (SemimoduleCat.{max v u} R) AddCommMonCat.{max v u} ⋙
      forget₂ AddCommMonCat AddMonCat) x y k f g

/-- Addition in `M F` at a single index `j`. -/
theorem colimit_add_mk_eq' {j : J} (x y : F.obj j) :
    M.mk F ⟨j, x⟩ + M.mk F ⟨j, y⟩ = M.mk F ⟨j, x + y⟩ :=
  AddMonCat.FilteredColimits.colimit_add_mk_eq'.{v, u}
    (F ⋙ forget₂ (SemimoduleCat.{max v u} R) AddCommMonCat.{max v u} ⋙
      forget₂ AddCommMonCat AddMonCat) x y

/-- Multiplicative `R`-action on `M F`. -/
noncomputable instance instMulActionColimit : MulAction R (M F) where
  one_smul x := by obtain ⟨j, x, rfl⟩ := M.mk_surjective F x; simp
  mul_smul r s x := by obtain ⟨j, x, rfl⟩ := M.mk_surjective F x; simp [mul_smul]

/-- `SMulWithZero R` structure on `M F`. -/
noncomputable instance instSMulWithZeroColimit : SMulWithZero R (M F) :=
  { instMulActionColimit F with
    smul_zero := fun r ↦ by
      rw [colimit_zero_eq F (IsFiltered.nonempty.some : J), colimit_smul_mk_eq, smul_zero]
    zero_smul := fun x ↦ by obtain ⟨j, x, rfl⟩ := M.mk_surjective F x; simp [← colimit_zero_eq] }

/-- `R`-semimodule structure on `M F`. -/
noncomputable instance instModuleColimit : Module R (M F) :=
  { instMulActionColimit F, instSMulWithZeroColimit F with
    smul_add := fun r x y ↦ by
      obtain ⟨i, x, rfl⟩ := M.mk_surjective F x; obtain ⟨j, y, rfl⟩ := M.mk_surjective F y
      rw [colimit_smul_mk_eq, colimit_smul_mk_eq,
        colimit_add_mk_eq F ⟨i, _⟩ ⟨j, _⟩ (max' i j) (IsFiltered.leftToMax i j)
          (IsFiltered.rightToMax i j), colimit_smul_mk_eq, smul_add,
        colimit_add_mk_eq F ⟨i, _⟩ ⟨j, _⟩ (max' i j) (IsFiltered.leftToMax i j)
          (IsFiltered.rightToMax i j), map_smul, map_smul]
    add_smul := fun r s x ↦ by
      obtain ⟨i, x, rfl⟩ := M.mk_surjective F x; simp [_root_.add_smul, colimit_add_mk_eq'] }

/-- Bundled filtered colimit object in `SemimoduleCat.{max v u} R`. -/
noncomputable def colimit : SemimoduleCat.{max v u} R := of R (M F)

/-- Canonical cocone leg `F.obj j ⟶ colimit F`. -/
noncomputable def coconeMorphism (j : J) : F.obj j ⟶ colimit F :=
  ofHom { ((AddCommMonCat.FilteredColimits.colimitCocone.{v, u}
            (F ⋙ forget₂ (SemimoduleCat.{max v u} R) AddCommMonCat.{max v u})).ι.app j).hom with
          map_smul' := fun r x ↦ colimit_smul_mk_eq F r ⟨j, x⟩ }

@[simp, grind =] theorem coconeMorphism_apply (j : J) (x : F.obj j) :
    (coconeMorphism F j).hom x = M.mk F ⟨j, x⟩ := rfl

/-- Explicit filtered colimit cocone in `SemimoduleCat.{max v u} R`. -/
@[simps] noncomputable def colimitCocone : Cocone F where
  pt := colimit F
  ι := { app := coconeMorphism F
         naturality := fun _ _ f ↦ hom_ext <| LinearMap.ext fun x ↦ M.mk_map F f x }

/-- Universal morphism `colimit F ⟶ t.pt` induced by a cocone `t : Cocone F`. -/
noncomputable def colimitDesc (t : Cocone F) : colimit F ⟶ t.pt :=
  let h := AddCommMonCat.FilteredColimits.colimitCoconeIsColimit.{v, u}
    (F ⋙ forget₂ (SemimoduleCat.{max v u} R) AddCommMonCat.{max v u})
  let f : M F →+ t.pt :=
    (h.desc ((forget₂ (SemimoduleCat.{max v u} R) AddCommMonCat.{max v u}).mapCocone t)).hom
  have hf {j : J} (x : F.obj j) : f (M.mk F ⟨j, x⟩) = (t.ι.app j).hom x :=
    congrArg (fun k : AddCommMonCat.of (F.obj j) ⟶ AddCommMonCat.of t.pt ↦ k.hom x)
      (h.fac ((forget₂ (SemimoduleCat.{max v u} R) AddCommMonCat.{max v u}).mapCocone t) j)
  ofHom { f with
    map_smul' := fun r z ↦ by
      obtain ⟨j, x, rfl⟩ := M.mk_surjective F z
      change f (M.mk F ⟨j, r • x⟩) = r • f (M.mk F ⟨j, x⟩); rw [hf, hf, map_smul] }

@[reassoc (attr := simp)] theorem coconeMorphism_colimitDesc (t : Cocone F) (j : J) :
    coconeMorphism F j ≫ colimitDesc F t = t.ι.app j :=
  hom_ext <| LinearMap.ext fun x ↦
    congrArg (fun k : AddCommMonCat.of (F.obj j) ⟶ AddCommMonCat.of t.pt ↦ k.hom x)
      ((AddCommMonCat.FilteredColimits.colimitCoconeIsColimit.{v, u}
        (F ⋙ forget₂ (SemimoduleCat.{max v u} R) AddCommMonCat.{max v u})).fac
        ((forget₂ (SemimoduleCat.{max v u} R) AddCommMonCat.{max v u}).mapCocone t) j)

theorem ι_colimitDesc (t : Cocone F) (j : J) :
    (colimitCocone F).ι.app j ≫ colimitDesc F t = t.ι.app j :=
  coconeMorphism_colimitDesc F t j

/-- `colimitCocone F` is a colimit cocone in `SemimoduleCat.{max v u} R`. -/
noncomputable def colimitCoconeIsColimit : IsColimit (colimitCocone F) where
  desc := colimitDesc F
  fac := ι_colimitDesc F
  uniq t m hm := hom_ext <| LinearMap.ext fun z ↦ by
    obtain ⟨j, x, rfl⟩ := M.mk_surjective F z
    exact (congrArg (fun k : F.obj j ⟶ t.pt ↦ k.hom x) (hm j)).trans
      (congrArg (fun k : F.obj j ⟶ t.pt ↦ k.hom x) (ι_colimitDesc F t j)).symm
end Diagram

end FilteredColimits

section FilteredPreservation
variable {R : Type w} [Semiring R]
/-- `forget₂ (SemimoduleCat.{max v u} R) AddCommMonCat.{max v u}` preserves `{v, v}`-filtered
colimits. -/
noncomputable instance instPreservesFilteredColimitsOfSizeMaxForget₂AddCommMon :
    PreservesFilteredColimitsOfSize.{v, v}
      (forget₂ (SemimoduleCat.{max v u} R) AddCommMonCat.{max v u}) where
  preserves_filtered_colimits _ _ _ :=
    ⟨fun {F} ↦ preservesColimit_of_preserves_colimit_cocone
      (FilteredColimits.colimitCoconeIsColimit.{u, v, w} F)
      (AddCommMonCat.FilteredColimits.colimitCoconeIsColimit.{v, u}
        (F ⋙ forget₂ (SemimoduleCat.{max v u} R) AddCommMonCat.{max v u}))⟩

/-- `forget₂ (SemimoduleCat.{u} R) AddCommMonCat.{u}` preserves filtered colimits. -/
noncomputable instance instPreservesFilteredColimitsForget₂AddCommMon :
    PreservesFilteredColimits (forget₂ (SemimoduleCat.{u} R) AddCommMonCat.{u}) :=
  instPreservesFilteredColimitsOfSizeMaxForget₂AddCommMon.{u, u, w}

/-- `forget₂ (SemimoduleCat.{u} R) AddCommMonCat.{u}` preserves `{t, v}`-filtered colimits. -/
noncomputable instance instPreservesFilteredColimitsOfSizeForget₂AddCommMon
    [UnivLE.{t, u}] [UnivLE.{v, u}] :
    PreservesFilteredColimitsOfSize.{t, v} (forget₂ (SemimoduleCat.{u} R) AddCommMonCat.{u}) :=
  preservesFilteredColimitsOfSize_of_univLE.{u, u, t, v}
    (forget₂ (SemimoduleCat.{u} R) AddCommMonCat.{u})

/-- `forget (SemimoduleCat.{u} R)` preserves all filtered colimits. -/
noncomputable instance instPreservesFilteredColimitsForget :
    PreservesFilteredColimits (forget (SemimoduleCat.{u} R)) :=
  Limits.comp_preservesFilteredColimits
    (forget₂ (SemimoduleCat.{u} R) AddCommMonCat.{u}) (forget AddCommMonCat.{u})

/-- `forget (SemimoduleCat.{u} R)` preserves `{t, v}`-filtered colimits. -/
noncomputable instance instPreservesFilteredColimitsOfSizeForget [UnivLE.{t, u}] [UnivLE.{v, u}] :
    PreservesFilteredColimitsOfSize.{t, v} (forget (SemimoduleCat.{u} R)) :=
  preservesFilteredColimitsOfSize_of_univLE.{u, u, t, v} (forget (SemimoduleCat.{u} R))

/-- `forget (SemimoduleCat.{max v u} R)` preserves `{v, v}`-filtered colimits. -/
noncomputable instance instPreservesFilteredColimitsOfSizeMaxForget :
    PreservesFilteredColimitsOfSize.{v, v} (forget (SemimoduleCat.{max v u} R)) :=
  SemimoduleCat.instPreservesFilteredColimitsOfSizeForget.{v, max v u, v, w}

/-- `forget (SemimoduleCat.{u} R)` reflects all filtered colimits. -/
instance instReflectsFilteredColimitsForget :
    ReflectsFilteredColimits (forget (SemimoduleCat.{u} R)) where
  reflects_filtered_colimits _ :=
    { reflectsColimit := reflectsColimit_of_reflectsIsomorphisms _ _ }
end FilteredPreservation

end SemimoduleCat

/-! ### Genuine Semiring Finite Presentation and Compact Objects -/

section FinitePresentation
/-- Genuine finite presentation over a semiring `R`: `M` is isomorphic to the quotient of a finite
free `R`-semimodule `Fin n → R` by the congruence generated by finitely many pairs `(u j, v j)`. -/
class Module.IsFinitelyPresented (R : Type*) [Semiring R] (M : Type*) [AddCommMonoid M]
    [Module R M] : Prop where
  /-- Witness `n, m : ℕ`, pairs `u, v : Fin m → (Fin n → R)`, and a linear equivalence to `M`. -/
  out : ∃ (n m : ℕ) (u v : Fin m → (Fin n → R)),
    Nonempty ((ModuleCon.moduleConGen R fun x y ↦ ∃ j, x = u j ∧ y = v j).Quotient ≃ₗ[R] M)

namespace Module.IsFinitelyPresented

section Semiring
variable {R : Type*} [Semiring R] {M N : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]
variable (R M) in
/-- Unpack `Module.IsFinitelyPresented R M` into its defining existential statement. -/
theorem iff_exists_quotient :
    Module.IsFinitelyPresented R M ↔ ∃ (n m : ℕ) (u v : Fin m → (Fin n → R)),
      Nonempty ((ModuleCon.moduleConGen R fun x y ↦ ∃ j, x = u j ∧ y = v j).Quotient ≃ₗ[R] M) :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- Every finitely presented `R`-semimodule is finitely generated. -/
instance instFinite [h : Module.IsFinitelyPresented R M] : Module.Finite R M := by
  obtain ⟨n, m, u, v, ⟨e⟩⟩ := h.out
  let c := ModuleCon.moduleConGen R fun x y : Fin n → R ↦ ∃ j : Fin m, x = u j ∧ y = v j
  have : Module.Finite R c.Quotient :=
    Module.Finite.of_surjective c.mkLinearMap c.mkLinearMap_surjective
  exact Module.Finite.equiv e

/-- Transfer `Module.IsFinitelyPresented` along an `R`-linear equivalence. -/
theorem of_equiv [h : Module.IsFinitelyPresented R M] (e : M ≃ₗ[R] N) :
    Module.IsFinitelyPresented R N :=
  let ⟨n, m, u, v, ⟨e₀⟩⟩ := h.out; ⟨⟨n, m, u, v, ⟨e₀.trans e⟩⟩⟩

/-- Invariance of `Module.IsFinitelyPresented` under `R`-linear equivalence. -/
theorem equiv_iff (e : M ≃ₗ[R] N) :
    Module.IsFinitelyPresented R M ↔ Module.IsFinitelyPresented R N :=
  ⟨fun _ ↦ of_equiv e, fun _ ↦ of_equiv e.symm⟩

/-- Finite product `Fin n → R` is finitely presented over `R` (with `0` relations). -/
instance instPiFin (n : ℕ) : Module.IsFinitelyPresented R (Fin n → R) :=
  let r : (Fin n → R) → (Fin n → R) → Prop :=
    fun x y ↦ ∃ j : Fin 0, x = Fin.elim0 j ∧ y = Fin.elim0 j
  ⟨⟨n, 0, Fin.elim0, Fin.elim0, ⟨{
    toLinearMap := ModuleCon.moduleConGenLift r LinearMap.id fun _ _ ⟨j, _, _⟩ ↦ Fin.elim0 j
    invFun := (ModuleCon.moduleConGen R r).mkLinearMap
    left_inv := fun q ↦ by
      obtain ⟨_, rfl⟩ := (ModuleCon.moduleConGen R r).mkLinearMap_surjective q; rfl
    right_inv := fun _ ↦ rfl }⟩⟩⟩

/-- The regular `R`-semimodule `R` is finitely presented over `R`. -/
instance instSelf : Module.IsFinitelyPresented R R :=
  of_equiv (LinearEquiv.funUnique (Fin 1) R R)

/-- Every finite free `R`-semimodule is finitely presented over `R`. -/
theorem of_free_finite [Module.Free R M] [Module.Finite R M] : Module.IsFinitelyPresented R M := by
  let b := Module.Free.chooseBasis R M
  let _ : Fintype (Module.Free.ChooseBasisIndex R M) := Module.Free.ChooseBasisIndex.fintype R M
  let e₁ := b.repr.trans (Finsupp.linearEquivFunOnFinite R R _)
  exact of_equiv (e₁.trans (LinearEquiv.funCongrLeft R R (Fintype.equivFin _).symm)).symm

/-- Binary products of finitely presented `R`-semimodules are finitely presented. -/
instance instProd [hM : Module.IsFinitelyPresented R M] [hN : Module.IsFinitelyPresented R N] :
    Module.IsFinitelyPresented R (M × N) := by
  obtain ⟨n₁, m₁, u₁, v₁, ⟨e₁⟩⟩ := hM.out; obtain ⟨n₂, m₂, u₂, v₂, ⟨e₂⟩⟩ := hN.out
  let eF : ((Fin n₁ → R) × (Fin n₂ → R)) ≃ₗ[R] (Fin (n₁ + n₂) → R) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) R R).symm.trans
      (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)
  let inl := eF.toLinearMap.comp (LinearMap.inl R (Fin n₁ → R) (Fin n₂ → R))
  let inr := eF.toLinearMap.comp (LinearMap.inr R (Fin n₁ → R) (Fin n₂ → R))
  let fst := (LinearMap.fst R (Fin n₁ → R) (Fin n₂ → R)).comp eF.symm.toLinearMap
  let snd := (LinearMap.snd R (Fin n₁ → R) (Fin n₂ → R)).comp eF.symm.toLinearMap
  let u : Fin (m₁ + m₂) → (Fin (n₁ + n₂) → R) := Fin.addCases (inl ∘ u₁) (inr ∘ u₂)
  let v : Fin (m₁ + m₂) → (Fin (n₁ + n₂) → R) := Fin.addCases (inl ∘ v₁) (inr ∘ v₂)
  let c₁ := ModuleCon.moduleConGen R fun x y ↦ ∃ j, x = u₁ j ∧ y = v₁ j
  let c₂ := ModuleCon.moduleConGen R fun x y ↦ ∃ j, x = u₂ j ∧ y = v₂ j
  let c := ModuleCon.moduleConGen R fun x y ↦ ∃ j, x = u j ∧ y = v j
  let toProd : c.Quotient →ₗ[R] c₁.Quotient × c₂.Quotient :=
    ModuleCon.moduleConGenLift _ ((c₁.mkLinearMap.comp fst).prod (c₂.mkLinearMap.comp snd)) <| by
      rintro _ _ ⟨j, rfl, rfl⟩
      refine j.addCases (fun j₁ ↦ Prod.ext ?_ ?_) (fun j₂ ↦ Prod.ext ?_ ?_)
      · simpa [u, v, fst, inl] using
          (c₁.mkLinearMap_eq_iff).mpr (ModuleCon.le_moduleConGen ⟨j₁, rfl, rfl⟩)
      · simp [u, v, snd, inl]
      · simp [u, v, fst, inr]
      · simpa [u, v, snd, inr] using
          (c₂.mkLinearMap_eq_iff).mpr (ModuleCon.le_moduleConGen ⟨j₂, rfl, rfl⟩)
  let fromProd : c₁.Quotient × c₂.Quotient →ₗ[R] c.Quotient :=
    (ModuleCon.moduleConGenLift _ (c.mkLinearMap.comp inl) fun _ _ ⟨j₁, hx, hy⟩ ↦ by
      rw [hx, hy]; exact (c.mkLinearMap_eq_iff).mpr
        (ModuleCon.le_moduleConGen ⟨Fin.castAdd m₂ j₁, by simp [u], by simp [v]⟩)).coprod
    (ModuleCon.moduleConGenLift _ (c.mkLinearMap.comp inr) fun _ _ ⟨j₂, hx, hy⟩ ↦ by
      rw [hx, hy]; exact (c.mkLinearMap_eq_iff).mpr
        (ModuleCon.le_moduleConGen ⟨Fin.natAdd m₁ j₂, by simp [u], by simp [v]⟩))
  have hleft : fromProd.comp toProd = LinearMap.id := ModuleCon.hom_ext <| LinearMap.ext fun z ↦ by
    change c.mkLinearMap (inl (fst z)) + c.mkLinearMap (inr (snd z)) = c.mkLinearMap z
    rw [← map_add, show inl (fst z) + inr (snd z) = z by
      dsimp [inl, inr, fst, snd]
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, eF.apply_symm_apply]]
  have hright : toProd.comp fromProd = LinearMap.id := LinearMap.ext fun ⟨q₁, q₂⟩ ↦ by
    obtain ⟨x, rfl⟩ := c₁.mkLinearMap_surjective q₁; obtain ⟨y, rfl⟩ := c₂.mkLinearMap_surjective q₂
    change toProd (c.mkLinearMap (inl x) + c.mkLinearMap (inr y)) =
      (c₁.mkLinearMap x, c₂.mkLinearMap y)
    rw [← map_add]; exact Prod.ext (by simp [toProd, c, fst, inl, inr])
      (by simp [toProd, c, snd, inl, inr])
  exact ⟨⟨n₁ + n₂, m₁ + m₂, u, v, ⟨(LinearEquiv.ofLinearMap toProd fromProd hright hleft :
    c.Quotient ≃ₗ[R] c₁.Quotient × c₂.Quotient).trans (e₁.prodCongr e₂)⟩⟩⟩
end Semiring

end Module.IsFinitelyPresented

section CoequalizerAndRing
/-- Coequalizer characterization of `Module.IsFinitelyPresented` in `SemimoduleCat.{u} R`. -/
theorem Module.IsFinitelyPresented.iff_exists_coequalizer {R : Type u} [Semiring R]
    (M : Type u) [AddCommMonoid M] [Module R M] :
    Module.IsFinitelyPresented R M ↔
      ∃ (n m : ℕ) (p q : SemimoduleCat.of R (Fin m → R) ⟶ SemimoduleCat.of R (Fin n → R))
        (f : SemimoduleCat.of R (Fin n → R) ⟶ SemimoduleCat.of R M) (w : p ≫ f = q ≫ f),
        Nonempty (IsColimit (Cofork.ofπ f w)) := by
  classical
  constructor
  · rintro ⟨n, m, u, v, ⟨e⟩⟩
    let b : Module.Basis (Fin m) R (Fin m → R) := Pi.basisFun R (Fin m)
    let p : SemimoduleCat.of R (Fin m → R) ⟶ SemimoduleCat.of R (Fin n → R) :=
      SemimoduleCat.ofHom (b.constr ℕ u)
    let q : SemimoduleCat.of R (Fin m → R) ⟶ SemimoduleCat.of R (Fin n → R) :=
      SemimoduleCat.ofHom (b.constr ℕ v)
    let c := ModuleCon.moduleConGen R fun x y ↦ ∃ j, x = u j ∧ y = v j
    have hcon : SemimoduleCat.coequalizerCon p q = c := le_antisymm
      (ModuleCon.moduleConGen_le.mpr fun x y ⟨w, hw₁, hw₂⟩ ↦ by
        rw [hw₁, hw₂, show w = ∑ j : Fin m, w j • b j from funext fun j ↦ by
          simp [b, Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply],
          map_sum p.hom, map_sum q.hom]
        have hind : ∀ s : Finset (Fin m),
            c (∑ j ∈ s, p.hom (w j • b j)) (∑ j ∈ s, q.hom (w j • b j)) := fun s ↦ by
          induction s using Finset.induction with
          | empty => exact c.refl 0
          | insert j s hjs ih =>
            rw [Finset.sum_insert hjs, Finset.sum_insert hjs]; refine c.add ?_ ih
            rw [map_smul p.hom, map_smul q.hom, show p.hom (b j) = u j from b.constr_basis ℕ u j,
              show q.hom (b j) = v j from b.constr_basis ℕ v j]
            exact c.smul (w j) (ModuleCon.le_moduleConGen ⟨j, rfl, rfl⟩)
        exact hind Finset.univ)
      (ModuleCon.moduleConGen_le.mpr fun _ _ ⟨j, hx, hy⟩ ↦ ModuleCon.le_moduleConGen
        ⟨b j, hx.trans (b.constr_basis ℕ u j).symm, hy.trans (b.constr_basis ℕ v j).symm⟩)
    let toM : (SemimoduleCat.coequalizerCon p q).Quotient →ₗ[R] M :=
      (SemimoduleCat.coequalizerCon p q).lift (e.toLinearMap.comp c.mkLinearMap) fun _ _ hab ↦
        congrArg e ((c.mkLinearMap_eq_iff).mpr (hcon ▸ hab))
    let fromM : M →ₗ[R] (SemimoduleCat.coequalizerCon p q).Quotient :=
      (c.lift (SemimoduleCat.coequalizerCon p q).mkLinearMap fun _ _ hab ↦
        ((SemimoduleCat.coequalizerCon p q).mkLinearMap_eq_iff).mpr (hcon.symm ▸ hab)).comp
        e.symm.toLinearMap
    have hleft : fromM.comp toM = LinearMap.id := ModuleCon.hom_ext <| LinearMap.ext fun x ↦ by
      change (c.lift _ _) (e.symm (e (c.mkLinearMap x))) =
        (SemimoduleCat.coequalizerCon p q).mkLinearMap x
      rw [LinearEquiv.symm_apply_apply, ModuleCon.lift_mkLinearMap]
    have hright : toM.comp fromM = LinearMap.id := LinearMap.ext fun z ↦ by
      obtain ⟨q₀, rfl⟩ := e.surjective z; obtain ⟨x, rfl⟩ := c.mkLinearMap_surjective q₀
      change toM ((c.lift _ _) (e.symm (e (c.mkLinearMap x)))) = e (c.mkLinearMap x)
      rw [LinearEquiv.symm_apply_apply, ModuleCon.lift_mkLinearMap]; rfl
    let isoQ : (SemimoduleCat.coequalizerCofork p q).pt ≅ SemimoduleCat.of R M :=
      LinearEquiv.toModuleIsoₛ (LinearEquiv.ofLinearMap toM fromM hright hleft)
    exact ⟨n, m, p, q, (SemimoduleCat.coequalizerCofork p q).π ≫ isoQ.hom,
      (SemimoduleCat.coequalizerCofork p q).condition_assoc _,
      ⟨IsColimit.ofIsoColimit (SemimoduleCat.coequalizerIsCoequalizer p q) (Cofork.ext isoQ rfl)⟩⟩
  · rintro ⟨n, m, p, q, f, w, ⟨hc⟩⟩
    let u : Fin m → (Fin n → R) := fun j ↦ p.hom (Pi.single j 1)
    let v : Fin m → (Fin n → R) := fun j ↦ q.hom (Pi.single j 1)
    let c := ModuleCon.moduleConGen R fun x y ↦ ∃ j, x = u j ∧ y = v j
    have hcond : p ≫ SemimoduleCat.ofHom c.mkLinearMap = q ≫ SemimoduleCat.ofHom c.mkLinearMap :=
      SemimoduleCat.hom_ext <| LinearMap.pi_ext fun j a ↦ by
        change c.mkLinearMap (p.hom (Pi.single j a)) = c.mkLinearMap (q.hom (Pi.single j a))
        rw [show Pi.single j a = a • (Pi.single j (1 : R) : Fin m → R) from
          funext fun _ ↦ by simp [Pi.single_apply], map_smul, map_smul, map_smul, map_smul]
        exact congrArg (a • ·)
          ((c.mkLinearMap_eq_iff).mpr (ModuleCon.le_moduleConGen ⟨j, rfl, rfl⟩))
    let coforkC : Cofork p q := Cofork.ofπ (SemimoduleCat.ofHom c.mkLinearMap) hcond
    have hcC : IsColimit coforkC := Cofork.IsColimit.mk coforkC
      (fun s ↦ SemimoduleCat.ofHom <| ModuleCon.moduleConGenLift _ s.π.hom fun _ _ ⟨j, hx, hy⟩ ↦
        hx ▸ hy ▸ congrArg (fun k : SemimoduleCat.of R (Fin m → R) ⟶ s.pt ↦ k.hom (Pi.single j 1))
          s.condition)
      (fun _ ↦ SemimoduleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl)
      fun s _ hm ↦ SemimoduleCat.hom_ext <| ModuleCon.hom_ext <| LinearMap.ext fun x ↦
        congrArg (fun k : SemimoduleCat.of R (Fin n → R) ⟶ s.pt ↦ k.hom x) hm
    exact ⟨⟨n, m, u, v, ⟨(hcC.coconePointUniqueUpToIso hc).toLinearEquivₛ⟩⟩⟩

/-- Over any ring `R` and `R`-module `M`, congruence-based `Module.IsFinitelyPresented R M` agrees
with Mathlib's kernel-based `Module.FinitePresentation R M`. -/
theorem Module.isFinitelyPresented_iff_finitePresentation {R : Type*} [Ring R] {M : Type*}
    [AddCommGroup M] [Module R M] :
    Module.IsFinitelyPresented R M ↔ Module.FinitePresentation R M := by
  classical
  have hcon_ker {n m : ℕ} (u v : Fin m → (Fin n → R)) (x y : Fin n → R) :
      (ModuleCon.moduleConGen R fun a b ↦ ∃ j, a = u j ∧ b = v j) x y ↔
        x - y ∈ Submodule.span R (Set.range fun j : Fin m ↦ u j - v j) := by
    let c := ModuleCon.moduleConGen R fun a b ↦ ∃ j, a = u j ∧ b = v j
    let K := Submodule.span R (Set.range fun j : Fin m ↦ u j - v j)
    have hle : c ≤ ModuleCon.ker K.mkQ.toDistribMulActionHom :=
      ModuleCon.moduleConGen_le.mpr fun _ _ ⟨j, hx, hy⟩ ↦ by
        change K.mkQ _ = K.mkQ _
        rw [hx, hy, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span ⟨j, rfl⟩
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
    · have hq : K.mkQ x = K.mkQ y := hle hxy
      rwa [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    · have hsub : c (x - y) 0 := Submodule.span_induction (p := fun z _ ↦ c z 0)
        (fun _ hz ↦ by
          rcases hz with ⟨j, rfl⟩; change c (u j - v j) 0; rw [sub_eq_add_neg]
          simpa using c.add (ModuleCon.le_moduleConGen ⟨j, rfl, rfl⟩) (c.refl (-v j)))
        (c.refl 0) (fun _ _ _ _ ha hb ↦ by simpa using c.add ha hb)
        (fun s _ _ ha ↦ by simpa using c.smul s ha) hxy
      simpa [sub_add_cancel] using c.add hsub (c.refl y)
  constructor
  · rintro ⟨n, m, u, v, ⟨e⟩⟩
    let c := ModuleCon.moduleConGen R fun x y ↦ ∃ j, x = u j ∧ y = v j
    let K : Submodule R (Fin n → R) := Submodule.span R (Set.range fun j : Fin m ↦ u j - v j)
    have hker : LinearMap.ker (e.toLinearMap.comp c.mkLinearMap) = K := by
      ext x; simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        map_eq_zero_iff e e.injective]
      exact (c.mkLinearMap_eq_iff).trans ((hcon_ker u v x 0).trans (by rw [sub_zero]))
    exact Module.finitePresentation_of_free_of_surjective (e.toLinearMap.comp c.mkLinearMap)
      (e.surjective.comp c.mkLinearMap_surjective)
      (hker ▸ ⟨Finset.univ.image (fun j : Fin m ↦ u j - v j), by simp [K]⟩)
  · intro _
    obtain ⟨n, K, e, ⟨s, hs⟩⟩ := Module.FinitePresentation.exists_fin R M
    let es : Fin s.card ≃ s := s.equivFin.symm
    let u : Fin s.card → (Fin n → R) := fun j ↦ (es j).val
    let v : Fin s.card → (Fin n → R) := fun _ ↦ 0
    let c := ModuleCon.moduleConGen R fun x y ↦ ∃ j, x = u j ∧ y = v j
    have hspan : Submodule.span R (Set.range fun j : Fin s.card ↦ u j - v j) = K := by
      rw [← hs]; congr 1; ext z
      refine ⟨?_, fun hz ↦ ⟨es.symm ⟨z, hz⟩, by simp [u, v]⟩⟩; rintro ⟨j, rfl⟩; simp [u, v]
    have hcK : ∀ x y : Fin n → R, c x y ↔ x - y ∈ K := fun x y ↦ hspan ▸ hcon_ker u v x y
    let eQuot : c.Quotient ≃ₗ[R] (Fin n → R) ⧸ K := LinearEquiv.ofLinearMap
      (c.lift K.mkQ fun a b hab ↦ by
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact (hcK a b).mp hab)
      (K.liftQ c.mkLinearMap fun x hx ↦
        (c.mkLinearMap_eq_iff).mpr ((hcK x 0).mpr (by simpa using hx)))
      (Submodule.quot_hom_ext K _ _ fun _ ↦ rfl) (ModuleCon.hom_ext <| LinearMap.ext fun _ ↦ rfl)
    exact ⟨⟨n, s.card, u, v, ⟨eQuot.trans e.symm⟩⟩⟩
end CoequalizerAndRing

end FinitePresentation

namespace SemimoduleCat

section CompactObjects
attribute [local instance] Cardinal.fact_isRegular_aleph0
variable {R : Type u} [Semiring R]
/-- If `M : SemimoduleCat.{u} R` is finitely generated, then `Hom_R(M, -)` preserves any filtered
colimit whose cocone legs are monomorphisms. -/
theorem preservesColimit_coyoneda_of_finite_of_mono {J : Type u} [SmallCategory J] [IsFiltered J]
    (M : SemimoduleCat.{u} R) [Module.Finite R M] (F : J ⥤ SemimoduleCat.{u} R)
    {c : Cocone F} (hc : IsColimit c) [∀ j, Mono (c.ι.app j)] :
    Nonempty (IsColimit ((coyoneda.obj (op M)).mapCocone c)) := by
  classical
  obtain ⟨s, hs⟩ := ‹Module.Finite R M›
  have hcT := isColimitOfPreserves (forget (SemimoduleCat.{u} R)) hc
  refine ⟨Types.FilteredColimit.isColimitOf' _ _ (fun f ↦ ?_) (fun i f₁ f₂ h₁₂ ↦ ?_)⟩
  · choose j x hx using fun m : s ↦ Types.jointly_surjective_of_isColimit hcT (f.hom m.val)
    let k : J := IsFiltered.sup (Finset.univ.image j) ∅
    let toK : ∀ m : s, j m ⟶ k := fun m ↦ IsFiltered.toSup (Finset.univ.image j) ∅ (by simp)
    have hmem : ∀ z : M, f.hom z ∈ LinearMap.range (c.ι.app k).hom := fun z ↦ by
      have htop : z ∈ (⊤ : Submodule R M) := trivial; rw [← hs] at htop
      exact Submodule.span_induction (p := fun z _ ↦ f.hom z ∈ LinearMap.range (c.ι.app k).hom)
        (fun z hz ↦ ⟨(F.map (toK ⟨z, hz⟩)).hom (x ⟨z, hz⟩),
          (congrArg (fun g : F.obj (j ⟨z, hz⟩) ⟶ c.pt ↦ g.hom (x ⟨z, hz⟩))
            (c.w (toK ⟨z, hz⟩))).trans (hx ⟨z, hz⟩)⟩) ⟨0, by simp⟩
        (fun _ _ _ _ ⟨ya, hya⟩ ⟨yb, hyb⟩ ↦ ⟨ya + yb, by rw [map_add, map_add, hya, hyb]⟩)
        (fun r _ _ ⟨ya, hya⟩ ↦ ⟨r • ya, by rw [map_smul, map_smul, hya]⟩) htop
    have hinj := (mono_iff_injective (c.ι.app k)).mp inferInstance; choose g hg using hmem
    exact ⟨k, ofHom { toFun := g
                      map_add' := fun a b ↦ hinj <| by rw [map_add, hg, hg, hg, map_add]
                      map_smul' := fun r a ↦ hinj <| by rw [map_smul, hg, hg, map_smul]; rfl },
      hom_ext <| LinearMap.ext fun z ↦ (hg z).symm⟩
  · refine ⟨i, 𝟙 i, ?_⟩
    change f₁ ≫ F.map (𝟙 i) = f₂ ≫ F.map (𝟙 i); rw [F.map_id, Category.comp_id, Category.comp_id]
    have hinj := (mono_iff_injective (c.ι.app i)).mp inferInstance
    exact hom_ext <| LinearMap.ext fun z ↦
      hinj (congrArg (fun g : M ⟶ c.pt ↦ g.hom z) (show f₁ ≫ c.ι.app i = f₂ ≫ c.ι.app i from h₁₂))

/-- Directed diagram of finitely generated `R`-submodules of `M : SemimoduleCat.{u} R`. -/
def fgSubmoduleDiagram (M : SemimoduleCat.{u} R) :
    { P : Submodule R M // P.FG } ⥤ SemimoduleCat.{u} R where
  obj P := of R P.val
  map h := ofHom (Submodule.inclusion (leOfHom h))
  map_id _ := hom_ext <| LinearMap.ext fun _ ↦ rfl
  map_comp _ _ := hom_ext <| LinearMap.ext fun _ ↦ rfl

/-- Transition morphisms of `fgSubmoduleDiagram M` are monomorphisms. -/
instance instMonoFgSubmoduleDiagramMap (M : SemimoduleCat.{u} R)
    {P Q : { P : Submodule R M // P.FG }} (h : P ⟶ Q) : Mono ((fgSubmoduleDiagram M).map h) :=
  (mono_iff_injective _).mpr (Submodule.inclusion_injective (leOfHom h))

/-- Canonical cocone on `fgSubmoduleDiagram M` with apex `M` and submodule inclusions as legs. -/
def fgSubmoduleCocone (M : SemimoduleCat.{u} R) : Cocone (fgSubmoduleDiagram M) where
  pt := M
  ι := { app := fun P ↦ ofHom P.val.subtype
         naturality := fun _ _ _ ↦ hom_ext <| LinearMap.ext fun _ ↦ rfl }

/-- Legs of `fgSubmoduleCocone M` are monomorphisms. -/
instance instMonoFgSubmoduleCoconeApp (M : SemimoduleCat.{u} R)
    (P : { P : Submodule R M // P.FG }) : Mono ((fgSubmoduleCocone M).ι.app P) :=
  (mono_iff_injective _).mpr P.val.injective_subtype

/-- `M` is the filtered colimit of its finitely generated submodules `fgSubmoduleDiagram M`. -/
noncomputable def fgSubmoduleCoconeIsColimit (M : SemimoduleCat.{u} R) :
    IsColimit (fgSubmoduleCocone M) :=
  isColimitOfReflects (forget (SemimoduleCat.{u} R)) <|
    Types.FilteredColimit.isColimitOf' _
      ((forget (SemimoduleCat.{u} R)).mapCocone (fgSubmoduleCocone M))
      (fun x : M ↦ ⟨⟨Submodule.span R {x}, Submodule.fg_span_singleton x⟩,
        ⟨x, Submodule.subset_span rfl⟩, rfl⟩)
      fun P _ _ hxy ↦ ⟨P, 𝟙 P, Subtype.ext hxy⟩

/-- Filtered-colimit-of-monomorphisms criterion for finite generation in `SemimoduleCat.{u} R`. -/
theorem finite_iff_preservesFilteredColimits_mono (M : SemimoduleCat.{u} R) :
    Module.Finite R M ↔
      ∀ {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ SemimoduleCat.{u} R)
        [∀ {i j : J} (u : i ⟶ j), Mono (F.map u)] {c : Cocone F}, IsColimit c →
        ∀ [∀ j : J, Mono (c.ι.app j)],
        Nonempty (IsColimit ((coyoneda.obj (op M)).mapCocone c)) := by
  refine ⟨fun _ {J} _ _ F _ {c} hc _ ↦ preservesColimit_coyoneda_of_finite_of_mono M F hc,
    fun H ↦ ?_⟩
  obtain ⟨hcM⟩ := H (fgSubmoduleDiagram M) (fgSubmoduleCoconeIsColimit M)
  obtain ⟨P, g, hg⟩ := Types.jointly_surjective_of_isColimit hcM (𝟙 M)
  have htop : (⊤ : Submodule R M) = P.val := le_antisymm
    (fun x _ ↦ (show (g.hom x).val =
        x from congrArg (fun k : M ⟶ M ↦ k.hom x) hg) ▸ (g.hom x).property)
    le_top
  exact ⟨htop ▸ P.property⟩

/-- The regular object `of R R` is finitely presentable (compact) in `SemimoduleCat.{u} R`. -/
theorem isFinitelyPresentable_self : IsFinitelyPresentable.{u} (of R R) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  let isoForget : coyoneda.obj (op (of R R)) ≅ forget (SemimoduleCat.{u} R) := NatIso.ofComponents
    (fun N ↦ { hom := TypeCat.ofHom fun f ↦ f.hom 1
               inv := TypeCat.ofHom fun n ↦ ofHom (LinearMap.toSpanSingleton R N n)
               hom_inv_id := by ext f; exact hom_ext <| LinearMap.ext_ring <| one_smul R (f.hom 1)
               inv_hom_id := by ext n; exact one_smul R n }) fun _ ↦ by ext; rfl
  exact ⟨fun _ _ _ ↦ preservesColimitsOfShape_of_natIso isoForget.symm⟩

/-- Every finite free object `of R (Fin n → R)` is finitely presentable in `SemimoduleCat.{u} R`. -/
theorem isFinitelyPresentable_piFin (n : ℕ) : IsFinitelyPresentable.{u} (of R (Fin n → R)) := by
  have : ∀ k : Discrete (Fin n),
      IsFinitelyPresentable.{u} ((Discrete.functor fun _ : Fin n ↦ of R R).obj k) :=
    fun ⟨_⟩ ↦ isFinitelyPresentable_self
  let fan : Cofan (fun _ : Fin n ↦ of R R) :=
    Cofan.mk (of R (Fin n → R)) fun i ↦ ofHom (LinearMap.single R (fun _ : Fin n ↦ R) i)
  have hfan : IsColimit fan := Cofan.IsColimit.mk fan
    (fun s ↦ ofHom (LinearMap.lsum R (fun _ : Fin n ↦ R) ℕ fun i ↦ (s.inj i).hom))
    (fun s i ↦ hom_ext <| LinearMap.ext fun r ↦
      LinearMap.lsum_piSingle (R := R) (φ := fun _ : Fin n ↦ R) ℕ (fun j ↦ (s.inj j).hom) i r)
    fun s m hm ↦ hom_ext <| LinearMap.pi_ext fun i r ↦
      (congrArg (fun k : of R R ⟶ s.pt ↦ k.hom r) (hm i)).trans
        (LinearMap.lsum_piSingle (R := R) (φ := fun _ : Fin n ↦ R) ℕ
          (fun j ↦ (s.inj j).hom) i r).symm
  exact isCardinalPresentable_of_isColimit' fan hfan Cardinal.aleph0
    (by rw [hasCardinalLT_aleph0_iff]; infer_instance)

/-- Compactness characterization: for `R: Type u` and
`M: SemimoduleCat.{u} R`, `Module.IsFinitelyPresented R M ↔ IsFinitelyPresentable.{u} M`. -/
theorem isFinitelyPresented_iff_isFinitelyPresentable (M : SemimoduleCat.{u} R) :
    Module.IsFinitelyPresented R M ↔ IsFinitelyPresentable.{u} M := by
  classical
  constructor
  · intro hfp
    obtain ⟨n, m, p, q, f, w, ⟨hc⟩⟩ := (Module.IsFinitelyPresented.iff_exists_coequalizer M).mp hfp
    have : ∀ k : WalkingParallelPair, IsFinitelyPresentable.{u} ((parallelPair p q).obj k) := by
      rintro (_ | _); exacts [isFinitelyPresentable_piFin m, isFinitelyPresentable_piFin n]
    exact isCardinalPresentable_of_isColimit' (Cofork.ofπ f w) hc Cardinal.aleph0
      (by rw [hasCardinalLT_aleph0_iff]; infer_instance)
  · intro hcomp
    have : IsFinitelyPresentable.{u} M := hcomp
    have hfin : Module.Finite R M := by
      rw [finite_iff_preservesFilteredColimits_mono]
      intro J _ _ F _ c hc _; exact ⟨isColimitOfPreserves (coyoneda.obj (op M)) hc⟩
    obtain ⟨s, hs⟩ := hfin; let n := s.card; let es : Fin n ≃ s := s.equivFin.symm
    let b : Module.Basis (Fin n) R (Fin n → R) := Pi.basisFun R (Fin n)
    let π : (Fin n → R) →ₗ[R] M := b.constr ℕ fun i ↦ (es i).val
    have hπ : Function.Surjective π := fun x ↦ by
      have hx : x ∈ (⊤ : Submodule R M) := trivial; rw [← hs] at hx
      exact Submodule.span_induction (p := fun x _ ↦ ∃ v : Fin n → R, π v = x)
        (fun z hz ↦ ⟨b (es.symm ⟨z, hz⟩), by simp [π]⟩) ⟨0, map_zero π⟩
        (fun _ _ _ _ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦ ⟨v₁ + v₂, by rw [map_add, hv₁, hv₂]⟩)
        (fun r _ _ ⟨v₁, hv₁⟩ ↦ ⟨r • v₁, by rw [map_smul, hv₁]⟩) hx
    let RelPair := { p : (Fin n → R) × (Fin n → R) // π p.1 = π p.2 }
    let conOf : Finset RelPair → ModuleCon R (Fin n → R) := fun t ↦
      ModuleCon.moduleConGen R fun x y ↦ ∃ p ∈ t, x = p.val.1 ∧ y = p.val.2
    let D : Finset RelPair ⥤ SemimoduleCat.{u} R :=
      { obj := fun t ↦ of R (conOf t).Quotient
        map := fun {t₁ t₂} h ↦ ofHom <| (conOf t₁).lift (conOf t₂).mkLinearMap fun _ _ hab ↦
          ((conOf t₂).mkLinearMap_eq_iff).mpr <|
            (ModuleCon.moduleConGen_mono fun _ _ ⟨p, hp, hx, hy⟩ ↦ ⟨p, leOfHom h hp, hx, hy⟩) hab
        map_id := fun _ ↦ hom_ext <| ModuleCon.hom_ext <| LinearMap.ext fun _ ↦ rfl
        map_comp := fun _ _ ↦ hom_ext <| ModuleCon.hom_ext <| LinearMap.ext fun _ ↦ rfl }
    let coconeD : Cocone D :=
      { pt := M
        ι := { app := fun _ ↦ ofHom <| ModuleCon.moduleConGenLift _ π
                 fun _ _ ⟨p, _, hx, hy⟩ ↦ hx ▸ hy ▸ p.property
               naturality := fun _ _ _ ↦
                 hom_ext <| ModuleCon.hom_ext <| LinearMap.ext fun _ ↦ rfl } }
    have hcolimD : IsColimit coconeD := isColimitOfReflects (forget (SemimoduleCat.{u} R)) <|
      Types.FilteredColimit.isColimitOf' _ ((forget (SemimoduleCat.{u} R)).mapCocone coconeD)
        (fun x : M ↦ let ⟨v, hv⟩ := hπ x; ⟨∅, (conOf ∅).mkLinearMap v, hv.symm⟩)
        fun t q₁ q₂ hq ↦ by
          obtain ⟨v₁, rfl⟩ := (conOf t).mkLinearMap_surjective q₁
          obtain ⟨v₂, rfl⟩ := (conOf t).mkLinearMap_surjective q₂
          let p₀ : RelPair := ⟨(v₁, v₂), hq⟩
          exact ⟨insert p₀ t, homOfLE (Finset.subset_insert p₀ t),
            ((conOf (insert p₀ t)).mkLinearMap_eq_iff).mpr
              (ModuleCon.le_moduleConGen ⟨p₀, Finset.mem_insert_self p₀ t, rfl, rfl⟩)⟩
    obtain ⟨t₀, σ, hσ⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hcolimD (𝟙 M)
    have h_eq : ∀ i : Fin n, ∃ (t' : Finset RelPair) (ht' : t₀ ⊆ t'),
        (D.map (homOfLE ht')).hom (σ.hom (π (b i))) = (conOf t').mkLinearMap (b i) := fun i ↦ by
      have hi : (coconeD.ι.app t₀).hom (σ.hom (π (b i))) =
          (coconeD.ι.app t₀).hom ((conOf t₀).mkLinearMap (b i)) :=
        congrArg (fun k : M ⟶ M ↦ k.hom (π (b i))) hσ
      have hcT := isColimitOfPreserves (forget (SemimoduleCat.{u} R)) hcolimD
      obtain ⟨t', f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcT
        (σ.hom (π (b i))) ((conOf t₀).mkLinearMap (b i))).mp hi
      exact ⟨t', leOfHom f, hf⟩
    choose tᵢ htᵢ hbi using h_eq
    let tStar : Finset RelPair := t₀ ∪ Finset.univ.biUnion tᵢ
    have ht₀ : t₀ ⊆ tStar := Finset.subset_union_left
    let σStar : M ⟶ of R (conOf tStar).Quotient := σ ≫ D.map (homOfLE ht₀)
    have hproj_sec : σStar ≫ coconeD.ι.app tStar = 𝟙 M := by
      dsimp only [σStar]; rw [Category.assoc, coconeD.w, hσ]
    have hsec_π : σStar.hom.comp π = (conOf tStar).mkLinearMap := b.ext fun i ↦ by
      have hi_sub : tᵢ i ⊆ tStar :=
        (Finset.subset_biUnion_of_mem tᵢ (Finset.mem_univ i)).trans Finset.subset_union_right
      change (σ ≫ D.map (homOfLE ht₀)).hom (π (b i)) = (conOf tStar).mkLinearMap (b i)
      rw [show homOfLE ht₀ = homOfLE (htᵢ i) ≫ homOfLE hi_sub from Subsingleton.elim _ _,
        D.map_comp]
      change (D.map (homOfLE hi_sub)).hom ((D.map (homOfLE (htᵢ i))).hom (σ.hom (π (b i)))) = _
      rw [hbi i]; rfl
    have hsec_proj : (coconeD.ι.app tStar ≫ σStar) = 𝟙 (of R (conOf tStar).Quotient) :=
      hom_ext <| ModuleCon.hom_ext <| LinearMap.ext fun v ↦ DFunLike.congr_fun hsec_π v
    let m := tStar.card; let et : Fin m ≃ tStar := tStar.equivFin.symm
    let u : Fin m → (Fin n → R) := fun j ↦ (et j).val.val.1
    let v : Fin m → (Fin n → R) := fun j ↦ (et j).val.val.2
    let cFin := ModuleCon.moduleConGen R fun x y ↦ ∃ j, x = u j ∧ y = v j
    have hcon_eq : cFin = conOf tStar := le_antisymm
      (ModuleCon.moduleConGen_le.mpr fun _ _ ⟨j, hx, hy⟩ ↦
        ModuleCon.le_moduleConGen ⟨(et j).val, (et j).property, hx, hy⟩)
      (ModuleCon.moduleConGen_le.mpr fun _ _ ⟨p, hp, hx, hy⟩ ↦
        ModuleCon.le_moduleConGen ⟨et.symm ⟨p, hp⟩, by simp [u, hx], by simp [v, hy]⟩)
    let eStar : (conOf tStar).Quotient ≃ₗ[R] M :=
      ({ hom := coconeD.ι.app tStar, inv := σStar
         hom_inv_id := hsec_proj, inv_hom_id := hproj_sec } :
        of R (conOf tStar).Quotient ≅ M).toLinearEquivₛ
    let eCongr : cFin.Quotient ≃ₗ[R] (conOf tStar).Quotient := LinearEquiv.ofLinearMap
      (cFin.lift (conOf tStar).mkLinearMap fun _ _ h ↦
        ((conOf tStar).mkLinearMap_eq_iff).mpr (by rwa [← hcon_eq]))
      ((conOf tStar).lift cFin.mkLinearMap fun _ _ h ↦
        (cFin.mkLinearMap_eq_iff).mpr (by rwa [hcon_eq]))
      (ModuleCon.hom_ext <| LinearMap.ext fun _ ↦ rfl)
      (ModuleCon.hom_ext <| LinearMap.ext fun _ ↦ rfl)
    exact ⟨⟨n, m, u, v, ⟨eCongr.trans eStar⟩⟩⟩
end CompactObjects

/-! ### Monoidal Closed Structure on `SemimoduleCat.{u} R` -/

section MonoidalClosed
open MonoidalCategory
open scoped TensorProduct
variable {R : Type u} [CommSemiring R]
/-- Internal hom functor `SemimoduleCat.{u} R ⥤ SemimoduleCat.{u} R` sending `N` to
`of R (M →ₗ[R] N)`. -/
@[simps! obj] def internalHom (M : SemimoduleCat.{u} R) :
    SemimoduleCat.{u} R ⥤ SemimoduleCat.{u} R where
  obj N := of R (M →ₗ[R] N)
  map f := ofHom (LinearMap.llcomp R M _ _ f.hom)
  map_id _ := hom_ext <| LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_comp _ _ := hom_ext <| LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

theorem internalHom_obj_def (M N : SemimoduleCat.{u} R) :
    (internalHom M).obj N = of R (M →ₗ[R] N) := rfl

@[simp] theorem internalHom_map_apply {M N P : SemimoduleCat.{u} R} (f : N ⟶ P) (g : M →ₗ[R] N)
    (m : M) : DFunLike.coe (F := M →ₗ[R] P) (((internalHom M).map f).hom g) m = f.hom (g m) := rfl

/-- Natural hom-set bijection `(M ⊗ N ⟶ P) ≃ (N ⟶ (internalHom M).obj P)`. -/
def monoidalClosedHomEquiv (M N P : SemimoduleCat.{u} R) :
    ((tensorLeft M).obj N ⟶ P) ≃ (N ⟶ (internalHom M).obj P) where
  toFun f := ofHom <| LinearMap.compr₂ (TensorProduct.mk R N M) ((β_ N M).hom ≫ f).hom
  invFun f := (β_ M N).hom ≫ ofHom (TensorProduct.lift (show N →ₗ[R] M →ₗ[R] P from f.hom))
  left_inv _ := hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
  right_inv _ := hom_ext <| LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

@[simp] theorem monoidalClosedHomEquiv_apply (M N P : SemimoduleCat.{u} R) (f : M ⊗ N ⟶ P) (n : N)
    (m : M) : dsimp% DFunLike.coe (F := M →ₗ[R] P) ((monoidalClosedHomEquiv M N P f).hom n) m =
      f.hom (m ⊗ₜ[R] n) := rfl

@[simp] theorem monoidalClosedHomEquiv_symm_tmul (M N P : SemimoduleCat.{u} R)
    (g : N ⟶ (internalHom M).obj P) (m : M) (n : N) :
    dsimp% ((monoidalClosedHomEquiv M N P).symm g).hom (m ⊗ₜ[R] n) =
      DFunLike.coe (F := M →ₗ[R] P) (g.hom n) m := rfl

/-- Closed symmetric monoidal structure on `SemimoduleCat.{u} R` over any `[CommSemiring R]`. -/
instance instMonoidalClosed : MonoidalClosed (SemimoduleCat.{u} R) where
  closed M := { rightAdj := internalHom M
                adj := Adjunction.mkOfHomEquiv
                  { homEquiv := fun N P ↦ monoidalClosedHomEquiv M N P
                    homEquiv_naturality_left_symm := fun _ _ ↦
                      hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
                    homEquiv_naturality_right := fun _ _ ↦
                      hom_ext <| LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl } }

/-- Object action of the internal hom `(ihom M).obj N = of R (M →ₗ[R] N)`. -/
@[simp] theorem ihom_obj (M N : SemimoduleCat.{u} R) : (ihom M).obj N = of R (M →ₗ[R] N) := rfl

@[simp] theorem ihom_map_apply {M N P : SemimoduleCat.{u} R} (f : N ⟶ P) (g : M →ₗ[R] N) (m : M) :
    dsimp% DFunLike.coe (F := M →ₗ[R] P) (((ihom M).map f).hom g) m = f.hom (g m) := rfl

/-- Pointwise formula for currying `f : M ⊗ N ⟶ P` in `SemimoduleCat.{u} R`. -/
@[simp] theorem monoidalClosed_curry {M N P : SemimoduleCat.{u} R} (f : M ⊗ N ⟶ P) (y : N)
    (x : M) :
    dsimp% DFunLike.coe (F := M →ₗ[R] P) ((MonoidalClosed.curry f).hom y) x =
      f.hom (x ⊗ₜ[R] y) := rfl

/-- Action of `MonoidalClosed.uncurry f` on pure tensors `x ⊗ₜ[R] y` in `SemimoduleCat.{u} R`. -/
@[simp] theorem monoidalClosed_uncurry {M N P : SemimoduleCat.{u} R}
    (f : N ⟶ M ⟶[SemimoduleCat.{u} R] P) (x : M) (y : N) :
    (MonoidalClosed.uncurry f).hom (x ⊗ₜ[R] y) =
      DFunLike.coe (F := M →ₗ[R] P) (f.hom y) x := rfl

@[simp] theorem ihom_ev_app_tmul (M N : SemimoduleCat.{u} R) (m : M) (g : M →ₗ[R] N) :
    dsimp% ((ihom.ev M).app N).hom (m ⊗ₜ[R] g) = g m := by
  rw [← MonoidalClosed.uncurry_id_eq_ev]; exact monoidalClosed_uncurry (𝟙 _) m g

/-- Explicit formula for the evaluation counit `(ihom.ev M).app N : M ⊗ Hom_R(M, N) ⟶ N`. -/
theorem ihom_ev_app (M N : SemimoduleCat.{u} R) :
    (ihom.ev M).app N =
      ofHom (TensorProduct.lift (LinearMap.id : (M →ₗ[R] N) →ₗ[R] M →ₗ[R] N).flip) :=
  hom_ext <| TensorProduct.ext' fun m g ↦ ihom_ev_app_tmul M N m g

/-- Explicit formula for the coevaluation unit `(ihom.coev M).app N : N ⟶ Hom_R(M, M ⊗ N)`. -/
@[simp] theorem ihom_coev_app (M N : SemimoduleCat.{u} R) :
    (ihom.coev M).app N = ofHom (TensorProduct.mk R M N).flip := rfl
end MonoidalClosed

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses
/-- Active positive witness: `ℕ × ℕ` is finitely presented over `ℕ` (`Module.IsFinitelyPresented`),
nontrivial, and compact in `SemimoduleCat.{0} ℕ`. -/
theorem exists_nontrivial_isFinitelyPresented_nat :
    ∃ M : SemimoduleCat.{0} ℕ, Nontrivial M ∧ Module.IsFinitelyPresented ℕ M ∧
      IsFinitelyPresentable.{0} M :=
  ⟨of ℕ (Fin 2 → ℕ), inferInstance, inferInstance, isFinitelyPresentable_piFin 2⟩

/-- Negative witness: `ℕ →₀ ℕ` is NOT finitely presented over `ℕ` (nor compact in
`SemimoduleCat.{0} ℕ`). -/
theorem exists_nontrivial_not_isFinitelyPresented_nat :
    ∃ M : SemimoduleCat.{0} ℕ, Nontrivial M ∧ ¬ Module.IsFinitelyPresented ℕ M ∧
      ¬ IsFinitelyPresentable.{0} M := by
  have hnotfp : ¬ Module.IsFinitelyPresented ℕ (ℕ →₀ ℕ) := fun hfp ↦ by
    have : Module.IsFinitelyPresented ℕ (ℕ →₀ ℕ) := hfp
    exact Infinite.not_finite
      (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℕ) (ι := ℕ)))
  exact ⟨of ℕ (ℕ →₀ ℕ), inferInstance, hnotfp,
    mt (isFinitelyPresented_iff_isFinitelyPresentable (of ℕ (ℕ →₀ ℕ))).mpr hnotfp⟩

/-- Non-vacuity witness for the internal hom in `SemimoduleCat.{0} ℕ`. -/
theorem nontrivial_ihom_nat : Nontrivial ((ihom (of ℕ ℕ)).obj (of ℕ ℕ)) :=
  ⟨⟨(LinearMap.id : ℕ →ₗ[ℕ] ℕ), (0 : ℕ →ₗ[ℕ] ℕ), fun h ↦
    one_ne_zero (DFunLike.congr_fun (F := ℕ →ₗ[ℕ] ℕ) h 1)⟩⟩
end Witnesses

end SemimoduleCat
