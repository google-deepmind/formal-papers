/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.TangentCategory.DifferentialBundle
public import PaperLib.CategoryTheory.Monoidal.TangentCategory.DisplaySystem

/-!
# Display Differential Bundles, Pullbacks, and the Dual Bundle Category

This module formalizes **display differential bundles** ($\mathrm{DBun}_D(C)$), **pullbacks of
display differential bundles**, and the **dual category of display differential bundles**
($\mathrm{DBun}_D^\circ(C)$) relative to a tangent display system `D` in a tangent category `C`,
following Cockett–Cruttwell (2018) and Cruttwell–Lemay (2024). All results are proved under
standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.Hom`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.instCategory`, and forgetful
  functors (`DisplayDifferentialBundle.toPreDifferentialBundleFunctor`, `toLiftFunctor`,
  `totalFunctor`, `baseFunctor`).
* `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.toDifferentialBundle`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.toDifferentialBundleFunctor`,
  `PaperLib.CategoryTheory.TangentCategory.tangentDisplayDifferentialBundle`,
  `PaperLib.CategoryTheory.TangentCategory.tangentDisplayDifferentialBundleFunctor`,
  `PaperLib.CategoryTheory.TangentCategory.trivialDisplayDifferentialBundle`,
  `PaperLib.CategoryTheory.TangentCategory.trivialDisplayDifferentialBundleFunctor`.
* `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.pbObj`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.pullback`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.pullbackZero`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.pullbackLift`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.pullbackMap`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.pullbackLiftHom`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.pullbackIdIso`.
* `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.Hom`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.Hom.ofProjComm`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.compLift`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.instCategory`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.baseFunctor`.

## Main results

* `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.ext`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.hom_ext`, and faithfulness,
  fullness, and isomorphism reflection of the forgetful functors to pre-differential bundles,
  lifts, and total objects.
* `PaperLib.CategoryTheory.TangentCategory`:
  `hasWidePullback_of_isTangentDisplayClass`, `preservesWidePullback_of_isTangentDisplayClass`,
  `DisplayDifferentialBundle.zero_liftMap`, `DisplayDifferentialBundle.liftMap_map_proj`,
  `tangentDisplayDifferentialBundleFunctor_comp_baseFunctor`,
  `trivialDisplayDifferentialBundleFunctor_comp_baseFunctor`.
* `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.isPullback_pb`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.pbFst_mem`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.preserves_pb`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.pullbackLift_coassoc`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.isNonSingular_pullback`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.existsUnique_pullbackLiftHom`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.instIsIsoPullbackMap`.
* `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.Hom.back_proj`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.Hom.back_zero`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.pullback_eq`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.Hom.ext`.

## References

* J. R. B. Cockett and G. S. H. Cruttwell, *Differential bundles and fibrations for tangent
  categories*, Cah. Topol. Géom. Différ. Catég. 59 (2018), 10–92.
* G. S. H. Cruttwell and J.-S. P. Lemay, *Reverse Tangent Categories*, 32nd EACSL Annual
  Conference on Computer Science Logic (CSL 2024), LIPIcs, Vol. 288, pp. 21:1–21:21, 2024,
  doi:10.4230/LIPIcs.CSL.2024.21.
* Davide Barbarossa, *An excursion into Dialectica and Differentiation*, arXiv:2410.22494 (2024)
  (source licensed under CC BY 4.0).

## Tags

tangent category, display system, differential bundle, pullback, dual bundle category
-/

public section

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.TangentCategory
open PaperLib.CategoryTheory.Functor (iter)

namespace PaperLib.CategoryTheory.TangentCategory

noncomputable section

section DisplayBundleCore

/-- A *display differential bundle* relative to `D : MorphismProperty C` in a tangent category `C`
is a pre-differential bundle whose underlying lift is non-singular and whose bundle projection
lies in `D`. -/
@[ext]
structure DisplayDifferentialBundle (C : Type u) [Category.{v} C] [TangentCategory C]
    (D : MorphismProperty C) : Type max u v extends PreDifferentialBundle C where
  /-- Non-singularity of the underlying lift `toLift`. -/
  isNonSingular : toLift.IsNonSingular
  /-- Membership of the bundle projection in the display class `D`. -/
  proj_mem : D proj

namespace DisplayDifferentialBundle

variable {C : Type u} [Category.{v} C] [TangentCategory C] {D : MorphismProperty C}

/-- Non-singularity of the underlying lift of any `DisplayDifferentialBundle`. -/
instance instIsNonSingular (E : DisplayDifferentialBundle C D) :
    E.toPreDifferentialBundle.toLift.IsNonSingular := E.isNonSingular

/-- A morphism of display differential bundles is a morphism of underlying pre-differential
bundles. -/
abbrev Hom (E F : DisplayDifferentialBundle C D) : Type v :=
  PreDifferentialBundle.Hom E.toPreDifferentialBundle F.toPreDifferentialBundle

/-- Category structure on `DisplayDifferentialBundle C D`. -/
instance instCategory : Category.{v} (DisplayDifferentialBundle C D) where
  Hom := Hom
  id E := CategoryStruct.id (obj := PreDifferentialBundle C) E.toPreDifferentialBundle
  comp {E F G} (φ : Hom E F) (ψ : Hom F G) : Hom E G :=
    CategoryStruct.comp (obj := PreDifferentialBundle C) φ ψ
  id_comp φ := PreDifferentialBundle.Hom.ext (Category.id_comp φ.f)
  comp_id φ := PreDifferentialBundle.Hom.ext (Category.comp_id φ.f)
  assoc φ ψ χ := PreDifferentialBundle.Hom.ext (Category.assoc φ.f ψ.f χ.f)

/-- Extensionality for morphisms in `DisplayDifferentialBundle C D` via their total-space maps. -/
@[ext] theorem hom_ext {E F : DisplayDifferentialBundle C D} {φ ψ : E ⟶ F} (h : φ.f = ψ.f) :
    φ = ψ := PreDifferentialBundle.Hom.ext h

theorem id_def (E : DisplayDifferentialBundle C D) :
    (𝟙 E : E ⟶ E) = 𝟙 E.toPreDifferentialBundle := rfl

@[simp, grind =] theorem id_f (E : DisplayDifferentialBundle C D) :
    (𝟙 E : E ⟶ E).f = 𝟙 E.total := rfl

@[simp, grind =] theorem comp_f {E F G : DisplayDifferentialBundle C D} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ).f = φ.f ≫ ψ.f := rfl

@[simp, grind =] theorem id_baseHom (E : DisplayDifferentialBundle C D) :
    (𝟙 E : E ⟶ E).baseHom = 𝟙 E.base :=
  PreDifferentialBundle.id_baseHom E.toPreDifferentialBundle

@[simp, grind =] theorem comp_baseHom {E F G : DisplayDifferentialBundle C D}
    (φ : E ⟶ F) (ψ : F ⟶ G) : (φ ≫ ψ).baseHom = φ.baseHom ≫ ψ.baseHom :=
  PreDifferentialBundle.comp_baseHom φ ψ

private theorem isIso_of_isIso_f {E F : DisplayDifferentialBundle C D} (φ : E ⟶ F) [IsIso φ.f] :
    IsIso φ :=
  ⟨⟨{ f := inv φ.f
      lift_comm := by
        rw [IsIso.eq_inv_comp, ← PreDifferentialBundle.Hom.lift_comm_assoc, ← T.map_comp]; simp },
    hom_ext (IsIso.hom_inv_id φ.f), hom_ext (IsIso.inv_hom_id φ.f)⟩⟩

variable (C D) in
/-- The forgetful functor `DisplayDifferentialBundle C D ⥤ PreDifferentialBundle C`. -/
@[expose] def toPreDifferentialBundleFunctor :
    DisplayDifferentialBundle C D ⥤ PreDifferentialBundle C where
  obj E := E.toPreDifferentialBundle
  map φ := φ

theorem toPreDifferentialBundleFunctor_def : toPreDifferentialBundleFunctor C D =
    { obj := fun E ↦ E.toPreDifferentialBundle, map := fun φ ↦ φ } := rfl
@[simp] theorem toPreDifferentialBundleFunctor_obj (E : DisplayDifferentialBundle C D) :
    (toPreDifferentialBundleFunctor C D).obj E = E.toPreDifferentialBundle := rfl
@[simp] theorem toPreDifferentialBundleFunctor_map {E F : DisplayDifferentialBundle C D}
    (φ : E ⟶ F) : (toPreDifferentialBundleFunctor C D).map φ = φ := rfl

instance instFaithfulToPreDifferentialBundleFunctor :
    (toPreDifferentialBundleFunctor C D).Faithful where
  map_injective h := hom_ext (congrArg PreDifferentialBundle.Hom.f h)

instance instFullToPreDifferentialBundleFunctor :
    (toPreDifferentialBundleFunctor C D).Full where
  map_surjective φ := ⟨φ, rfl⟩

instance instReflectsIsomorphismsToPreDifferentialBundleFunctor :
    (toPreDifferentialBundleFunctor C D).ReflectsIsomorphisms where
  reflects {_ _} φ h :=
    let _ : @IsIso (PreDifferentialBundle C) PreDifferentialBundle.instCategory _ _ φ := h
    @isIso_of_isIso_f C _ _ D _ _ φ ((PreDifferentialBundle.totalFunctor C).map_isIso (φ : _ ⟶ _))

variable (C D) in
/-- The forgetful functor `DisplayDifferentialBundle C D ⥤ Lift C`. -/
@[expose] def toLiftFunctor : DisplayDifferentialBundle C D ⥤ Lift C where
  obj E := E.toLift
  map φ := φ.toLiftHom

theorem toLiftFunctor_def :
    toLiftFunctor C D = { obj := fun E ↦ E.toLift, map := fun φ ↦ φ.toLiftHom } := rfl
@[simp] theorem toLiftFunctor_obj (E : DisplayDifferentialBundle C D) :
    (toLiftFunctor C D).obj E = E.toLift := rfl
@[simp] theorem toLiftFunctor_map {E F : DisplayDifferentialBundle C D} (φ : E ⟶ F) :
    (toLiftFunctor C D).map φ = φ.toLiftHom := rfl
theorem toLiftFunctor_eq_comp : toLiftFunctor C D =
    toPreDifferentialBundleFunctor C D ⋙ PreDifferentialBundle.toLiftFunctor C := rfl

instance instFaithfulToLiftFunctor : (toLiftFunctor C D).Faithful where
  map_injective h := hom_ext (congrArg WeakComonad.Coalgebra.Hom.f h)

instance instFullToLiftFunctor : (toLiftFunctor C D).Full where
  map_surjective ψ := ⟨PreDifferentialBundle.Hom.ofLiftHom ψ, WeakComonad.Coalgebra.Hom.ext rfl⟩

instance instReflectsIsomorphismsToLiftFunctor : (toLiftFunctor C D).ReflectsIsomorphisms where
  reflects {_ _} φ h :=
    let _ : IsIso φ.toLiftHom := h
    @isIso_of_isIso_f C _ _ D _ _ φ ((Lift.forget C).map_isIso φ.toLiftHom)

variable (C D) in
/-- The forgetful functor `DisplayDifferentialBundle C D ⥤ C` to total objects. -/
@[expose] def totalFunctor : DisplayDifferentialBundle C D ⥤ C where
  obj E := E.total
  map φ := φ.f

theorem totalFunctor_def :
    totalFunctor C D = { obj := fun E ↦ E.total, map := fun φ ↦ φ.f } := rfl
@[simp] theorem totalFunctor_obj (E : DisplayDifferentialBundle C D) :
    (totalFunctor C D).obj E = E.total := rfl
@[simp] theorem totalFunctor_map {E F : DisplayDifferentialBundle C D} (φ : E ⟶ F) :
    (totalFunctor C D).map φ = φ.f := rfl
theorem totalFunctor_eq_comp : totalFunctor C D =
    toPreDifferentialBundleFunctor C D ⋙ PreDifferentialBundle.totalFunctor C := rfl

instance instFaithfulTotalFunctor : (totalFunctor C D).Faithful where
  map_injective h := hom_ext h

instance instReflectsIsomorphismsTotalFunctor : (totalFunctor C D).ReflectsIsomorphisms where
  reflects {_ _} φ h := let _ : IsIso φ.f := h; isIso_of_isIso_f φ

variable (C D) in
/-- The forgetful functor `DisplayDifferentialBundle C D ⥤ C` to base objects. -/
@[expose] def baseFunctor : DisplayDifferentialBundle C D ⥤ C where
  obj E := E.base
  map φ := φ.baseHom

theorem baseFunctor_def :
    baseFunctor C D = { obj := fun E ↦ E.base, map := fun φ ↦ φ.baseHom } := rfl
@[simp] theorem baseFunctor_obj (E : DisplayDifferentialBundle C D) :
    (baseFunctor C D).obj E = E.base := rfl
@[simp] theorem baseFunctor_map {E F : DisplayDifferentialBundle C D} (φ : E ⟶ F) :
    (baseFunctor C D).map φ = φ.baseHom := rfl
theorem baseFunctor_eq_comp : baseFunctor C D =
    toPreDifferentialBundleFunctor C D ⋙ PreDifferentialBundle.baseFunctor C := rfl

/-- For any display differential bundle `E`, the zero section intertwines `E.liftMap` with
`zero`. -/
@[reassoc] theorem zero_liftMap (E : DisplayDifferentialBundle C D) :
    E.zero ≫ E.liftMap = E.zero ≫ zero.app E.total := by
  have hu : (E.zero ≫ zero.app E.total) ≫ Lift.liftIdemp E.toLift =
      (E.zero ≫ zero.app E.total) ≫ Lift.freeIdemp E.toLift := by
    rw [Lift.liftIdemp_eq, Lift.freeIdemp_eq, ← T.map_comp, ← E.proj_zero]
    have hz := zero.naturality (E.proj ≫ E.zero); dsimp at hz
    rw [Category.assoc, ← hz, ← Category.assoc, E.zero_proj_assoc, Category.assoc, zero_proj_assoc]
  let l : E.base ⟶ E.total :=
    (Lift.isLimitNonSingularFork E.toLift).lift (Fork.ofι (E.zero ≫ zero.app E.total) hu)
  have hl : l ≫ E.liftMap = E.zero ≫ zero.app E.total :=
    (Lift.isLimitNonSingularFork E.toLift).fac (Fork.ofι (E.zero ≫ zero.app E.total) hu)
      WalkingParallelPair.zero
  have h1 : (l ≫ E.liftMap) ≫ T.map E.liftMap =
      (E.zero ≫ E.liftMap) ≫ zero.app (T.obj E.total) := by
    have hz := zero.naturality E.liftMap; dsimp at hz
    rw [hl, Category.assoc, ← hz, ← Category.assoc]
  have h2 : (l ≫ E.liftMap) ≫ T.map E.liftMap =
      (E.zero ≫ zero.app E.total) ≫ zero.app (T.obj E.total) := by
    rw [Category.assoc, ← E.liftMap_coassoc, ← Category.assoc, hl, Category.assoc,
      zero_ℓ_eq E.total, Category.assoc]
  simpa only [Category.assoc, zero_proj, Category.comp_id] using
    congrArg (· ≫ p.app (T.obj E.total)) (h1.symm.trans h2)

/-- For any display differential bundle `E`, `E.liftMap` projects along `T.map E.proj` to
`E.proj ≫ zero.app E.base`. -/
@[reassoc] theorem liftMap_map_proj (E : DisplayDifferentialBundle C D) :
    E.liftMap ≫ T.map E.proj = E.proj ≫ zero.app E.base := by
  have h := congrArg (· ≫ T.map E.proj) E.liftMap_map_proj_zero
  rw [Category.assoc, ← T.map_comp, Category.assoc, E.zero_proj, Category.comp_id] at h
  have hz := zero.naturality E.proj; dsimp at hz
  rw [h, Category.assoc, Category.assoc, ← Category.assoc E.zero, E.zero_liftMap, Category.assoc,
    ← hz, E.zero_proj_assoc]

end DisplayDifferentialBundle

end DisplayBundleCore

section WidePullbacksAndDifferentialBundle

variable {C : Type u} [Category.{v} C] [TangentCategory C]

private def widePowerCone {D : MorphismProperty C} [IsTangentDisplayClass D]
    {B X : C} {q : X ⟶ B} (hq : D q) : ∀ n : ℕ, WidePullbackCone (fun _ : Fin n ↦ q)
  | 0 => WidePullbackCone.mk (𝟙 B) Fin.elim0 fun i ↦ Fin.elim0 i
  | n + 1 =>
    let cn := widePowerCone hq n
    let _ : HasPullback q cn.base := D.hasPullback cn.base hq
    WidePullbackCone.mk (pullback.fst q cn.base ≫ q)
      (Fin.cases (pullback.fst q cn.base) fun i ↦ pullback.snd q cn.base ≫ cn.π i)
      (Fin.cases rfl fun i ↦ by
        simp only [Fin.cases_succ, Category.assoc, cn.condition]; exact pullback.condition.symm)

private def isLimitMapWidePowerCone {D : MorphismProperty C} [IsTangentDisplayClass D]
    {B X : C} {q : X ⟶ B} (hq : D q) (k : ℕ) :
    ∀ n : ℕ, IsLimit ((iter T k).mapCone (widePowerCone hq n))
  | 0 =>
    { lift := fun s ↦ s.π.app none
      fac := fun s j ↦ by
        cases j with
        | none =>
          have hπ : ((iter T k).mapCone (widePowerCone hq 0)).π.app none =
              𝟙 ((iter T k).obj B) := (iter T k).map_id B
          exact (congrArg (s.π.app none ≫ ·) hπ).trans (Category.comp_id _)
        | some i => exact Fin.elim0 i
      uniq := fun s m hm ↦ by
        have hπ : ((iter T k).mapCone (widePowerCone hq 0)).π.app none =
            𝟙 ((iter T k).obj (widePowerCone hq 0).pt) := (iter T k).map_id _
        exact (Category.comp_id m).symm.trans ((congrArg (m ≫ ·) hπ.symm).trans (hm none)) }
  | n + 1 => by
    let cn := widePowerCone hq n
    let ih := isLimitMapWidePowerCone hq k n
    let _ : HasPullback q cn.base := D.hasPullback cn.base hq
    let sq : IsPullback (pullback.fst q cn.base) (pullback.snd q cn.base) q cn.base :=
      IsPullback.of_hasPullback q cn.base
    let sqk := IsTangentDisplayClass.preserves_isPullback hq sq k
    refine
      { lift := fun s ↦
          let sN : Cone (WidePullbackShape.wideCospan B (fun _ : Fin n ↦ X) (fun _ ↦ q) ⋙
              iter T k) :=
            { pt := s.pt
              π :=
                { app := fun | none => s.π.app none | some i => s.π.app (some i.succ)
                  naturality := fun {j j'} f ↦ by
                    cases f with
                    | id j =>
                      rw [WidePullbackShape.hom_id, CategoryTheory.Functor.map_id,
                        CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
                    | term i => simpa using (s.w (WidePullbackShape.Hom.term i.succ)).symm } }
          sqk.lift (s.π.app (some 0)) (ih.lift sN) (by
            have h0 : s.π.app (some 0) ≫ (iter T k).map q = s.π.app none := by
              simpa using s.w (WidePullbackShape.Hom.term 0)
            exact h0.trans (ih.fac sN none).symm)
        fac := fun s j ↦ by
          cases j with
          | none =>
            change _ ≫ (iter T k).map (pullback.fst q cn.base ≫ q) = s.π.app none
            rw [(iter T k).map_comp, sqk.lift_fst_assoc]
            simpa using s.w (WidePullbackShape.Hom.term 0)
          | some i =>
            refine Fin.cases ?_ (fun i' ↦ ?_) i
            · change _ ≫ (iter T k).map (pullback.fst q cn.base) = _
              exact sqk.lift_fst _ _ _
            · change _ ≫ (iter T k).map (pullback.snd q cn.base ≫ cn.π i') = _
              rw [(iter T k).map_comp, sqk.lift_snd_assoc]; exact ih.fac _ (some i')
        uniq := fun s m hm ↦ by
          let m' : s.pt ⟶ (iter T k).obj (pullback q cn.base) := m
          change m' = _
          apply sqk.hom_ext
          · rw [sqk.lift_fst]; exact hm (some 0)
          · rw [sqk.lift_snd]; apply ih.hom_ext
            rintro (_ | i')
            · rw [ih.fac _ none]
              have hhm := hm none
              change (m' ≫ (iter T k).map (pullback.snd q cn.base)) ≫ (iter T k).map cn.base =
                s.π.app none
              rw [Category.assoc, ← (iter T k).map_comp, ← sq.w]
              exact hhm
            · rw [ih.fac _ (some i')]
              have hhm := hm (some i'.succ)
              change (m' ≫ (iter T k).map (pullback.snd q cn.base)) ≫
                  (iter T k).map (cn.π i') =
                s.π.app (some i'.succ)
              rw [Category.assoc, ← (iter T k).map_comp]
              exact hhm }

/-- Any morphism `q : X ⟶ B` in a tangent display system `D` admits `n`-fold fibered pullback
powers for every `n : ℕ`. -/
theorem hasWidePullback_of_isTangentDisplayClass {D : MorphismProperty C}
    [IsTangentDisplayClass D] {B X : C} {q : X ⟶ B} (hq : D q) (n : ℕ) :
    HasWidePullback B (fun _ : Fin n ↦ X) (fun _ ↦ q) :=
  let h0 : IsLimit (widePowerCone hq n) :=
    (IsLimit.equivOfNatIsoOfIso (Functor.rightUnitor _) ((iter T 0).mapCone (widePowerCone hq n))
      (widePowerCone hq n) (Cone.ext (Iso.refl _) fun j ↦ by simp))
      (isLimitMapWidePowerCone hq 0 n)
  ⟨⟨widePowerCone hq n, h0⟩⟩

/-- Every iterate `iter T k` preserves the `n`-fold fibered pullback power of `q ∈ D`. -/
theorem preservesWidePullback_of_isTangentDisplayClass {D : MorphismProperty C}
    [IsTangentDisplayClass D] {B X : C} {q : X ⟶ B} (hq : D q) (n k : ℕ) :
    PreservesLimit (WidePullbackShape.wideCospan B (fun _ : Fin n ↦ X) (fun _ ↦ q))
      (iter T k) :=
  let h0 : IsLimit (widePowerCone hq n) :=
    (IsLimit.equivOfNatIsoOfIso (Functor.rightUnitor _) ((iter T 0).mapCone (widePowerCone hq n))
      (widePowerCone hq n) (Cone.ext (Iso.refl _) fun j ↦ by simp))
      (isLimitMapWidePowerCone hq 0 n)
  preservesLimit_of_preserves_limit_cone h0 (isLimitMapWidePowerCone hq k n)

namespace DisplayDifferentialBundle

/-- Every display differential bundle relative to a tangent display system `D` is a differential
bundle. -/
@[expose] def toDifferentialBundle {D : MorphismProperty C} [IsTangentDisplayClass D]
    (E : DisplayDifferentialBundle C D) : DifferentialBundle C :=
  let _ : HasPullback E.proj E.proj := D.hasPullback E.proj E.proj_mem
  { toPreDifferentialBundle := E.toPreDifferentialBundle, isNonSingular := E.isNonSingular
    two := pullback E.proj E.proj, fst := pullback.fst E.proj E.proj
    snd := pullback.snd E.proj E.proj, isPullback_two := IsPullback.of_hasPullback E.proj E.proj
    hasWidePullback := hasWidePullback_of_isTangentDisplayClass E.proj_mem
    preservesWidePullback := preservesWidePullback_of_isTangentDisplayClass E.proj_mem }

@[simp] theorem toDifferentialBundle_toPreDifferentialBundle {D : MorphismProperty C}
    [IsTangentDisplayClass D] (E : DisplayDifferentialBundle C D) :
    E.toDifferentialBundle.toPreDifferentialBundle = E.toPreDifferentialBundle := rfl

variable (C D) in
/-- The embedding functor `DisplayDifferentialBundle C D ⥤ DifferentialBundle C`. -/
@[expose] def toDifferentialBundleFunctor [IsTangentDisplayClass D] :
    DisplayDifferentialBundle C D ⥤ DifferentialBundle C where
  obj E := E.toDifferentialBundle
  map φ := φ

theorem toDifferentialBundleFunctor_def (D : MorphismProperty C) [IsTangentDisplayClass D] :
    toDifferentialBundleFunctor C D = { obj := toDifferentialBundle, map := fun φ ↦ φ } := rfl
@[simp] theorem toDifferentialBundleFunctor_obj {D : MorphismProperty C} [IsTangentDisplayClass D]
    (E : DisplayDifferentialBundle C D) :
    (toDifferentialBundleFunctor C D).obj E = E.toDifferentialBundle := rfl
@[simp] theorem toDifferentialBundleFunctor_map {D : MorphismProperty C} [IsTangentDisplayClass D]
    {E F : DisplayDifferentialBundle C D} (φ : E ⟶ F) :
    (toDifferentialBundleFunctor C D).map φ = φ := rfl
/-- `toDifferentialBundleFunctor` commutes strictly with forgetting to pre-differential
bundles. -/
theorem toDifferentialBundleFunctor_comp_toPreDifferentialBundle (D : MorphismProperty C)
    [IsTangentDisplayClass D] :
    toDifferentialBundleFunctor C D ⋙ DifferentialBundle.toPreDifferentialBundleFunctor C =
      toPreDifferentialBundleFunctor C D := rfl

instance instFaithfulToDifferentialBundleFunctor {D : MorphismProperty C}
    [IsTangentDisplayClass D] : (toDifferentialBundleFunctor C D).Faithful where
  map_injective h := hom_ext (congrArg PreDifferentialBundle.Hom.f h)

instance instFullToDifferentialBundleFunctor {D : MorphismProperty C} [IsTangentDisplayClass D] :
    (toDifferentialBundleFunctor C D).Full where
  map_surjective φ := ⟨φ, rfl⟩

instance instReflectsIsomorphismsToDifferentialBundleFunctor {D : MorphismProperty C}
    [IsTangentDisplayClass D] :
    (toDifferentialBundleFunctor C D).ReflectsIsomorphisms where
  reflects {E F} φ h :=
    let φ' : E.toDifferentialBundle ⟶ F.toDifferentialBundle := φ
    let _ : IsIso φ' := h
    have : IsIso φ.f := (DifferentialBundle.totalFunctor C).map_isIso φ'
    isIso_of_isIso_f φ

end DisplayDifferentialBundle

section CanonicalDisplayBundles

variable (C) (D : MorphismProperty C)

/-- When `D` is proper, `(T X, p_X, zero_X, ℓ_X)` is a display differential bundle. -/
@[expose] def tangentDisplayDifferentialBundle [IsTangentDisplayClass.IsProper D] (X : C) :
    DisplayDifferentialBundle C D where
  toPreDifferentialBundle := (tangentDifferentialBundle X).toPreDifferentialBundle
  isNonSingular := Lift.isNonSingular_free X
  proj_mem := IsTangentDisplayClass.IsProper.p_mem X

theorem tangentDisplayDifferentialBundle_def [IsTangentDisplayClass.IsProper D] (X : C) :
    tangentDisplayDifferentialBundle C D X =
      { toPreDifferentialBundle := (tangentDifferentialBundle X).toPreDifferentialBundle
        isNonSingular := Lift.isNonSingular_free X
        proj_mem := IsTangentDisplayClass.IsProper.p_mem X } := rfl
@[simp] theorem tangentDisplayDifferentialBundle_base [IsTangentDisplayClass.IsProper D] (X : C) :
    (tangentDisplayDifferentialBundle C D X).base = X := rfl
@[simp] theorem tangentDisplayDifferentialBundle_total [IsTangentDisplayClass.IsProper D]
    (X : C) : (tangentDisplayDifferentialBundle C D X).total = T.obj X := rfl
@[simp] theorem tangentDisplayDifferentialBundle_proj [IsTangentDisplayClass.IsProper D] (X : C) :
    (tangentDisplayDifferentialBundle C D X).proj = p.app X := rfl
@[simp] theorem tangentDisplayDifferentialBundle_zero [IsTangentDisplayClass.IsProper D] (X : C) :
    (tangentDisplayDifferentialBundle C D X).zero = zero.app X := rfl
@[simp] theorem tangentDisplayDifferentialBundle_liftMap [IsTangentDisplayClass.IsProper D]
    (X : C) : (tangentDisplayDifferentialBundle C D X).liftMap = ℓ.app X := rfl

/-- The tangent display differential bundle functor `C ⥤ DisplayDifferentialBundle C D`. -/
@[expose] def tangentDisplayDifferentialBundleFunctor [IsTangentDisplayClass.IsProper D] :
    C ⥤ DisplayDifferentialBundle C D where
  obj := tangentDisplayDifferentialBundle C D
  map f := { f := T.map f, lift_comm := (ℓ.naturality f).symm }
  map_id X := DisplayDifferentialBundle.hom_ext (T.map_id X)
  map_comp f g := DisplayDifferentialBundle.hom_ext (T.map_comp f g)

theorem tangentDisplayDifferentialBundleFunctor_def [IsTangentDisplayClass.IsProper D] :
    tangentDisplayDifferentialBundleFunctor C D =
      { obj := tangentDisplayDifferentialBundle C D
        map := fun f ↦ { f := T.map f, lift_comm := (ℓ.naturality f).symm }
        map_id := fun X ↦ DisplayDifferentialBundle.hom_ext (T.map_id X)
        map_comp := fun f g ↦ DisplayDifferentialBundle.hom_ext (T.map_comp f g) } := rfl
@[simp] theorem tangentDisplayDifferentialBundleFunctor_obj [IsTangentDisplayClass.IsProper D]
    (X : C) :
    (tangentDisplayDifferentialBundleFunctor C D).obj X =
      tangentDisplayDifferentialBundle C D X := rfl
@[simp] theorem tangentDisplayDifferentialBundleFunctor_map_f [IsTangentDisplayClass.IsProper D]
    {X Y : C} (f : X ⟶ Y) :
    ((tangentDisplayDifferentialBundleFunctor C D).map f).f = T.map f := rfl
@[simp] theorem tangentDisplayDifferentialBundleFunctor_map_baseHom
    [IsTangentDisplayClass.IsProper D] {X Y : C} (f : X ⟶ Y) :
    ((tangentDisplayDifferentialBundleFunctor C D).map f).baseHom = f := by
  symm; apply ((tangentDisplayDifferentialBundleFunctor C D).map f).eq_baseHom_of_proj
  exact p.naturality f

/-- The tangent display bundle functor is a section of `DisplayDifferentialBundle.baseFunctor`. -/
theorem tangentDisplayDifferentialBundleFunctor_comp_baseFunctor
    [IsTangentDisplayClass.IsProper D] :
    tangentDisplayDifferentialBundleFunctor C D ⋙ DisplayDifferentialBundle.baseFunctor C D =
      𝟭 C :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {X Y} f ↦ by
    change ((tangentDisplayDifferentialBundleFunctor C D).map f).baseHom =
      eqToHom (rfl : X = X) ≫ f ≫ eqToHom (rfl : Y = Y)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact tangentDisplayDifferentialBundleFunctor_map_baseHom C D f)

/-- When `D` contains all identities, `(X, 𝟙 X, 𝟙 X, zero_X)` is a display differential
bundle. -/
@[expose] def trivialDisplayDifferentialBundle [D.ContainsIdentities] (X : C) :
    DisplayDifferentialBundle C D where
  toPreDifferentialBundle := (trivialDifferentialBundle X).toPreDifferentialBundle
  isNonSingular := Lift.isNonSingular_trivial X
  proj_mem := D.id_mem X

theorem trivialDisplayDifferentialBundle_def [D.ContainsIdentities] (X : C) :
    trivialDisplayDifferentialBundle C D X =
      { toPreDifferentialBundle := (trivialDifferentialBundle X).toPreDifferentialBundle
        isNonSingular := Lift.isNonSingular_trivial X
        proj_mem := D.id_mem X } := rfl
@[simp] theorem trivialDisplayDifferentialBundle_base [D.ContainsIdentities] (X : C) :
    (trivialDisplayDifferentialBundle C D X).base = X := rfl
@[simp] theorem trivialDisplayDifferentialBundle_total [D.ContainsIdentities] (X : C) :
    (trivialDisplayDifferentialBundle C D X).total = X := rfl
@[simp] theorem trivialDisplayDifferentialBundle_proj [D.ContainsIdentities] (X : C) :
    (trivialDisplayDifferentialBundle C D X).proj = 𝟙 X := rfl
@[simp] theorem trivialDisplayDifferentialBundle_zero [D.ContainsIdentities] (X : C) :
    (trivialDisplayDifferentialBundle C D X).zero = 𝟙 X := rfl
@[simp] theorem trivialDisplayDifferentialBundle_liftMap [D.ContainsIdentities] (X : C) :
    (trivialDisplayDifferentialBundle C D X).liftMap = zero.app X := rfl

/-- The trivial display differential bundle functor `C ⥤ DisplayDifferentialBundle C D`. -/
@[expose] def trivialDisplayDifferentialBundleFunctor [D.ContainsIdentities] :
    C ⥤ DisplayDifferentialBundle C D where
  obj := trivialDisplayDifferentialBundle C D
  map f := { f := f, lift_comm := (zero.naturality f).symm }
  map_id _ := DisplayDifferentialBundle.hom_ext rfl
  map_comp _ _ := DisplayDifferentialBundle.hom_ext rfl

theorem trivialDisplayDifferentialBundleFunctor_def [D.ContainsIdentities] :
    trivialDisplayDifferentialBundleFunctor C D =
      { obj := trivialDisplayDifferentialBundle C D
        map := fun f ↦ { f := f, lift_comm := (zero.naturality f).symm }
        map_id := fun _ ↦ DisplayDifferentialBundle.hom_ext rfl
        map_comp := fun _ _ ↦ DisplayDifferentialBundle.hom_ext rfl } := rfl
@[simp] theorem trivialDisplayDifferentialBundleFunctor_obj [D.ContainsIdentities] (X : C) :
    (trivialDisplayDifferentialBundleFunctor C D).obj X =
      trivialDisplayDifferentialBundle C D X := rfl
@[simp] theorem trivialDisplayDifferentialBundleFunctor_map_f [D.ContainsIdentities]
    {X Y : C} (f : X ⟶ Y) : ((trivialDisplayDifferentialBundleFunctor C D).map f).f = f := rfl
@[simp] theorem trivialDisplayDifferentialBundleFunctor_map_baseHom [D.ContainsIdentities]
    {X Y : C} (f : X ⟶ Y) :
    ((trivialDisplayDifferentialBundleFunctor C D).map f).baseHom = f := by
  symm; apply ((trivialDisplayDifferentialBundleFunctor C D).map f).eq_baseHom_of_proj
  change f ≫ 𝟙 Y = 𝟙 X ≫ f; rw [Category.comp_id, Category.id_comp]

/-- The trivial display bundle functor is a section of `DisplayDifferentialBundle.baseFunctor`. -/
theorem trivialDisplayDifferentialBundleFunctor_comp_baseFunctor [D.ContainsIdentities] :
    trivialDisplayDifferentialBundleFunctor C D ⋙ DisplayDifferentialBundle.baseFunctor C D =
      𝟭 C :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {X Y} f ↦ by
    change ((trivialDisplayDifferentialBundleFunctor C D).map f).baseHom =
      eqToHom (rfl : X = X) ≫ f ≫ eqToHom (rfl : Y = Y)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact trivialDisplayDifferentialBundleFunctor_map_baseHom C D f)

end CanonicalDisplayBundles

end WidePullbacksAndDifferentialBundle

section PullbackBundles

namespace DisplayDifferentialBundle

variable {C : Type u} [Category.{v} C] [TangentCategory C]
variable {D : MorphismProperty C} [IsTangentDisplayClass D]

/-- The pullback total object `A ×_{E.base} E.total` along `f : A ⟶ E.base`. -/
def pbObj (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) : C :=
  let _ : HasPullback E.proj f := D.hasPullback f E.proj_mem; pullback E.proj f

/-- The first pullback projection `E.pbObj f ⟶ A`. -/
def pbFst (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) : E.pbObj f ⟶ A :=
  let _ : HasPullback E.proj f := D.hasPullback f E.proj_mem; pullback.snd E.proj f

/-- The second pullback projection `E.pbObj f ⟶ E.total`. -/
def pbSnd (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) : E.pbObj f ⟶ E.total :=
  let _ : HasPullback E.proj f := D.hasPullback f E.proj_mem; pullback.fst E.proj f

/-- The pullback square `(E.pbObj f, E.pbFst f, E.pbSnd f)` of `f` along `E.proj`. -/
theorem isPullback_pb (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) :
    IsPullback (E.pbFst f) (E.pbSnd f) f E.proj :=
  let _ : HasPullback E.proj f := D.hasPullback f E.proj_mem
  (IsPullback.of_hasPullback E.proj f).flip

/-- Universal lift into `E.pbObj f`. -/
def pbLift (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) {W : C}
    (u : W ⟶ A) (v : W ⟶ E.total) (w : u ≫ f = v ≫ E.proj) : W ⟶ E.pbObj f :=
  (E.isPullback_pb f).lift u v w

@[reassoc (attr := simp)]
theorem pbLift_fst (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) {W : C}
    (u : W ⟶ A) (v : W ⟶ E.total) (w : u ≫ f = v ≫ E.proj) :
    E.pbLift f u v w ≫ E.pbFst f = u := (E.isPullback_pb f).lift_fst u v w

@[reassoc (attr := simp)]
theorem pbLift_snd (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) {W : C}
    (u : W ⟶ A) (v : W ⟶ E.total) (w : u ≫ f = v ≫ E.proj) :
    E.pbLift f u v w ≫ E.pbSnd f = v := (E.isPullback_pb f).lift_snd u v w

/-- Joint monicity of `(E.pbFst f, E.pbSnd f)`. -/
theorem pbHom_ext (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) {W : C}
    {g h : W ⟶ E.pbObj f} (h1 : g ≫ E.pbFst f = h ≫ E.pbFst f)
    (h2 : g ≫ E.pbSnd f = h ≫ E.pbSnd f) : g = h := (E.isPullback_pb f).hom_ext h1 h2

/-- The pullback projection `E.pbFst f` belongs to `D`. -/
theorem pbFst_mem (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) : D (E.pbFst f) :=
  D.of_isPullback (E.isPullback_pb f).flip E.proj_mem

/-- Every iterate `iter T k` preserves `E.isPullback_pb f`. -/
theorem preserves_pb (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) (k : ℕ) :
    IsPullback ((iter T k).map (E.pbFst f)) ((iter T k).map (E.pbSnd f))
      ((iter T k).map f) ((iter T k).map E.proj) :=
  IsTangentDisplayClass.preserves_isPullback_flip D E.proj_mem (E.isPullback_pb f) k

/-- The zero section `A ⟶ E.pbObj f` of the pullback bundle. -/
def pullbackZero (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) : A ⟶ E.pbObj f :=
  E.pbLift f (𝟙 A) (f ≫ E.zero) (by simp)

@[reassoc (attr := simp)] theorem pullbackZero_fst (E : DisplayDifferentialBundle C D) {A : C}
    (f : A ⟶ E.base) : E.pullbackZero f ≫ E.pbFst f = 𝟙 A := E.pbLift_fst f _ _ _

@[reassoc (attr := simp)] theorem pullbackZero_snd (E : DisplayDifferentialBundle C D) {A : C}
    (f : A ⟶ E.base) : E.pullbackZero f ≫ E.pbSnd f = f ≫ E.zero := E.pbLift_snd f _ _ _

private lemma pullbackLift_cond (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) :
    (E.pbFst f ≫ zero.app A) ≫ T.map f = (E.pbSnd f ≫ E.liftMap) ≫ T.map E.proj := by
  have hz := zero.naturality f; dsimp at hz
  rw [Category.assoc, ← hz, ← Category.assoc, (E.isPullback_pb f).w, Category.assoc,
    Category.assoc, E.liftMap_map_proj]

/-- The vertical lift map `E.pbObj f ⟶ T.obj (E.pbObj f)` of the pullback bundle. -/
def pullbackLift (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) :
    E.pbObj f ⟶ T.obj (E.pbObj f) :=
  (E.preserves_pb f 1).lift (E.pbFst f ≫ zero.app A) (E.pbSnd f ≫ E.liftMap)
    (E.pullbackLift_cond f)

@[reassoc (attr := simp)] theorem pullbackLift_map_fst (E : DisplayDifferentialBundle C D)
    {A : C} (f : A ⟶ E.base) :
    E.pullbackLift f ≫ T.map (E.pbFst f) = E.pbFst f ≫ zero.app A :=
  (E.preserves_pb f 1).lift_fst _ _ _

@[reassoc (attr := simp)] theorem pullbackLift_map_snd (E : DisplayDifferentialBundle C D)
    {A : C} (f : A ⟶ E.base) :
    E.pullbackLift f ≫ T.map (E.pbSnd f) = E.pbSnd f ≫ E.liftMap :=
  (E.preserves_pb f 1).lift_snd _ _ _

/-- Coassociativity of `E.pullbackLift f`. -/
theorem pullbackLift_coassoc (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) :
    E.pullbackLift f ≫ ℓ.app (E.pbObj f) = E.pullbackLift f ≫ T.map (E.pullbackLift f) := by
  have h2 : IsPullback (T.map (T.map (E.pbFst f))) (T.map (T.map (E.pbSnd f)))
      (T.map (T.map f)) (T.map (T.map E.proj)) := E.preserves_pb f 2
  apply h2.hom_ext
  · have hℓ := ℓ.naturality (E.pbFst f); have hz := zero.naturality (zero.app A); dsimp at hℓ hz
    rw [Category.assoc, ← hℓ, pullbackLift_map_fst_assoc, zero_ℓ_eq, Category.assoc,
      ← T.map_comp, pullbackLift_map_fst, T.map_comp, pullbackLift_map_fst_assoc, hz]
  · have hℓ := ℓ.naturality (E.pbSnd f); dsimp at hℓ
    rw [Category.assoc, ← hℓ, pullbackLift_map_snd_assoc, E.liftMap_coassoc, Category.assoc,
      ← T.map_comp, pullbackLift_map_snd, T.map_comp, pullbackLift_map_snd_assoc]

theorem pullback_proj_zero (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) :
    E.pbFst f ≫ E.pullbackZero f = E.pullbackLift f ≫ p.app (E.pbObj f) := by
  apply E.pbHom_ext f
  · have hp := p.naturality (E.pbFst f); dsimp at hp
    rw [Category.assoc, pullbackZero_fst, Category.comp_id, Category.assoc, ← hp,
      pullbackLift_map_fst_assoc, zero_proj, Category.comp_id]
  · have hp := p.naturality (E.pbSnd f); dsimp at hp
    rw [Category.assoc, pullbackZero_snd, ← Category.assoc, (E.isPullback_pb f).w, Category.assoc,
      E.proj_zero, Category.assoc, ← hp, pullbackLift_map_snd_assoc]

/-- The vertical lift `E.pullbackLift f` of a pullback display differential bundle is
non-singular. -/
theorem isNonSingular_pullback (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) :
    Lift.IsNonSingular (⟨E.pbObj f, E.pullbackLift f, E.pullbackLift_coassoc f⟩ : Lift C) := by
  let L : Lift C := ⟨E.pbObj f, E.pullbackLift f, E.pullbackLift_coassoc f⟩
  let fLift : Lift.trivial A ⟶ Lift.trivial E.base := (Lift.trivialFunctor C).map f
  let projLift : E.toLift ⟶ Lift.trivial E.base := { f := E.proj, h := E.liftMap_map_proj }
  let fstLift : L ⟶ Lift.trivial A := { f := E.pbFst f, h := E.pullbackLift_map_fst f }
  let sndLift : L ⟶ E.toLift := { f := E.pbSnd f, h := E.pullbackLift_map_snd f }
  let s : Cone (cospan fLift projLift) :=
    PullbackCone.mk fstLift sndLift (WeakComonad.Coalgebra.Hom.ext (E.isPullback_pb f).w)
  have hK : ∀ j : WalkingCospan, ((cospan fLift projLift).obj j).IsNonSingular := by
    rintro (_ | _ | _) <;> [exact Lift.isNonSingular_trivial _; exact Lift.isNonSingular_trivial _;
      exact E.isNonSingular]
  refine Lift.isNonSingular_isLimit hK s fun k ↦ ⟨?_⟩
  have hpk := E.preserves_pb f k
  have hfac : ∀ (t : Cone ((cospan fLift projLift ⋙ Lift.forget C) ⋙ iter T k))
      (tl : t.pt ⟶ (iter T k).obj A) (tr : t.pt ⟶ (iter T k).obj E.total)
      (tn : t.pt ⟶ (iter T k).obj E.base)
      (hl : tl ≫ (iter T k).map f = tn)
      (hr : tr ≫ (iter T k).map E.proj = tn)
      (htl : tl = t.π.app .left) (htr : tr = t.π.app .right) (htn : tn = t.π.app none)
      (j : WalkingCospan),
      (hpk.lift tl tr (hl.trans hr.symm) :
          t.pt ⟶ ((iter T k).mapCone ((Lift.forget C).mapCone s)).pt) ≫
        ((iter T k).mapCone ((Lift.forget C).mapCone s)).π.app j = t.π.app j := by
    intro t tl tr tn hl hr htl htr htn j
    rcases j with _ | (_ | _)
    · have hcone : ((iter T k).mapCone ((Lift.forget C).mapCone s)).π.app none =
          (iter T k).map (E.pbFst f) ≫ (iter T k).map f := by
        change (iter T k).map (E.pbFst f ≫ f) = _
        exact (iter T k).map_comp (E.pbFst f) f
      exact (congrArg (hpk.lift tl tr (hl.trans hr.symm) ≫ ·) hcone).trans
        ((hpk.lift_fst_assoc tl tr (hl.trans hr.symm) ((iter T k).map f)).trans (hl.trans htn))
    · rw [← htl]; exact hpk.lift_fst tl tr _
    · rw [← htr]; exact hpk.lift_snd tl tr _
  have huniq : ∀ (t : Cone ((cospan fLift projLift ⋙ Lift.forget C) ⋙ iter T k))
      (tl : t.pt ⟶ (iter T k).obj A) (tr : t.pt ⟶ (iter T k).obj E.total)
      (tn : t.pt ⟶ (iter T k).obj E.base)
      (hl : tl ≫ (iter T k).map f = tn)
      (hr : tr ≫ (iter T k).map E.proj = tn)
      (htl : tl = t.π.app .left) (htr : tr = t.π.app .right)
      (m : t.pt ⟶ ((iter T k).mapCone ((Lift.forget C).mapCone s)).pt),
      (∀ j, m ≫ ((iter T k).mapCone ((Lift.forget C).mapCone s)).π.app j = t.π.app j) →
      m = hpk.lift tl tr (hl.trans hr.symm) := by
    intro t tl tr tn hl hr htl htr m hm
    let m' : t.pt ⟶ (iter T k).obj (E.pbObj f) := m
    change m' = hpk.lift tl tr (hl.trans hr.symm)
    apply hpk.hom_ext
    · rw [hpk.lift_fst, htl]; exact hm .left
    · rw [hpk.lift_snd, htr]; exact hm .right
  exact
    { lift := fun t ↦ hpk.lift (t.π.app .left) (t.π.app .right)
        ((t.w WalkingCospan.Hom.inl).trans (t.w WalkingCospan.Hom.inr).symm)
      fac := fun t j ↦ hfac t (t.π.app .left) (t.π.app .right) (t.π.app none)
        (t.w WalkingCospan.Hom.inl) (t.w WalkingCospan.Hom.inr) rfl rfl rfl j
      uniq := fun t m hm ↦ huniq t (t.π.app .left) (t.π.app .right) (t.π.app none)
        (t.w WalkingCospan.Hom.inl) (t.w WalkingCospan.Hom.inr) rfl rfl m hm }

/-- The pullback display differential bundle `f^* E` of `E` along `f : A ⟶ E.base`. -/
@[expose] def pullback (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) :
    DisplayDifferentialBundle C D where
  toLift := { A := E.pbObj f, a := E.pullbackLift f, coassoc := E.pullbackLift_coassoc f }
  base := A
  proj := E.pbFst f
  zero := E.pullbackZero f
  zero_proj := E.pullbackZero_fst f
  proj_zero := pullback_proj_zero E f
  isNonSingular := isNonSingular_pullback E f
  proj_mem := E.pbFst_mem f

@[simp] theorem pullback_base (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) :
    (E.pullback f).base = A := rfl
@[simp] theorem pullback_total (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) :
    (E.pullback f).total = E.pbObj f := rfl
@[simp] theorem pullback_proj (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) :
    (E.pullback f).proj = E.pbFst f := rfl
@[simp] theorem pullback_zero (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) :
    (E.pullback f).zero = E.pullbackZero f := rfl
@[simp] theorem pullback_liftMap (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) :
    (E.pullback f).liftMap = E.pullbackLift f := rfl

/-- The canonical Cartesian lift morphism `E.pullback f ⟶ E` over `f : A ⟶ E.base`. -/
@[expose] def pullbackMap (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) :
    E.pullback f ⟶ E where
  f := E.pbSnd f
  lift_comm := by rw [pullback_liftMap]; exact E.pullbackLift_map_snd f

@[simp] theorem pullbackMap_f (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) :
    (E.pullbackMap f).f = E.pbSnd f := rfl
@[simp] theorem pullbackMap_baseHom (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) :
    (E.pullbackMap f).baseHom = f := by
  symm; apply (E.pullbackMap f).eq_baseHom_of_proj; exact (E.isPullback_pb f).w.symm

/-- Universal factorization of `φ : G ⟶ E` over `g : G.base ⟶ A` through `E.pullbackMap f`. -/
@[expose] def pullbackLiftHom (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base)
    {G : DisplayDifferentialBundle C D} (φ : G ⟶ E) (g : G.base ⟶ A) (hg : g ≫ f = φ.baseHom) :
    G ⟶ E.pullback f where
  f := E.pbLift f (G.proj ≫ g) φ.f (by rw [Category.assoc, hg, φ.proj_comm])
  lift_comm := by
    have h1 : IsPullback (T.map (E.pbFst f)) (T.map (E.pbSnd f)) (T.map f) (T.map E.proj) :=
      E.preserves_pb f 1
    let l : G.total ⟶ E.pbObj f :=
      E.pbLift f (G.proj ≫ g) φ.f (by rw [Category.assoc, hg, φ.proj_comm])
    have hfst : l ≫ E.pbFst f = G.proj ≫ g := E.pbLift_fst f _ _ _
    have hsnd : l ≫ E.pbSnd f = φ.f := E.pbLift_snd f _ _ _
    change G.liftMap ≫ T.map l = l ≫ E.pullbackLift f
    apply h1.hom_ext
    · have hz := zero.naturality g; dsimp at hz
      rw [Category.assoc, ← T.map_comp, hfst, T.map_comp, G.liftMap_map_proj_assoc,
        ← hz, Category.assoc l, pullbackLift_map_fst, ← Category.assoc l, hfst, Category.assoc]
    · rw [Category.assoc, ← T.map_comp, hsnd, φ.lift_comm, Category.assoc l,
        pullbackLift_map_snd, ← Category.assoc, hsnd]

@[simp] theorem pullbackLiftHom_f (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base)
    {G : DisplayDifferentialBundle C D} (φ : G ⟶ E) (g : G.base ⟶ A) (hg : g ≫ f = φ.baseHom) :
    (E.pullbackLiftHom f φ g hg).f =
      E.pbLift f (G.proj ≫ g) φ.f (by rw [Category.assoc, hg, φ.proj_comm]) := rfl

/-- Universal factorization through `E.pullbackMap f` recovers `φ`. -/
@[reassoc (attr := simp)]
theorem pullbackLiftHom_comp_pullbackMap (E : DisplayDifferentialBundle C D) {A : C}
    (f : A ⟶ E.base) {G : DisplayDifferentialBundle C D} (φ : G ⟶ E) (g : G.base ⟶ A)
    (hg : g ≫ f = φ.baseHom) : E.pullbackLiftHom f φ g hg ≫ E.pullbackMap f = φ :=
  hom_ext (E.pbLift_snd f _ _ _)

@[simp] theorem pullbackLiftHom_baseHom (E : DisplayDifferentialBundle C D) {A : C}
    (f : A ⟶ E.base) {G : DisplayDifferentialBundle C D} (φ : G ⟶ E) (g : G.base ⟶ A)
    (hg : g ≫ f = φ.baseHom) : (E.pullbackLiftHom f φ g hg).baseHom = g := by
  symm; apply (E.pullbackLiftHom f φ g hg).eq_baseHom_of_proj; exact E.pbLift_fst f _ _ _

/-- Uniqueness of the Cartesian factorization `pullbackLiftHom`. -/
theorem existsUnique_pullbackLiftHom (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base)
    {G : DisplayDifferentialBundle C D} (φ : G ⟶ E) (g : G.base ⟶ A) (hg : g ≫ f = φ.baseHom) :
    ∃! ψ : G ⟶ E.pullback f, ψ ≫ E.pullbackMap f = φ ∧ ψ.baseHom = g := by
  refine ⟨E.pullbackLiftHom f φ g hg,
    ⟨E.pullbackLiftHom_comp_pullbackMap f φ g hg, E.pullbackLiftHom_baseHom f φ g hg⟩, ?_⟩
  rintro ψ ⟨hcomp, hbase⟩
  have hpb : IsPullback (E.pullback f).proj (E.pullbackMap f).f f E.proj := E.isPullback_pb f
  apply hom_ext; apply hpb.hom_ext
  · rw [ψ.proj_comm, hbase]; exact (E.pbLift_fst f _ _ _).symm
  · change (ψ ≫ E.pullbackMap f).f = _
    rw [hcomp]; exact (E.pbLift_snd f _ _ _).symm

/-- Pulling back along any isomorphism `f : A ⟶ E.base` yields an isomorphism
`E.pullbackMap f`. -/
instance instIsIsoPullbackMap (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base)
    [IsIso f] : IsIso (E.pullbackMap f) := by
  have : IsIso (E.pullbackMap f).f := (E.isPullback_pb f).isIso_snd_of_isIso
  exact isIso_of_isIso_f (E.pullbackMap f)

/-- Pulling back along `𝟙 E.base` yields an isomorphism `E.pullbackMap (𝟙 E.base)`. -/
instance instIsIsoPullbackMapId (E : DisplayDifferentialBundle C D) :
    IsIso (E.pullbackMap (𝟙 E.base)) := inferInstance

/-- Canonical isomorphism `E.pullback (𝟙 E.base) ≅ E`. -/
@[expose] def pullbackIdIso (E : DisplayDifferentialBundle C D) :
    E.pullback (𝟙 E.base) ≅ E := asIso (E.pullbackMap (𝟙 E.base))

end DisplayDifferentialBundle

end PullbackBundles

section DualCategory

/-- Objects of the dual display differential bundle category `\mathrm{DBun}_D^\circ(C)` wrap
`DisplayDifferentialBundle C D` to avoid `Category` instance clashes. -/
@[ext]
structure DualDifferentialBundle (C : Type u) [Category.{v} C] [TangentCategory C]
    (D : MorphismProperty C) : Type max u v where
  /-- The underlying display differential bundle. -/
  toBundle : DisplayDifferentialBundle C D

namespace DualDifferentialBundle

variable {C : Type u} [Category.{v} C] [TangentCategory C] {D : MorphismProperty C}

/-- Base object of a bundle in `DualDifferentialBundle C D`. -/
abbrev base (E : DualDifferentialBundle C D) : C := E.toBundle.base
/-- Total object of a bundle in `DualDifferentialBundle C D`. -/
abbrev total (E : DualDifferentialBundle C D) : C := E.toBundle.total
/-- Bundle projection of a bundle in `DualDifferentialBundle C D`. -/
abbrev proj (E : DualDifferentialBundle C D) : E.total ⟶ E.base := E.toBundle.proj
/-- Zero section of a bundle in `DualDifferentialBundle C D`. -/
abbrev zero (E : DualDifferentialBundle C D) : E.base ⟶ E.total := E.toBundle.zero
/-- Vertical lift map of a bundle in `DualDifferentialBundle C D`. -/
abbrev liftMap (E : DualDifferentialBundle C D) : E.total ⟶ T.obj E.total := E.toBundle.liftMap

/-- A morphism `E ⟶ F` in `DualDifferentialBundle C D` consists of a forward base map
`baseMap : E.base ⟶ F.base` and a backward bundle morphism over `𝟙 E.base`. -/
structure Hom [IsTangentDisplayClass D] (E F : DualDifferentialBundle C D) : Type v where
  /-- Forward morphism on base objects `E.base ⟶ F.base`. -/
  baseMap : E.base ⟶ F.base
  /-- Backward bundle morphism `F.toBundle.pullback baseMap ⟶ E.toBundle`. -/
  back : F.toBundle.pullback baseMap ⟶ E.toBundle
  /-- `back` lies over the identity on `E.base`. -/
  back_baseHom : back.baseHom = 𝟙 E.base

section CategoryStructure

variable [IsTangentDisplayClass D]

/-- Equality of pullback bundles along equal base maps. -/
theorem pullback_eq {A : C} {E : DisplayDifferentialBundle C D} {f g : A ⟶ E.base} (h : f = g) :
    E.pullback f = E.pullback g := by subst h; rfl

@[reassoc]
theorem eqToHom_pullback_fst {A : C} {E : DisplayDifferentialBundle C D} {f g : A ⟶ E.base}
    (h : f = g) (hp : E.pullback f = E.pullback g) :
    (eqToHom hp).f ≫ (E.pullback g).proj = (E.pullback f).proj := by
  subst h; simp only [eqToHom_refl, DisplayDifferentialBundle.id_f, Category.id_comp]

@[reassoc]
theorem eqToHom_pullback_snd {A : C} {E : DisplayDifferentialBundle C D} {f g : A ⟶ E.base}
    (h : f = g) (hp : E.pullback f = E.pullback g) :
    (eqToHom hp).f ≫ (E.pullbackMap g).f = (E.pullbackMap f).f := by
  subst h; simp only [eqToHom_refl, DisplayDifferentialBundle.id_f, Category.id_comp]

/-- Extensionality for morphisms in `DualDifferentialBundle C D` modulo pullback transport. -/
theorem Hom.ext {E F : DualDifferentialBundle C D} {φ ψ : Hom E F}
    (hbase : φ.baseMap = ψ.baseMap)
    (hback : eqToHom (pullback_eq hbase).symm ≫ φ.back = ψ.back) : φ = ψ := by
  cases φ with | mk f₁ b₁ hb₁ => cases ψ with | mk f₂ b₂ hb₂ =>
    dsimp at hbase; subst hbase
    simp only [eqToHom_refl, Category.id_comp] at hback; subst hback; rfl

/-- The backward component of `φ : Hom E F` intertwines `E.proj` with the pullback projection
`F.toBundle.pbFst φ.baseMap` ([ReverseTC24, Prop. 21(ii)(3)]). -/
@[reassoc]
theorem Hom.back_proj {E F : DualDifferentialBundle C D} (φ : Hom E F) :
    φ.back.f ≫ E.proj = F.toBundle.pbFst φ.baseMap :=
  φ.back.proj_comm.trans (by rw [φ.back_baseHom]; exact Category.comp_id _)

/-- The backward component of `φ : Hom E F` preserves the zero section
([ReverseTC24, Prop. 21(ii)(3)]). -/
@[reassoc]
theorem Hom.back_zero {E F : DualDifferentialBundle C D} (φ : Hom E F) :
    F.toBundle.pullbackZero φ.baseMap ≫ φ.back.f = E.zero :=
  φ.back.zero_comm.trans (by rw [φ.back_baseHom]; exact Category.id_comp _)

/-- Construct a morphism in `DualDifferentialBundle C D` from a base morphism `baseMap` and a
total-space morphism `backTotal : F.toBundle.pbObj baseMap ⟶ E.total` commuting with projections
and lifts ([ReverseTC24, Prop. 21(ii)(3)]). -/
@[expose] def Hom.ofProjComm {E F : DualDifferentialBundle C D} (baseMap : E.base ⟶ F.base)
    (backTotal : F.toBundle.pbObj baseMap ⟶ E.total)
    (hproj : backTotal ≫ E.proj = F.toBundle.pbFst baseMap)
    (hlift : F.toBundle.pullbackLift baseMap ≫ T.map backTotal = backTotal ≫ E.liftMap) :
    Hom E F where
  baseMap := baseMap
  back := { f := backTotal, lift_comm := hlift }
  back_baseHom := by
    rw [PreDifferentialBundle.Hom.baseHom_def]
    change F.toBundle.pullbackZero baseMap ≫ backTotal ≫ E.proj = 𝟙 E.base
    rw [hproj, DisplayDifferentialBundle.pullbackZero_fst]

@[simp] theorem Hom.ofProjComm_baseMap {E F : DualDifferentialBundle C D}
    (baseMap : E.base ⟶ F.base) (backTotal : F.toBundle.pbObj baseMap ⟶ E.total)
    (hproj : backTotal ≫ E.proj = F.toBundle.pbFst baseMap)
    (hlift : F.toBundle.pullbackLift baseMap ≫ T.map backTotal = backTotal ≫ E.liftMap) :
    (Hom.ofProjComm baseMap backTotal hproj hlift).baseMap = baseMap := rfl

@[simp] theorem Hom.ofProjComm_back_f {E F : DualDifferentialBundle C D}
    (baseMap : E.base ⟶ F.base) (backTotal : F.toBundle.pbObj baseMap ⟶ E.total)
    (hproj : backTotal ≫ E.proj = F.toBundle.pbFst baseMap)
    (hlift : F.toBundle.pullbackLift baseMap ≫ T.map backTotal = backTotal ≫ E.liftMap) :
    (Hom.ofProjComm baseMap backTotal hproj hlift).back.f = backTotal := rfl

/-- Canonical bundle morphism `E.pullback (f ≫ g) ⟶ E.pullback g` over `f`. -/
def liftPullback {A B : C} (f : A ⟶ B) {E : DisplayDifferentialBundle C D} (g : B ⟶ E.base) :
    E.pullback (f ≫ g) ⟶ E.pullback g :=
  E.pullbackLiftHom g (E.pullbackMap (f ≫ g)) f (E.pullbackMap_baseHom (f ≫ g)).symm

@[simp] theorem liftPullback_baseHom {A B : C} (f : A ⟶ B) {E : DisplayDifferentialBundle C D}
    (g : B ⟶ E.base) : (liftPullback f g).baseHom = f := E.pullbackLiftHom_baseHom g _ _ _

@[reassoc] theorem liftPullback_f_fst {A B : C} (f : A ⟶ B)
    {E : DisplayDifferentialBundle C D} (g : B ⟶ E.base) :
    (liftPullback f g).f ≫ (E.pullback g).proj = (E.pullback (f ≫ g)).proj ≫ f := by
  rw [(liftPullback f g).proj_comm, liftPullback_baseHom]; rfl

@[reassoc] theorem liftPullback_f_snd {A B : C} (f : A ⟶ B)
    {E : DisplayDifferentialBundle C D} (g : B ⟶ E.base) :
    (liftPullback f g).f ≫ (E.pullbackMap g).f = (E.pullbackMap (f ≫ g)).f :=
  congrArg PreDifferentialBundle.Hom.f
    (E.pullbackLiftHom_comp_pullbackMap g (E.pullbackMap (f ≫ g)) f
      (E.pullbackMap_baseHom (f ≫ g)).symm)

/-- Universal lift `G.toBundle.pullback (f ≫ g) ⟶ F.toBundle.pullback f` over `𝟙 E.base` induced
by `back : G.toBundle.pullback g ⟶ F.toBundle` over `𝟙 F.base`. -/
def compLift {E F G : DualDifferentialBundle C D} (f : E.base ⟶ F.base) (g : F.base ⟶ G.base)
    (back : G.toBundle.pullback g ⟶ F.toBundle) (hback : back.baseHom = 𝟙 F.base) :
    G.toBundle.pullback (f ≫ g) ⟶ F.toBundle.pullback f :=
  F.toBundle.pullbackLiftHom f (liftPullback f g ≫ back) (𝟙 E.base) (by
    simp [DisplayDifferentialBundle.comp_baseHom, liftPullback_baseHom, hback])

@[simp] theorem compLift_baseHom {E F G : DualDifferentialBundle C D} (f : E.base ⟶ F.base)
    (g : F.base ⟶ G.base) (back : G.toBundle.pullback g ⟶ F.toBundle)
    (hback : back.baseHom = 𝟙 F.base) : (compLift f g back hback).baseHom = 𝟙 E.base :=
  F.toBundle.pullbackLiftHom_baseHom f _ _ _

@[reassoc] theorem compLift_f_fst {E F G : DualDifferentialBundle C D}
    (f : E.base ⟶ F.base) (g : F.base ⟶ G.base) (back : G.toBundle.pullback g ⟶ F.toBundle)
    (hback : back.baseHom = 𝟙 F.base) :
    (compLift f g back hback).f ≫ (F.toBundle.pullback f).proj =
      (G.toBundle.pullback (f ≫ g)).proj :=
  ((compLift f g back hback).proj_comm.trans
    (congrArg _ (compLift_baseHom f g back hback))).trans (Category.comp_id _)

@[reassoc] theorem compLift_f_snd {E F G : DualDifferentialBundle C D}
    (f : E.base ⟶ F.base) (g : F.base ⟶ G.base) (back : G.toBundle.pullback g ⟶ F.toBundle)
    (hback : back.baseHom = 𝟙 F.base) :
    (compLift f g back hback).f ≫ (F.toBundle.pullbackMap f).f =
      (liftPullback f g).f ≫ back.f :=
  congrArg PreDifferentialBundle.Hom.f
    (F.toBundle.pullbackLiftHom_comp_pullbackMap f (liftPullback f g ≫ back) (𝟙 E.base) (by
      simp [DisplayDifferentialBundle.comp_baseHom, liftPullback_baseHom, hback]))

private lemma liftPullback_id_left {E F : DualDifferentialBundle C D} (φ : Hom E F) :
    liftPullback (𝟙 E.base) φ.baseMap (E := F.toBundle) =
      eqToHom (pullback_eq (Category.id_comp φ.baseMap)) := by
  have hpb : IsPullback (F.toBundle.pullback φ.baseMap).proj
      (F.toBundle.pullbackMap φ.baseMap).f φ.baseMap F.toBundle.proj :=
    F.toBundle.isPullback_pb φ.baseMap
  apply DisplayDifferentialBundle.hom_ext; apply hpb.hom_ext
  · rw [liftPullback_f_fst]
    exact (Category.comp_id _).trans (eqToHom_pullback_fst (Category.id_comp φ.baseMap) _).symm
  · rw [liftPullback_f_snd, eqToHom_pullback_snd (Category.id_comp φ.baseMap) _]

private lemma compLift_id_right {E F : DualDifferentialBundle C D} (φ : Hom E F) :
    compLift φ.baseMap (𝟙 F.base) (F.toBundle.pullbackMap (𝟙 F.base))
        (F.toBundle.pullbackMap_baseHom (𝟙 F.base)) =
      eqToHom (pullback_eq (Category.comp_id φ.baseMap)) := by
  have hpb : IsPullback (F.toBundle.pullback φ.baseMap).proj
      (F.toBundle.pullbackMap φ.baseMap).f φ.baseMap F.toBundle.proj :=
    F.toBundle.isPullback_pb φ.baseMap
  apply DisplayDifferentialBundle.hom_ext; apply hpb.hom_ext
  · rw [compLift_f_fst, eqToHom_pullback_fst (Category.comp_id φ.baseMap) _]
  · rw [compLift_f_snd, liftPullback_f_snd, eqToHom_pullback_snd (Category.comp_id φ.baseMap) _]

private lemma liftPullback_assoc {E F G H : DualDifferentialBundle C D}
    (f : E.base ⟶ F.base) (g : F.base ⟶ G.base) (h : G.base ⟶ H.base) :
    eqToHom (pullback_eq (Category.assoc f g h)) ≫
        liftPullback f (g ≫ h) ≫ liftPullback (E := H.toBundle) g h =
      liftPullback (E := H.toBundle) (f ≫ g) h := by
  let e : H.toBundle.pullback ((f ≫ g) ≫ h) ⟶ H.toBundle.pullback (f ≫ g ≫ h) :=
    eqToHom (pullback_eq (Category.assoc f g h))
  change e ≫ liftPullback f (g ≫ h) ≫ liftPullback (E := H.toBundle) g h =
    liftPullback (E := H.toBundle) (f ≫ g) h
  have hpb : IsPullback (H.toBundle.pullback h).proj
      (H.toBundle.pullbackMap h).f h H.toBundle.proj := H.toBundle.isPullback_pb h
  apply DisplayDifferentialBundle.hom_ext; apply hpb.hom_ext
  · have h1 : (e ≫ liftPullback f (g ≫ h) ≫ liftPullback (E := H.toBundle) g h).f ≫
          (H.toBundle.pullback h).proj =
        (e.f ≫ (liftPullback f (g ≫ h)).f ≫ (H.toBundle.pullback (g ≫ h)).proj) ≫ g := by
      simp only [DisplayDifferentialBundle.comp_f, Category.assoc]
      exact (congrArg (fun m ↦ e.f ≫ (liftPullback f (g ≫ h)).f ≫ m)
        (liftPullback_f_fst (E := H.toBundle) g h)).trans
        ((congrArg (e.f ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)
    have h2 : (e.f ≫ (liftPullback f (g ≫ h)).f ≫ (H.toBundle.pullback (g ≫ h)).proj) ≫ g =
        (e.f ≫ (H.toBundle.pullback (f ≫ g ≫ h)).proj) ≫ (f ≫ g) := by
      have h2a := congrArg (fun m ↦ (e.f ≫ m) ≫ g)
        (liftPullback_f_fst (E := H.toBundle) f (g ≫ h))
      exact h2a.trans ((congrArg (· ≫ g) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _))
    have h3 : (e.f ≫ (H.toBundle.pullback (f ≫ g ≫ h)).proj) ≫ (f ≫ g) =
        (liftPullback (E := H.toBundle) (f ≫ g) h).f ≫ (H.toBundle.pullback h).proj :=
      (congrArg (· ≫ (f ≫ g)) (eqToHom_pullback_fst (Category.assoc f g h) _)).trans
        (liftPullback_f_fst (E := H.toBundle) (f ≫ g) h).symm
    exact h1.trans (h2.trans h3)
  · rw [DisplayDifferentialBundle.comp_f, DisplayDifferentialBundle.comp_f,
      Category.assoc e.f, Category.assoc (liftPullback f (g ≫ h)).f, liftPullback_f_snd,
      liftPullback_f_snd, liftPullback_f_snd]
    exact eqToHom_pullback_snd (Category.assoc f g h) _

private lemma eqToHom_pullback_cancel {A : C} {E : DisplayDifferentialBundle C D} {x y : A ⟶ E.base}
    (h : x = y) {W : C} (m : (E.pullback y).total ⟶ W) :
    (eqToHom (pullback_eq h.symm)).f ≫ (eqToHom (pullback_eq h)).f ≫ m = m := by
  subst h; simp only [eqToHom_refl, DisplayDifferentialBundle.id_f, Category.id_comp]

private lemma compLift_assoc {E F G H : DualDifferentialBundle C D}
    (φ : Hom E F) (ψ : Hom F G) (χ : Hom G H) :
    eqToHom (pullback_eq (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm) ≫
        compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom ≫
          compLift φ.baseMap ψ.baseMap ψ.back ψ.back_baseHom =
      compLift φ.baseMap (ψ.baseMap ≫ χ.baseMap)
        (compLift ψ.baseMap χ.baseMap χ.back χ.back_baseHom ≫ ψ.back)
        (by simp [DisplayDifferentialBundle.comp_baseHom, compLift_baseHom, ψ.back_baseHom]) := by
  let eSymm :
      H.toBundle.pullback (φ.baseMap ≫ ψ.baseMap ≫ χ.baseMap) ⟶
        H.toBundle.pullback ((φ.baseMap ≫ ψ.baseMap) ≫ χ.baseMap) :=
    eqToHom (pullback_eq (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm)
  let eFwd :
      H.toBundle.pullback ((φ.baseMap ≫ ψ.baseMap) ≫ χ.baseMap) ⟶
        H.toBundle.pullback (φ.baseMap ≫ ψ.baseMap ≫ χ.baseMap) :=
    eqToHom (pullback_eq (Category.assoc φ.baseMap ψ.baseMap χ.baseMap))
  have hback23 : (compLift ψ.baseMap χ.baseMap χ.back χ.back_baseHom ≫ ψ.back).baseHom =
      𝟙 F.base := by
    simp [DisplayDifferentialBundle.comp_baseHom, compLift_baseHom, ψ.back_baseHom]
  change eSymm ≫
      compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom ≫
        compLift φ.baseMap ψ.baseMap ψ.back ψ.back_baseHom =
    compLift φ.baseMap (ψ.baseMap ≫ χ.baseMap)
      (compLift ψ.baseMap χ.baseMap χ.back χ.back_baseHom ≫ ψ.back) hback23
  have hpbF : IsPullback (F.toBundle.pullback φ.baseMap).proj
      (F.toBundle.pullbackMap φ.baseMap).f φ.baseMap F.toBundle.proj :=
    F.toBundle.isPullback_pb φ.baseMap
  have hpbG : IsPullback (G.toBundle.pullback ψ.baseMap).proj
      (G.toBundle.pullbackMap ψ.baseMap).f ψ.baseMap G.toBundle.proj :=
    G.toBundle.isPullback_pb ψ.baseMap
  apply DisplayDifferentialBundle.hom_ext; apply hpbF.hom_ext
  · have h1 : (eSymm ≫
        compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom ≫
          compLift φ.baseMap ψ.baseMap ψ.back ψ.back_baseHom).f ≫
          (F.toBundle.pullback φ.baseMap).proj =
        eSymm.f ≫ (compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom).f ≫
          (G.toBundle.pullback (φ.baseMap ≫ ψ.baseMap)).proj := by
      simp only [DisplayDifferentialBundle.comp_f, Category.assoc]
      exact congrArg (fun m ↦ eSymm.f ≫
        (compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom).f ≫ m)
        (compLift_f_fst φ.baseMap ψ.baseMap ψ.back ψ.back_baseHom)
    have h2 : eSymm.f ≫ (compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom).f ≫
          (G.toBundle.pullback (φ.baseMap ≫ ψ.baseMap)).proj =
        (H.toBundle.pullback (φ.baseMap ≫ ψ.baseMap ≫ χ.baseMap)).proj :=
      (congrArg (eSymm.f ≫ ·)
        (compLift_f_fst (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom)).trans
        (eqToHom_pullback_fst (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm _)
    have h3 : (H.toBundle.pullback (φ.baseMap ≫ ψ.baseMap ≫ χ.baseMap)).proj =
        (compLift φ.baseMap (ψ.baseMap ≫ χ.baseMap)
          (compLift ψ.baseMap χ.baseMap χ.back χ.back_baseHom ≫ ψ.back) hback23).f ≫
          (F.toBundle.pullback φ.baseMap).proj :=
      (compLift_f_fst φ.baseMap (ψ.baseMap ≫ χ.baseMap) _ hback23).symm
    exact h1.trans (h2.trans h3)
  · have hmid : eSymm.f ≫
          (compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom).f ≫
            (liftPullback φ.baseMap ψ.baseMap).f =
        (liftPullback φ.baseMap (ψ.baseMap ≫ χ.baseMap)).f ≫
          (compLift ψ.baseMap χ.baseMap χ.back χ.back_baseHom).f := by
      apply hpbG.hom_ext
      · have h1 : (eSymm.f ≫
              (compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom).f ≫
                (liftPullback φ.baseMap ψ.baseMap).f) ≫
                (G.toBundle.pullback ψ.baseMap).proj =
            (eSymm.f ≫ (H.toBundle.pullback ((φ.baseMap ≫ ψ.baseMap) ≫ χ.baseMap)).proj) ≫
              φ.baseMap := by
          have ha : (eSymm.f ≫
                (compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom).f ≫
                  (liftPullback φ.baseMap ψ.baseMap).f) ≫
                  (G.toBundle.pullback ψ.baseMap).proj =
              eSymm.f ≫ ((compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom).f ≫
                (G.toBundle.pullback (φ.baseMap ≫ ψ.baseMap)).proj) ≫ φ.baseMap :=
            (Category.assoc _ _ _).trans
              ((congrArg (eSymm.f ≫ ·) ((Category.assoc _ _ _).trans
                (congrArg ((compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back
                    χ.back_baseHom).f ≫ ·)
                  (liftPullback_f_fst φ.baseMap ψ.baseMap)))).trans
                (congrArg (eSymm.f ≫ ·) (Category.assoc _ _ _).symm))
          have hb : eSymm.f ≫ ((compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back
                χ.back_baseHom).f ≫
                (G.toBundle.pullback (φ.baseMap ≫ ψ.baseMap)).proj) ≫ φ.baseMap =
              (eSymm.f ≫ (H.toBundle.pullback ((φ.baseMap ≫ ψ.baseMap) ≫ χ.baseMap)).proj) ≫
                φ.baseMap :=
            (congrArg (fun m ↦ eSymm.f ≫ m ≫ φ.baseMap)
              (compLift_f_fst (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom)).trans
              (Category.assoc _ _ _).symm
          exact ha.trans hb
        have h2 : (eSymm.f ≫ (H.toBundle.pullback ((φ.baseMap ≫ ψ.baseMap) ≫ χ.baseMap)).proj) ≫
              φ.baseMap =
            ((liftPullback φ.baseMap (ψ.baseMap ≫ χ.baseMap)).f ≫
              (compLift ψ.baseMap χ.baseMap χ.back χ.back_baseHom).f) ≫
              (G.toBundle.pullback ψ.baseMap).proj := by
          have ha : (eSymm.f ≫ (H.toBundle.pullback ((φ.baseMap ≫ ψ.baseMap) ≫ χ.baseMap)).proj) ≫
                φ.baseMap =
              (liftPullback φ.baseMap (ψ.baseMap ≫ χ.baseMap)).f ≫
                (H.toBundle.pullback (ψ.baseMap ≫ χ.baseMap)).proj :=
            (congrArg (· ≫ φ.baseMap)
              (eqToHom_pullback_fst (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm _)).trans
              (liftPullback_f_fst φ.baseMap (ψ.baseMap ≫ χ.baseMap)).symm
          have hb : (liftPullback φ.baseMap (ψ.baseMap ≫ χ.baseMap)).f ≫
                (H.toBundle.pullback (ψ.baseMap ≫ χ.baseMap)).proj =
              ((liftPullback φ.baseMap (ψ.baseMap ≫ χ.baseMap)).f ≫
                (compLift ψ.baseMap χ.baseMap χ.back χ.back_baseHom).f) ≫
                (G.toBundle.pullback ψ.baseMap).proj :=
            (congrArg ((liftPullback φ.baseMap (ψ.baseMap ≫ χ.baseMap)).f ≫ ·)
              (compLift_f_fst ψ.baseMap χ.baseMap χ.back χ.back_baseHom).symm).trans
              (Category.assoc _ _ _).symm
          exact ha.trans hb
        exact h1.trans h2
      · have ha : eFwd.f ≫ (liftPullback φ.baseMap (ψ.baseMap ≫ χ.baseMap)).f ≫
              (liftPullback ψ.baseMap χ.baseMap).f =
            (liftPullback (φ.baseMap ≫ ψ.baseMap) χ.baseMap).f := by
          have ha0 := congrArg PreDifferentialBundle.Hom.f
            (liftPullback_assoc (E := E) (F := F) (G := G) (H := H)
              φ.baseMap ψ.baseMap χ.baseMap)
          simpa only [DisplayDifferentialBundle.comp_f, Category.assoc] using ha0
        have hstep1 :
            (eSymm.f ≫
              (compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom).f ≫
                (liftPullback φ.baseMap ψ.baseMap).f) ≫
                (G.toBundle.pullbackMap ψ.baseMap).f =
            eSymm.f ≫ (liftPullback (φ.baseMap ≫ ψ.baseMap) χ.baseMap).f ≫ χ.back.f := by
          rw [Category.assoc eSymm.f,
            Category.assoc (compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap _ _).f,
            liftPullback_f_snd, compLift_f_snd]
        have hstep2a :
            eSymm.f ≫ (liftPullback (φ.baseMap ≫ ψ.baseMap) χ.baseMap).f ≫ χ.back.f =
              eSymm.f ≫ eFwd.f ≫
                (liftPullback φ.baseMap (ψ.baseMap ≫ χ.baseMap)).f ≫
                  (liftPullback ψ.baseMap χ.baseMap).f ≫ χ.back.f := by
          rw [← ha, Category.assoc eFwd.f,
            Category.assoc (liftPullback φ.baseMap (ψ.baseMap ≫ χ.baseMap)).f]
        have hstep2b :
            eSymm.f ≫ eFwd.f ≫
                (liftPullback φ.baseMap (ψ.baseMap ≫ χ.baseMap)).f ≫
                  (liftPullback ψ.baseMap χ.baseMap).f ≫ χ.back.f =
              ((liftPullback φ.baseMap (ψ.baseMap ≫ χ.baseMap)).f ≫
                (compLift ψ.baseMap χ.baseMap χ.back χ.back_baseHom).f) ≫
                  (G.toBundle.pullbackMap ψ.baseMap).f :=
          (eqToHom_pullback_cancel (E := H.toBundle)
            (Category.assoc φ.baseMap ψ.baseMap χ.baseMap) _).trans
            ((congrArg ((liftPullback φ.baseMap (ψ.baseMap ≫ χ.baseMap)).f ≫ ·)
              (compLift_f_snd ψ.baseMap χ.baseMap χ.back χ.back_baseHom).symm).trans
              (Category.assoc _ _ _).symm)
        exact hstep1.trans (hstep2a.trans hstep2b)
    have hL :
        (eSymm ≫
            compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom ≫
              compLift φ.baseMap ψ.baseMap ψ.back ψ.back_baseHom).f ≫
            (F.toBundle.pullbackMap φ.baseMap).f =
          (eSymm.f ≫
            (compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom).f ≫
            (liftPullback φ.baseMap ψ.baseMap).f) ≫ ψ.back.f := by
      rw [DisplayDifferentialBundle.comp_f, DisplayDifferentialBundle.comp_f,
        Category.assoc eSymm.f,
        Category.assoc (compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap _ _).f,
        compLift_f_snd,
        ← Category.assoc (compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap _ _).f,
        ← Category.assoc eSymm.f]
    have hR :
        (compLift φ.baseMap (ψ.baseMap ≫ χ.baseMap)
            (compLift ψ.baseMap χ.baseMap χ.back χ.back_baseHom ≫ ψ.back) hback23).f ≫
            (F.toBundle.pullbackMap φ.baseMap).f =
          ((liftPullback φ.baseMap (ψ.baseMap ≫ χ.baseMap)).f ≫
            (compLift ψ.baseMap χ.baseMap χ.back χ.back_baseHom).f) ≫ ψ.back.f := by
      rw [compLift_f_snd, DisplayDifferentialBundle.comp_f,
        Category.assoc (liftPullback φ.baseMap _).f]
    exact hL.trans ((congrArg (· ≫ ψ.back.f) hmid).trans hR.symm)

private lemma compLift_id_left_aux {E F : DualDifferentialBundle C D} (φ : Hom E F) :
    compLift (𝟙 E.base) φ.baseMap φ.back φ.back_baseHom ≫ E.toBundle.pullbackMap (𝟙 E.base) =
      liftPullback (𝟙 E.base) φ.baseMap ≫ φ.back :=
  E.toBundle.pullbackLiftHom_comp_pullbackMap _ _ _ _

/-- Category structure on `DualDifferentialBundle C D` (`\mathrm{DBun}_D^\circ(C)`). -/
instance instCategory : Category.{v} (DualDifferentialBundle C D) where
  Hom := Hom
  id E := { baseMap := 𝟙 E.base, back := E.toBundle.pullbackMap (𝟙 E.base),
             back_baseHom := E.toBundle.pullbackMap_baseHom (𝟙 E.base) }
  comp φ ψ :=
    { baseMap := φ.baseMap ≫ ψ.baseMap
      back := compLift φ.baseMap ψ.baseMap ψ.back ψ.back_baseHom ≫ φ.back
      back_baseHom := by
        simp [DisplayDifferentialBundle.comp_baseHom, compLift_baseHom, φ.back_baseHom] }
  id_comp {E F} φ := by
    refine Hom.ext (Category.id_comp φ.baseMap) ?_
    change eqToHom (pullback_eq (Category.id_comp φ.baseMap)).symm ≫
      compLift (𝟙 E.base) φ.baseMap φ.back φ.back_baseHom ≫
        E.toBundle.pullbackMap (𝟙 E.base) = φ.back
    rw [compLift_id_left_aux, ← Category.assoc, liftPullback_id_left, eqToHom_trans,
      eqToHom_refl, Category.id_comp]
  comp_id {E F} φ := by
    refine Hom.ext (Category.comp_id φ.baseMap) ?_
    change eqToHom (pullback_eq (Category.comp_id φ.baseMap)).symm ≫
      compLift φ.baseMap (𝟙 F.base) (F.toBundle.pullbackMap (𝟙 F.base))
        (F.toBundle.pullbackMap_baseHom (𝟙 F.base)) ≫ φ.back = φ.back
    rw [← Category.assoc, compLift_id_right φ, eqToHom_trans, eqToHom_refl, Category.id_comp]
  assoc {E F G H} φ ψ χ := by
    refine Hom.ext (Category.assoc φ.baseMap ψ.baseMap χ.baseMap) ?_
    have hca :
        eqToHom (pullback_eq (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm) ≫
            compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom ≫
              compLift φ.baseMap ψ.baseMap ψ.back ψ.back_baseHom =
          compLift φ.baseMap (ψ.baseMap ≫ χ.baseMap)
            (compLift ψ.baseMap χ.baseMap χ.back χ.back_baseHom ≫ ψ.back) _ :=
      compLift_assoc φ ψ χ
    calc
      eqToHom (pullback_eq (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm) ≫
          compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom ≫
            compLift φ.baseMap ψ.baseMap ψ.back ψ.back_baseHom ≫ φ.back
        = (eqToHom (pullback_eq (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm) ≫
            compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.back χ.back_baseHom ≫
              compLift φ.baseMap ψ.baseMap ψ.back ψ.back_baseHom) ≫ φ.back := by
            simp only [Category.assoc]
      _ = compLift φ.baseMap (ψ.baseMap ≫ χ.baseMap)
            (compLift ψ.baseMap χ.baseMap χ.back χ.back_baseHom ≫ ψ.back) _ ≫ φ.back :=
          congrArg (· ≫ φ.back) hca

theorem id_def (E : DualDifferentialBundle C D) :
    (𝟙 E : E ⟶ E) = Hom.mk (𝟙 E.base) (E.toBundle.pullbackMap (𝟙 E.base))
      (E.toBundle.pullbackMap_baseHom (𝟙 E.base)) := by rfl
theorem comp_def {E F G : DualDifferentialBundle C D} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ : E ⟶ G) = Hom.mk (φ.baseMap ≫ ψ.baseMap)
      (compLift φ.baseMap ψ.baseMap ψ.back ψ.back_baseHom ≫ φ.back)
      ((φ ≫ ψ).back_baseHom) := by rfl
@[simp] theorem id_baseMap (E : DualDifferentialBundle C D) :
    (𝟙 E : E ⟶ E).baseMap = 𝟙 E.base := by rfl
@[simp] theorem id_back (E : DualDifferentialBundle C D) :
    (𝟙 E : E ⟶ E).back = E.toBundle.pullbackMap (𝟙 E.base) := by rfl
@[simp] theorem comp_baseMap {E F G : DualDifferentialBundle C D} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ).baseMap = φ.baseMap ≫ ψ.baseMap := by rfl
@[simp] theorem comp_back {E F G : DualDifferentialBundle C D} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ).back = compLift φ.baseMap ψ.baseMap ψ.back ψ.back_baseHom ≫ φ.back := by rfl

variable (C D) in
/-- The base forgetful functor `DualDifferentialBundle C D ⥤ C`. -/
@[expose] def baseFunctor : DualDifferentialBundle C D ⥤ C where
  obj E := E.base
  map φ := φ.baseMap

theorem baseFunctor_def :
    baseFunctor C D = { obj := fun E ↦ E.base, map := fun φ ↦ φ.baseMap } := rfl
@[simp] theorem baseFunctor_obj (E : DualDifferentialBundle C D) :
    (baseFunctor C D).obj E = E.base := rfl
@[simp] theorem baseFunctor_map {E F : DualDifferentialBundle C D} (φ : E ⟶ F) :
    (baseFunctor C D).map φ = φ.baseMap := rfl

end CategoryStructure

end DualDifferentialBundle

end DualCategory

section Witnesses

open MonoidalCategory

/-- Tangent category instance on `AddCommGrpCat` for the display bundle witness. -/
local instance instTangentCategoryAddCommGrpDisplayWitness :
    TangentCategory AddCommGrpCat.{u} := addCommGrpCatTangent.{u}

local instance instIsTangentDisplayClassAddCommGrpWitness :
    IsTangentDisplayClass
      (@IsTangentSubmersion.morphismProperty AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}) :=
  IsTangentDisplayClass.addCommGrpCat.{u}

local instance instIsProperAddCommGrpWitness :
    IsTangentDisplayClass.IsProper
      (@IsTangentSubmersion.morphismProperty AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}) :=
  IsTangentDisplayClass.isProper_addCommGrpCat.{u}

/-- Cartesian monoidal instance on `AddCommGrpCat` for the display bundle witness. -/
local instance instCartesianMonoidalAddCommGrpWitness :
    CartesianMonoidalCategory AddCommGrpCat.{u} :=
  AddCommGrpCat.cartesianMonoidalCategory.{u}

/-- Non-degenerate display differential bundle witness: the tangent display differential bundle of
`ULift.{u} ℤ` in `(AddCommGrpCat.{u}, addCommGrpCatTangent.{u})` relative to tangent submersions. -/
private def intTangentDisplayDifferentialBundle :
    @DisplayDifferentialBundle AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
      (@IsTangentSubmersion.morphismProperty AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}) :=
  tangentDisplayDifferentialBundle AddCommGrpCat.{u}
    (@IsTangentSubmersion.morphismProperty AddCommGrpCat.{u} _ addCommGrpCatTangent.{u})
    (AddCommGrpCat.of (ULift.{u} ℤ))

example : ¬ IsIso intTangentDisplayDifferentialBundle.{u}.proj :=
  intTangentDifferentialBundle_not_isIso_proj.{u}

/-- The dual display differential bundle of `ULift.{u} ℤ` in `AddCommGrpCat.{u}`. -/
private def intDualDifferentialBundle :
    @DualDifferentialBundle AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
      (@IsTangentSubmersion.morphismProperty AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}) :=
  ⟨intTangentDisplayDifferentialBundle.{u}⟩

/-- Non-identity endomorphism of `intDualDifferentialBundle.{u}` with `baseMap = 2 • 𝟙 _`. -/
private def dualTwoSmulEndo :
    @DualDifferentialBundle.Hom AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
      (@IsTangentSubmersion.morphismProperty AddCommGrpCat.{u} _ addCommGrpCatTangent.{u})
      IsTangentDisplayClass.addCommGrpCat.{u}
      intDualDifferentialBundle.{u} intDualDifferentialBundle.{u} where
  baseMap := (2 : ℕ) • 𝟙 intDualDifferentialBundle.{u}.base
  back :=
    { f := intTangentDisplayDifferentialBundle.{u}.pbFst
          ((2 : ℕ) • 𝟙 intDualDifferentialBundle.{u}.base) ≫
        intTangentDisplayDifferentialBundle.{u}.zero
      lift_comm := by
        let E := intTangentDisplayDifferentialBundle.{u}
        let f : E.base ⟶ E.base := (2 : ℕ) • 𝟙 E.base
        change E.pullbackLift f ≫ T.map (E.pbFst f ≫ E.zero) = (E.pbFst f ≫ E.zero) ≫ E.liftMap
        have hz : zero.app E.base ≫ T.map E.zero = E.zero ≫ zero.app E.total :=
          (zero.naturality E.zero).symm
        rw [T.map_comp, DisplayDifferentialBundle.pullbackLift_map_fst_assoc, Category.assoc, hz,
          ← E.zero_liftMap] }
  back_baseHom := by
    let E := intTangentDisplayDifferentialBundle.{u}
    let f : E.base ⟶ E.base := (2 : ℕ) • 𝟙 E.base
    let back : E.pullback f ⟶ E :=
      { f := E.pbFst f ≫ E.zero
        lift_comm := by
          change E.pullbackLift f ≫ T.map (E.pbFst f ≫ E.zero) =
            (E.pbFst f ≫ E.zero) ≫ E.liftMap
          have hz : zero.app E.base ≫ T.map E.zero = E.zero ≫ zero.app E.total :=
            (zero.naturality E.zero).symm
          rw [T.map_comp, DisplayDifferentialBundle.pullbackLift_map_fst_assoc, Category.assoc, hz,
            ← E.zero_liftMap] }
    apply Eq.symm
    apply back.eq_baseHom_of_proj
    change (E.pbFst f ≫ E.zero) ≫ E.proj = E.pbFst f ≫ 𝟙 E.base; rw [Category.assoc, E.zero_proj]

example : dualTwoSmulEndo.{u} ≠ 𝟙 intDualDifferentialBundle.{u} := by
  intro h
  have hb : dualTwoSmulEndo.{u}.baseMap = 𝟙 intDualDifferentialBundle.{u}.base :=
    congrArg DualDifferentialBundle.Hom.baseMap h
  have h1 := ConcreteCategory.congr_hom hb (ULift.up (1 : ℤ))
  have h2 : ((2 : ℕ) • 𝟙 (AddCommGrpCat.of (ULift.{u} ℤ))) (ULift.up (1 : ℤ)) =
      ULift.up (2 : ℤ) := by rw [two_nsmul]; rfl
  have h3 := congrArg ULift.down (h2.symm.trans h1); change (2 : ℤ) = (1 : ℤ) at h3; omega

example : dualTwoSmulEndo.{u}.back.f ≠ 0 := by
  let E := intTangentDisplayDifferentialBundle.{u}
  intro h
  have h0 : (intDualDifferentialBundle.{u}.toBundle.pullback
      dualTwoSmulEndo.{u}.baseMap).zero ≫ dualTwoSmulEndo.{u}.back.f = 0 := by
    rw [h, Limits.comp_zero]
  have h1 : E.pullbackZero dualTwoSmulEndo.{u}.baseMap ≫ dualTwoSmulEndo.{u}.back.f = E.zero :=
    dualTwoSmulEndo.{u}.back_zero
  have hid : 𝟙 E.base = 0 := by
    rw [← E.zero_proj, ← h1]
    exact (congrArg (· ≫ E.proj) h0).trans Limits.zero_comp
  have hev := congrArg ULift.down (ConcreteCategory.congr_hom hid (ULift.up (1 : ℤ)))
  change (1 : ℤ) = (0 : ℤ) at hev; omega

example : ¬ IsIso dualTwoSmulEndo.{u}.back.f := by
  let E := intTangentDisplayDifferentialBundle.{u}
  let G := AddCommGrpCat.of (ULift.{u} ℤ)
  let f : E.base ⟶ E.base := (2 : ℕ) • 𝟙 E.base
  intro hiso
  have hiso' : IsIso (E.pbFst f ≫ E.zero) := hiso
  have hw : (0 : G ⟶ E.base) ≫ f =
      CartesianMonoidalCategory.lift (0 : G ⟶ G) (𝟙 G) ≫ E.proj := by
    have hz0 : (0 : G ⟶ E.base) ≫ f = (0 : G ⟶ E.base) := Limits.zero_comp
    rw [hz0]
    change (0 : G ⟶ G) =
      CartesianMonoidalCategory.lift (0 : G ⟶ G) (𝟙 G) ≫ CartesianMonoidalCategory.fst G G
    rw [CartesianMonoidalCategory.lift_fst]
  let v : G ⟶ E.pbObj f :=
    E.pbLift f 0 (CartesianMonoidalCategory.lift (0 : G ⟶ G) (𝟙 G)) hw
  have hvfst : v ≫ E.pbFst f = 0 := E.pbLift_fst f _ _ _
  have hvsnd : v ≫ E.pbSnd f = CartesianMonoidalCategory.lift (0 : G ⟶ G) (𝟙 G) :=
    E.pbLift_snd f _ _ _
  have hv0 : v ≫ (E.pbFst f ≫ E.zero) = (0 : G ⟶ E.pbObj f) ≫ (E.pbFst f ≫ E.zero) := by
    rw [← Category.assoc v (E.pbFst f) E.zero, hvfst, Limits.zero_comp, Limits.zero_comp]
  have hv := (cancel_mono (E.pbFst f ≫ E.zero)).mp hv0
  have hsnd1 : (v ≫ E.pbSnd f) ≫ (CartesianMonoidalCategory.snd G G : E.total ⟶ G) = 𝟙 G :=
    (congrArg (· ≫ (CartesianMonoidalCategory.snd G G : E.total ⟶ G)) hvsnd).trans
      (CartesianMonoidalCategory.lift_snd (0 : G ⟶ G) (𝟙 G))
  have hsnd2 : (v ≫ E.pbSnd f) ≫ (CartesianMonoidalCategory.snd G G : E.total ⟶ G) = 0 :=
    (Category.assoc _ _ _).trans
      ((congrArg (· ≫ E.pbSnd f ≫ (CartesianMonoidalCategory.snd G G : E.total ⟶ G)) hv).trans
        Limits.zero_comp)
  have hev := congrArg ULift.down
    (ConcreteCategory.congr_hom (hsnd1.symm.trans hsnd2) (ULift.up (1 : ℤ)))
  change (1 : ℤ) = (0 : ℤ) at hev; omega

end Witnesses

end

end PaperLib.CategoryTheory.TangentCategory
