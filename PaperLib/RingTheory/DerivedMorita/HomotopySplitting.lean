module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Idempotents.Basic

import PaperLib.RepresentationTheory.SiltingMutation.Defs
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.CategoryTheory.Triangulated.LiftingObstruction

/-!
# Countable Homotopy Splitting and Semiring-Linear Derived Categories

This module proves Bökstedt–Neeman idempotent completeness from countable coproducts in
pretriangulated categories, transfers coproducts and idempotent completeness to unbounded homotopy
and derived categories, generalizes `R`-linear enrichment of categorical centers, additive
localizations, shifts, and derived categories from rings to arbitrary semirings `R` (`rfl`-equal to
Mathlib's `[Ring R]` instances), and proves nontriviality and idempotent-splitting witnesses on
`HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ)` and `DerivedCategory (ModuleCat.{0} ℤ)`.

## Main declarations

* `CategoryTheory.Pretriangulated.isIdempotentComplete_of_hasCoproductsOfShape_nat`,
  `HomotopyCategory.instPreservesColimitDiscreteQuotient`,
  `HomotopyCategory.instPreservesColimitsOfShapeDiscreteQuotient`,
  `HomotopyCategory.instHasCoproductsOfShape`, `HomotopyCategory.instIsIdempotentComplete`:
  Bökstedt–Neeman idempotent splitting and unbounded homotopy coproducts.
* `CategoryTheory.Localization.preservesCoproduct_of_hasRightCalculusOfFractions`,
  `CategoryTheory.Localization.preservesCoproductsOfShape_of_hasRightCalculusOfFractions`,
  `CategoryTheory.Localization.hasCoproductsOfShape_of_hasRightCalculusOfFractions`,
  `DerivedCategory.instPreservesColimitsOfShapeDiscreteQh`,
  `DerivedCategory.instPreservesColimitsOfShapeDiscreteQ`,
  `DerivedCategory.instHasCoproductsOfShape`, `DerivedCategory.instIsIdempotentComplete`:
  coproducts in right-fraction localizations and `DerivedCategory C` under `AB4`.
* `CategoryTheory.Linear.toCatCenterOfSemiring`, `CategoryTheory.Linear.ofRingMorphismOfSemiring`,
  `CategoryTheory.Localization.linearOfSemiring`,
  `CategoryTheory.Localization.functor_linear_of_semiring`,
  `CategoryTheory.Localization.functor_linear_iff_of_semiring`,
  `CategoryTheory.Shift.linear_of_localization_of_semiring`, `DerivedCategory.instLinearOfSemiring`,
  `DerivedCategory.instFunctorLinearQhOfSemiring`, `DerivedCategory.instFunctorLinearQOfSemiring`,
  `DerivedCategory.instFunctorLinearShiftOfSemiring`,
  `DerivedCategory.instFunctorLinearSingleOfSemiring`: semiring-linear centers, localizations,
  shifts, and derived categories.
* `HomotopyCategory.not_isZero_singleFunctor_int`,
  `HomotopyCategory.instNontrivialEndSingleFunctorInt`,
  `HomotopyCategory.exists_nontrivial_idempotent_split_singleFunctor_biprod_int`,
  `DerivedCategory.not_isZero_singleFunctor_int`,
  `DerivedCategory.instNontrivialEndSingleFunctorInt`,
  `DerivedCategory.exists_nontrivial_idempotent_split_singleFunctor_biprod_int`: nontriviality and
  nontrivial idempotent-splitting witnesses on `K(Mod-ℤ)` and `D(Mod-ℤ)`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory Category Limits Pretriangulated ZeroObject

universe t w v v₁ v₂ u u₁ u₂

namespace CategoryTheory.Pretriangulated
section BokstedtNeeman
variable {T : Type u} [Category.{v} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

private lemma exists_split_of_id_sub [HasCoproductsOfShape ℕ T] {X : T} {e : X ⟶ X}
    (he : e ≫ e = e) : ∃ (Y : T) (i : Y ⟶ X) (r : X ⟶ Y), i ≫ r = 𝟙 Y ∧ r ≫ i = 𝟙 X - e := by
  let f : X ⟶ X := 𝟙 X - e
  have hef : e ≫ f = 0 := by simp [f, Preadditive.comp_sub, he]
  have hfe : f ≫ e = 0 := by simp [f, Preadditive.sub_comp, he]
  have hff : f ≫ f = f := by simp [f, Preadditive.sub_comp, Preadditive.comp_sub, he]
  have hef_sum : e + f = 𝟙 X := by simp [f]
  let F : ℕ → T := fun _ ↦ X
  let Ψ : ∐ F ⟶ ∐ F := Sigma.desc fun m ↦ e ≫ Sigma.ι F m + f ≫ Sigma.ι F (m + 1)
  let Φ : ∐ F ⟶ ∐ F := Sigma.desc fun
    | 0 => e ≫ Sigma.ι F 0 | m + 1 => e ≫ Sigma.ι F (m + 1) + f ≫ Sigma.ι F m
  have hΨΦ : Ψ ≫ Φ = 𝟙 (∐ F) := Sigma.hom_ext _ _ fun
    | 0 => by
      simp only [Ψ, Φ, Sigma.ι_comp_desc_assoc, Preadditive.add_comp, assoc, Sigma.ι_comp_desc,
        Preadditive.comp_add, reassoc_of% he, reassoc_of% hfe, reassoc_of% hff, zero_comp, zero_add]
      rw [← Preadditive.add_comp, hef_sum, id_comp, comp_id]
    | m + 1 => by
      simp only [Ψ, Φ, Sigma.ι_comp_desc_assoc, Preadditive.add_comp, assoc, Sigma.ι_comp_desc,
        Preadditive.comp_add, reassoc_of% he, reassoc_of% hef, reassoc_of% hfe, reassoc_of% hff,
        zero_comp, add_zero, zero_add]
      rw [← Preadditive.add_comp, hef_sum, id_comp, comp_id]
  let π₀ : ∐ F ⟶ X := Sigma.desc fun | 0 => 𝟙 X | _ + 1 => 0
  have hι₀π₀ : Sigma.ι F 0 ≫ π₀ = 𝟙 X := by simp [π₀]
  have hιsπ₀ : ∀ m : ℕ, Sigma.ι F (m + 1) ≫ π₀ = 0 := fun _ ↦ by simp [π₀]
  have hΦΨ : 𝟙 (∐ F) - Φ ≫ Ψ = π₀ ≫ f ≫ Sigma.ι F 0 := Sigma.hom_ext _ _ fun
    | 0 => by
      simp only [Preadditive.comp_sub, Φ, Ψ, Sigma.ι_comp_desc_assoc, assoc, Sigma.ι_comp_desc,
        Preadditive.comp_add, reassoc_of% he, reassoc_of% hef, zero_comp, add_zero,
        reassoc_of% hι₀π₀]
      rw [comp_id, id_comp, Preadditive.sub_comp, id_comp]
    | m + 1 => by
      simp only [Preadditive.comp_sub, Φ, Ψ, Sigma.ι_comp_desc_assoc, Preadditive.add_comp, assoc,
        Sigma.ι_comp_desc, Preadditive.comp_add, reassoc_of% he, reassoc_of% hef, reassoc_of% hfe,
        reassoc_of% hff, zero_comp, add_zero, zero_add, reassoc_of% (hιsπ₀ m)]
      rw [← Preadditive.add_comp, hef_sum, id_comp, comp_id, sub_self]
  obtain ⟨Y, j, w, htr⟩ := distinguished_cocone_triangle₁ Φ
  have : Mono j := (Triangle.mk j Φ w).mono₁ htr ((Triangle.isSplitEpi_mor₂_iff htr).mp ⟨⟨Ψ, hΨΦ⟩⟩)
  obtain ⟨r', hr'⟩ := (Triangle.mk j Φ w).coyoneda_exact₂ htr (𝟙 (∐ F) - Φ ≫ Ψ)
    (by dsimp; rw [Preadditive.sub_comp, id_comp, assoc, hΨΦ, comp_id, sub_self])
  dsimp at r' hr'
  have hjr' : j ≫ r' = 𝟙 Y := by
    rw [← cancel_mono j, assoc, ← hr', Preadditive.comp_sub, comp_id, id_comp]
    have hjΦ : j ≫ Φ = 0 := comp_distTriang_mor_zero₁₂ _ htr
    rw [← assoc, hjΦ, zero_comp, sub_zero]
  refine ⟨Y, j ≫ π₀, f ≫ Sigma.ι F 0 ≫ r', ?_, ?_⟩
  · rw [← cancel_mono j]
    calc ((j ≫ π₀) ≫ f ≫ Sigma.ι F 0 ≫ r') ≫ j = j ≫ (π₀ ≫ f ≫ Sigma.ι F 0) ≫ (r' ≫ j) := by simp
      _ = j ≫ (r' ≫ j) ≫ (r' ≫ j) := by rw [← hΦΨ, hr']
      _ = 𝟙 Y ≫ j := by simp [reassoc_of% hjr']
  · calc (f ≫ Sigma.ι F 0 ≫ r') ≫ j ≫ π₀ = f ≫ Sigma.ι F 0 ≫ (r' ≫ j) ≫ π₀ := by simp
      _ = f ≫ (Sigma.ι F 0 ≫ π₀) ≫ f ≫ (Sigma.ι F 0 ≫ π₀) := by rw [← hr', hΦΨ]; simp only [assoc]
      _ = f := by rw [hι₀π₀, id_comp, comp_id, hff]

/-- **Bökstedt–Neeman Idempotent Splitting**: every pretriangulated category admitting countable
coproducts (`HasCoproductsOfShape ℕ T`) is idempotent complete. -/
theorem isIdempotentComplete_of_hasCoproductsOfShape_nat [HasCoproductsOfShape ℕ T] :
    IsIdempotentComplete T where
  idempotents_split _ e he :=
    let ⟨Y, i, r, hir, hri⟩ := exists_split_of_id_sub (Idempotents.idem_of_id_sub_idem e he)
    ⟨Y, i, r, hir, by simpa using hri⟩
end BokstedtNeeman
end CategoryTheory.Pretriangulated

namespace HomotopyCategory
section Coproducts
variable {J : Type*} {A : Type u} [Category.{v} A] [Preadditive A]

private lemma quotient_map_cofan_ext [HasCoproductsOfShape J A] {X : J → CochainComplex A ℤ}
    {g_inj : ∀ j : J, X j ⟶ ∐ X} (hc : IsColimit (Cofan.mk (∐ X) g_inj))
    {N : CochainComplex A ℤ} {f g : ∐ X ⟶ N} (hfg : ∀ j : J, (quotient A (.up ℤ)).map
      (g_inj j ≫ f) = (quotient A (.up ℤ)).map (g_inj j ≫ g)) :
    (quotient A (.up ℤ)).map f = (quotient A (.up ℤ)).map g := by
  have hhom : ∀ j : J, Nonempty (Homotopy (g_inj j ≫ (f - g)) 0) := fun j ↦ ⟨homotopyOfEq _ _
    (by rw [Preadditive.comp_sub, Functor.map_sub, Functor.map_zero, hfg j, sub_self])⟩
  let H : ∀ j : J, Homotopy (g_inj j ≫ (f - g)) 0 := fun j ↦ (hhom j).some
  have evalIsColim : ∀ n : ℤ, IsColimit (Cofan.mk ((∐ X).X n) fun j ↦ (g_inj j).f n) := fun n ↦
    isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval A (.up ℤ) n) X g_inj hc
  let h : ∀ n : ℤ, (∐ X).X (n + 1) ⟶ N.X n := fun n ↦
    Cofan.IsColimit.desc (evalIsColim (n + 1)) fun j ↦ (H j).hom (n + 1) n
  have hfac : ∀ (j : J) (n : ℤ), (g_inj j).f (n + 1) ≫ h n = (H j).hom (n + 1) n := fun j n ↦
    Cofan.IsColimit.fac (evalIsColim (n + 1)) _ j
  have htot : Homotopy (f - g) 0 := Homotopy.mkCochainComplexInt (f - g) h fun n ↦
    Cofan.IsColimit.hom_ext (evalIsColim (n + 1)) _ _ fun j ↦ by
      have hc_j := (H j).comm (n + 1)
      rw [dNext_eq _ (ComplexShape.up_mk (n + 1) (n + 1 + 1) rfl),
        prevD_eq _ (ComplexShape.up_mk n (n + 1) rfl), HomologicalComplex.zero_f, add_zero,
        HomologicalComplex.comp_f] at hc_j
      dsimp [cofan_mk_inj]
      rw [Preadditive.comp_add, ← assoc, (g_inj j).comm (n + 1) (n + 1 + 1), assoc,
        hfac j (n + 1), ← assoc, hfac j n]
      exact hc_j
  rw [← sub_eq_zero, ← Functor.map_sub, eq_of_homotopy _ _ htot, Functor.map_zero]

/-- The homotopy quotient functor `CochainComplex A ℤ ⥤ HomotopyCategory A (.up ℤ)` preserves the
coproduct of any family `X : J → CochainComplex A ℤ` when `A` admits `J`-indexed coproducts. -/
noncomputable instance instPreservesColimitDiscreteQuotient [HasCoproductsOfShape J A]
    (X : J → CochainComplex A ℤ) : PreservesColimit (Discrete.functor X) (quotient A (.up ℤ)) := by
  let Q₀ : CochainComplex A ℤ ⥤ HomotopyCategory A (.up ℤ) := quotient A (.up ℤ)
  have hc : IsColimit (Cofan.mk (∐ X) (Sigma.ι X)) := coproductIsCoproduct X
  refine preservesColimit_of_preserves_colimit_cocone hc
    ((isColimitMapCoconeCofanMkEquiv Q₀ X (Sigma.ι X)).symm ?_)
  refine Cofan.IsColimit.mk _
    (fun s ↦ by
      have hspt : Q₀.obj s.pt.as = s.pt := by cases s.pt; rfl
      exact Q₀.map (Sigma.desc fun j ↦
        (Q₀.map_surjective (s.inj j ≫ eqToHom hspt.symm)).choose) ≫ eqToHom hspt)
    (fun s j ↦ ?_) (fun s m hm ↦ ?_)
  · have hspt : Q₀.obj s.pt.as = s.pt := by cases s.pt; rfl
    rw [cofan_mk_inj, ← assoc, ← Q₀.map_comp, Sigma.ι_comp_desc,
      (Q₀.map_surjective (s.inj j ≫ eqToHom hspt.symm)).choose_spec,
      assoc, eqToHom_trans, eqToHom_refl, comp_id]
  · have hspt : Q₀.obj s.pt.as = s.pt := by cases s.pt; rfl
    obtain ⟨m₀, hm₀⟩ := Q₀.map_surjective (m ≫ eqToHom hspt.symm)
    have htr : eqToHom hspt ≫ eqToHom hspt.symm = 𝟙 _ := by simp
    rw [← cancel_mono (eqToHom hspt.symm), ← hm₀, assoc, htr, comp_id]
    refine quotient_map_cofan_ext hc fun j ↦ ?_
    have hmj := hm j; rw [cofan_mk_inj] at hmj
    rw [Q₀.map_comp, hm₀, ← assoc, hmj, Sigma.ι_comp_desc,
      (Q₀.map_surjective (s.inj j ≫ eqToHom hspt.symm)).choose_spec]

/-- The homotopy quotient functor `CochainComplex A ℤ ⥤ HomotopyCategory A (.up ℤ)` preserves all
`J`-indexed coproducts when the preadditive category `A` admits `J`-indexed coproducts. -/
noncomputable instance instPreservesColimitsOfShapeDiscreteQuotient [HasCoproductsOfShape J A] :
    PreservesColimitsOfShape (Discrete J) (quotient A (.up ℤ)) :=
  preservesColimitsOfShape_of_discrete (quotient A (.up ℤ))

/-- The unbounded cochain homotopy category `HomotopyCategory A (.up ℤ)` admits `J`-indexed
coproducts whenever the preadditive category `A` admits `J`-indexed coproducts. -/
instance instHasCoproductsOfShape [HasCoproductsOfShape J A] :
    HasCoproductsOfShape J (HomotopyCategory A (.up ℤ)) where
  has_colimit F := by
    choose X hX using fun j : J ↦ quotient_obj_surjective (F.obj ⟨j⟩)
    have : HasColimitsOfShape (Discrete J) (CochainComplex A ℤ) := inferInstance
    have eF : F ≅ Discrete.functor X ⋙ quotient A (.up ℤ) :=
      Discrete.natIso fun ⟨j⟩ ↦ eqToIso (hX j).symm
    exact hasColimit_of_iso eF

/-- The unbounded cochain homotopy category `HomotopyCategory A (.up ℤ)` is idempotent complete
whenever `A` is preadditive with a zero object, binary biproducts, and countable coproducts. -/
instance instIsIdempotentComplete [HasZeroObject A] [HasBinaryBiproducts A]
    [HasCoproductsOfShape ℕ A] : IsIdempotentComplete (HomotopyCategory A (.up ℤ)) :=
  Pretriangulated.isIdempotentComplete_of_hasCoproductsOfShape_nat
end Coproducts
end HomotopyCategory

namespace CategoryTheory.Localization
section CoproductsOfRightCalculus
private lemma sigma_map_mem {C : Type u} [Category.{v} C] (W : MorphismProperty C) (J : Type*)
    [W.IsStableUnderCoproductsOfShape J] {X₁ X₂ : J → C} [HasCoproduct X₁] [HasCoproduct X₂]
    (f : ∀ j : J, X₁ j ⟶ X₂ j) (hf : ∀ j : J, W (f j)) : W (Limits.Sigma.map f) :=
  MorphismProperty.IsStableUnderColimitsOfShape.condition (W := W) (Discrete.functor X₁)
    (Discrete.functor X₂) _ _ (coproductIsCoproduct X₁) (coproductIsCoproduct X₂)
    (Discrete.natTrans fun ⟨j⟩ ↦ f j) (fun ⟨j⟩ ↦ hf j) (Limits.Sigma.map f) (fun ⟨_⟩ ↦ by simp)

variable {C : Type u} {D : Type*} [Category.{v} C] [Category* D]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] [W.HasRightCalculusOfFractions]
  (J : Type*) [HasCoproductsOfShape J C] [W.IsStableUnderCoproductsOfShape J]

include W in
/-- If `L : C ⥤ D` is a localization functor for a morphism property `W` admitting right calculus
of fractions and closed under `J`-indexed coproducts, and `C` has `J`-indexed coproducts, then `L`
preserves the coproduct of any family `X : J → C`. -/
theorem preservesCoproduct_of_hasRightCalculusOfFractions (X : J → C) :
    PreservesColimit (Discrete.functor X) L := by
  refine preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct X)
    ((isColimitMapCoconeCofanMkEquiv L X (Sigma.ι X)).symm ?_)
  have : L.EssSurj := Localization.essSurj L W
  let φ_of (s : Cofan fun j ↦ L.obj (X j)) (j : J) : W.RightFraction (X j) (L.objPreimage s.pt) :=
    (Localization.exists_rightFraction L W (s.inj j ≫ (L.objObjPreimageIso s.pt).inv)).choose
  have hφ_of (s : Cofan fun j ↦ L.obj (X j)) (j : J) :
      s.inj j ≫ (L.objObjPreimageIso s.pt).inv = (φ_of s j).map L (Localization.inverts L W) :=
    (Localization.exists_rightFraction L W (s.inj j ≫ (L.objObjPreimageIso s.pt).inv)).choose_spec
  refine Cofan.IsColimit.mk _
    (fun s ↦ by
      have : IsIso (L.map (Limits.Sigma.map fun j ↦ (φ_of s j).s)) := Localization.inverts L W _
        (sigma_map_mem W J (fun j ↦ (φ_of s j).s) (fun j ↦ (φ_of s j).hs))
      exact inv (L.map (Limits.Sigma.map fun j ↦ (φ_of s j).s)) ≫
        L.map (Sigma.desc fun j ↦ (φ_of s j).f) ≫ (L.objObjPreimageIso s.pt).hom)
    (fun s j ↦ ?_) (fun s m hm ↦ ?_)
  · dsimp only [cofan_mk_inj]
    have : IsIso (L.map (Limits.Sigma.map fun k ↦ (φ_of s k).s)) := Localization.inverts L W _
      (sigma_map_mem W J (fun k ↦ (φ_of s k).s) (fun k ↦ (φ_of s k).hs))
    have : IsIso (L.map (φ_of s j).s) := Localization.inverts L W _ (φ_of s j).hs
    rw [← cancel_mono (L.objObjPreimageIso s.pt).inv]
    simp only [assoc, Iso.hom_inv_id, comp_id]
    rw [hφ_of s j, ← cancel_epi (L.map (φ_of s j).s), MorphismProperty.RightFraction.map_s_comp_map]
    have hcomm : (φ_of s j).s ≫ Sigma.ι X j =
        Sigma.ι (fun k ↦ (φ_of s k).X') j ≫ Limits.Sigma.map (fun k ↦ (φ_of s k).s) := by simp
    rw [← L.map_comp_assoc, hcomm, L.map_comp_assoc, IsIso.hom_inv_id_assoc,
      ← L.map_comp, Sigma.ι_comp_desc]
  · let eY : L.obj (L.objPreimage s.pt) ≅ s.pt := L.objObjPreimageIso s.pt
    have : IsIso (L.map (Limits.Sigma.map fun k ↦ (φ_of s k).s)) := Localization.inverts L W _
      (sigma_map_mem W J (fun k ↦ (φ_of s k).s) (fun k ↦ (φ_of s k).hs))
    obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction L W (m ≫ eY.inv)
    have : IsIso (L.map ψ.s) := Localization.inverts L W _ ψ.hs
    have hpull : ∀ k : J, ∃ (Z : C) (a : Z ⟶ (φ_of s k).X') (b : Z ⟶ ψ.X'),
        W (a ≫ (φ_of s k).s) ∧ (a ≫ (φ_of s k).s) ≫ Sigma.ι X k = b ≫ ψ.s ∧
          a ≫ (φ_of s k).f = b ≫ ψ.f := fun k ↦ by
      obtain ⟨rf, hrf⟩ := MorphismProperty.LeftFraction.exists_rightFraction
        (W := W) (MorphismProperty.LeftFraction.mk ((φ_of s k).s ≫ Sigma.ι X k) ψ.s ψ.hs)
      dsimp at hrf
      have heq_map : L.map (rf.s ≫ (φ_of s k).f) = L.map (rf.f ≫ ψ.f) := by
        have : IsIso (L.map rf.s) := Localization.inverts L W _ rf.hs
        have : IsIso (L.map (φ_of s k).s) := Localization.inverts L W _ (φ_of s k).hs
        have hmk := hm k; rw [cofan_mk_inj] at hmk
        have hmk' : L.map (Sigma.ι X k) ≫ (m ≫ eY.inv) = s.inj k ≫ eY.inv := by rw [← assoc, hmk]
        rw [hψ, hφ_of s k] at hmk'
        calc L.map (rf.s ≫ (φ_of s k).f)
            = L.map rf.s ≫ L.map (φ_of s k).s ≫ (φ_of s k).map L (Localization.inverts L W) := by
                rw [MorphismProperty.RightFraction.map_s_comp_map, ← L.map_comp]
          _ = L.map (rf.s ≫ (φ_of s k).s ≫ Sigma.ι X k) ≫ ψ.map L (Localization.inverts L W) := by
                rw [← hmk', L.map_comp, L.map_comp, assoc, assoc]
          _ = L.map rf.f ≫ L.map ψ.s ≫ ψ.map L (Localization.inverts L W) := by
                rw [hrf, L.map_comp, assoc]
          _ = L.map (rf.f ≫ ψ.f) := by
                rw [MorphismProperty.RightFraction.map_s_comp_map, ← L.map_comp]
      obtain ⟨Z, t, ht, htfac⟩ := (MorphismProperty.map_eq_iff_precomp L W _ _).mp heq_map
      exact ⟨Z, t ≫ rf.s, t ≫ rf.f,
        by rw [assoc]; exact W.comp_mem _ _ ht (W.comp_mem _ _ rf.hs (φ_of s k).hs),
        by simpa only [assoc] using t ≫= hrf, by simpa only [assoc] using htfac⟩
    choose Z a b hWab hcomm_s hcomm_f using hpull
    have : IsIso (L.map (Limits.Sigma.map fun k ↦ a k ≫ (φ_of s k).s)) := Localization.inverts L W _
      (sigma_map_mem W J (fun k ↦ a k ≫ (φ_of s k).s) hWab)
    have eq_s : Limits.Sigma.map (fun k ↦ a k ≫ (φ_of s k).s) =
        Limits.Sigma.map a ≫ Limits.Sigma.map (fun k ↦ (φ_of s k).s) := by ext k; simp
    have eq_ψ : Limits.Sigma.map (fun k ↦ a k ≫ (φ_of s k).s) = Sigma.desc b ≫ ψ.s := by
      ext k; simp [hcomm_s k]
    have eq_f : Limits.Sigma.map a ≫ Sigma.desc (fun k ↦ (φ_of s k).f) = Sigma.desc b ≫ ψ.f := by
      ext k; simp [hcomm_f k]
    rw [← cancel_mono eY.inv, assoc, assoc, Iso.hom_inv_id, comp_id, hψ,
      ← cancel_epi (L.map (Limits.Sigma.map fun k ↦ a k ≫ (φ_of s k).s))]
    calc L.map (Limits.Sigma.map fun k ↦ a k ≫ (φ_of s k).s) ≫ ψ.map L (Localization.inverts L W)
        = L.map (Sigma.desc b) ≫ L.map ψ.s ≫ ψ.map L (Localization.inverts L W) := by
            rw [eq_ψ, L.map_comp, assoc]
      _ = L.map (Sigma.desc b ≫ ψ.f) := by
            rw [MorphismProperty.RightFraction.map_s_comp_map, ← L.map_comp]
      _ = L.map (Limits.Sigma.map a) ≫ L.map (Sigma.desc fun k ↦ (φ_of s k).f) := by
            rw [← eq_f, L.map_comp]
      _ = L.map (Limits.Sigma.map fun k ↦ a k ≫ (φ_of s k).s) ≫
            inv (L.map (Limits.Sigma.map fun k ↦ (φ_of s k).s)) ≫
            L.map (Sigma.desc fun k ↦ (φ_of s k).f) := by
            rw [eq_s, L.map_comp, assoc, IsIso.hom_inv_id_assoc]

include W in
/-- If `L : C ⥤ D` is a localization functor for a morphism property `W` admitting right calculus
of fractions and closed under `J`-indexed coproducts, and `C` has `J`-indexed coproducts, then `L`
preserves `J`-indexed coproducts. -/
theorem preservesCoproductsOfShape_of_hasRightCalculusOfFractions :
    PreservesColimitsOfShape (Discrete J) L :=
  have := fun X : J → C ↦ preservesCoproduct_of_hasRightCalculusOfFractions L W J X
  preservesColimitsOfShape_of_discrete L

include L W in
/-- If `L : C ⥤ D` is a localization functor for a morphism property `W` admitting right calculus
of fractions and closed under `J`-indexed coproducts, and `C` has `J`-indexed coproducts, then `D`
admits `J`-indexed coproducts. -/
theorem hasCoproductsOfShape_of_hasRightCalculusOfFractions : HasCoproductsOfShape J D where
  has_colimit F := by
    have : L.EssSurj := Localization.essSurj L W
    have : PreservesColimitsOfShape (Discrete J) L :=
      preservesCoproductsOfShape_of_hasRightCalculusOfFractions L W J
    let X : J → C := fun j ↦ L.objPreimage (F.obj ⟨j⟩)
    have eF : F ≅ Discrete.functor X ⋙ L :=
      Discrete.natIso fun ⟨j⟩ ↦ (L.objObjPreimageIso (F.obj ⟨j⟩)).symm
    exact hasColimit_of_iso eF
end CoproductsOfRightCalculus
end CategoryTheory.Localization

namespace DerivedCategory
section Coproducts
private lemma homotopyQuasiIso_isStableUnderCoproductsOfShape {C : Type u} [Category.{v} C]
    [Abelian C] (J : Type*) [HasCoproductsOfShape J C] [HasExactColimitsOfShape (Discrete J) C] :
    (HomotopyCategory.quasiIso C (.up ℤ)).IsStableUnderCoproductsOfShape J := by
  let Q₀ := HomotopyCategory.quotient C (.up ℤ)
  refine MorphismProperty.IsStableUnderCoproductsOfShape.mk _ J fun X₁ X₂ _ _ f hf ↦ ?_
  choose K₁ hK₁ using fun j : J ↦ HomotopyCategory.quotient_obj_surjective (X₁ j)
  choose K₂ hK₂ using fun j : J ↦ HomotopyCategory.quotient_obj_surjective (X₂ j)
  let g : ∀ j : J, K₁ j ⟶ K₂ j := fun j ↦
    (Q₀.map_surjective (eqToHom (hK₁ j) ≫ f j ≫ eqToHom (hK₂ j).symm)).choose
  have hg : ∀ j : J, Q₀.map (g j) = eqToHom (hK₁ j) ≫ f j ≫ eqToHom (hK₂ j).symm := fun j ↦
    (Q₀.map_surjective (eqToHom (hK₁ j) ≫ f j ≫ eqToHom (hK₂ j).symm)).choose_spec
  have hg_qiso : ∀ j : J, HomologicalComplex.quasiIso C (.up ℤ) (g j) := fun j ↦ by
    rw [← HomotopyCategory.quotient_map_mem_quasiIso_iff, hg j]
    exact (HomotopyCategory.quasiIso C (.up ℤ)).comp_mem _ _ (MorphismProperty.of_isIso _ _)
      ((HomotopyCategory.quasiIso C (.up ℤ)).comp_mem _ _ (hf j) (MorphismProperty.of_isIso _ _))
  have hQ0Sg : HomotopyCategory.quasiIso C (.up ℤ) (Q₀.map (Limits.Sigma.map g)) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr <|
      MorphismProperty.IsStableUnderColimitsOfShape.condition
        (W := HomologicalComplex.quasiIso C (.up ℤ)) (Discrete.functor K₁) (Discrete.functor K₂) _ _
        (coproductIsCoproduct K₁) (coproductIsCoproduct K₂)
        (Discrete.natTrans fun ⟨j⟩ ↦ g j) (fun ⟨j⟩ ↦ hg_qiso j) (Limits.Sigma.map g)
        (fun ⟨_⟩ ↦ by simp)
  let e₁ : Q₀.obj (∐ K₁) ≅ ∐ X₁ :=
    PreservesCoproduct.iso Q₀ K₁ ≪≫ Sigma.mapIso fun j ↦ eqToIso (hK₁ j)
  let e₂ : Q₀.obj (∐ K₂) ≅ ∐ X₂ :=
    PreservesCoproduct.iso Q₀ K₂ ≪≫ Sigma.mapIso fun j ↦ eqToIso (hK₂ j)
  have hfac : Limits.Sigma.map f = e₁.inv ≫ Q₀.map (Limits.Sigma.map g) ≫ e₂.hom :=
    Sigma.hom_ext _ _ fun j ↦ by
      have h1 : Sigma.ι X₁ j ≫ e₁.inv = eqToHom (hK₁ j).symm ≫ Q₀.map (Sigma.ι K₁ j) := by
        simp [e₁]
      have h2 : Q₀.map (Sigma.ι K₂ j) ≫ e₂.hom = eqToHom (hK₂ j) ≫ Sigma.ι X₂ j := by
        rw [← cancel_mono e₂.inv, assoc, e₂.hom_inv_id, comp_id]
        simp [e₂]
      rw [Limits.Sigma.ι_map, reassoc_of% h1, ← Q₀.map_comp_assoc, Limits.Sigma.ι_map,
        Q₀.map_comp_assoc, hg j, assoc, assoc, h2]; simp
  rw [hfac]
  exact (HomotopyCategory.quasiIso C (.up ℤ)).comp_mem _ _ (MorphismProperty.of_isIso _ _)
    ((HomotopyCategory.quasiIso C (.up ℤ)).comp_mem _ _ hQ0Sg (MorphismProperty.of_isIso _ _))

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
/-- The localization functor `Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C` preserves
`J`-indexed coproducts when the abelian category `C` has exact `J`-indexed coproducts. -/
noncomputable instance instPreservesColimitsOfShapeDiscreteQh {J : Type*} [HasCoproductsOfShape J C]
    [HasExactColimitsOfShape (Discrete J) C] :
    PreservesColimitsOfShape (Discrete J)
      (Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C) := by
  have : (HomotopyCategory.subcategoryAcyclic C).trW.IsStableUnderCoproductsOfShape J := by
    rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
    exact homotopyQuasiIso_isStableUnderCoproductsOfShape J
  exact Localization.preservesCoproductsOfShape_of_hasRightCalculusOfFractions
    Qh (HomotopyCategory.subcategoryAcyclic C).trW J

/-- The localization functor `Q : CochainComplex C ℤ ⥤ DerivedCategory C` preserves `J`-indexed
coproducts when the abelian category `C` has exact `J`-indexed coproducts. -/
noncomputable instance instPreservesColimitsOfShapeDiscreteQ {J : Type*} [HasCoproductsOfShape J C]
    [HasExactColimitsOfShape (Discrete J) C] :
    PreservesColimitsOfShape (Discrete J) (Q : CochainComplex C ℤ ⥤ DerivedCategory C) :=
  preservesColimitsOfShape_of_natIso (quotientCompQhIso C)

/-- The unbounded derived category `DerivedCategory C` admits `J`-indexed coproducts whenever the
abelian category `C` admits exact `J`-indexed coproducts. -/
instance instHasCoproductsOfShape {J : Type*} [HasCoproductsOfShape J C]
    [HasExactColimitsOfShape (Discrete J) C] : HasCoproductsOfShape J (DerivedCategory C) := by
  have : (HomotopyCategory.subcategoryAcyclic C).trW.IsStableUnderCoproductsOfShape J := by
    rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
    exact homotopyQuasiIso_isStableUnderCoproductsOfShape J
  exact Localization.hasCoproductsOfShape_of_hasRightCalculusOfFractions
    Qh (HomotopyCategory.subcategoryAcyclic C).trW J

/-- The unbounded derived category `DerivedCategory C` is idempotent complete whenever the abelian
category `C` admits exact countable coproducts. -/
instance instIsIdempotentComplete [HasCoproductsOfShape ℕ C]
    [HasExactColimitsOfShape (Discrete ℕ) C] : IsIdempotentComplete (DerivedCategory C) :=
  Pretriangulated.isIdempotentComplete_of_hasCoproductsOfShape_nat
end Coproducts
end DerivedCategory

namespace CategoryTheory.Linear
section CenterOfSemiring
variable (R : Type w) [Semiring R] (C : Type u) [Category.{v} C] [Preadditive C]

open scoped IsMulCommutative in
/-- Canonical ring homomorphism `R →+* CatCenter C` for an `R`-linear preadditive category `C`
over any semiring `R`. -/
@[simps]
def toCatCenterOfSemiring [Linear R C] : R →+* CatCenter C where
  toFun a := .of { app := fun X ↦ a • 𝟙 X }
  map_one' := by cat_disch
  map_mul' a b := by
    rw [mul_comm]; ext X; dsimp only [CatCenter.mul_app']
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul]; simp
  map_zero' := by cat_disch
  map_add' a b := by ext X; simp [add_smul]

/-- Definitional unfolding of `Linear.toCatCenterOfSemiring`. -/
theorem toCatCenterOfSemiring_def [Linear R C] (a : R) :
    toCatCenterOfSemiring R C a = .of { app := fun X ↦ a • 𝟙 X } := rfl

section OfRingMorphism
variable {R C} (φ : R →+* CatCenter C) (X Y : C)
/-- Scalar multiplication by a semiring `R` on morphisms `X ⟶ Y` in a preadditive category `C`
equipped with a ring homomorphism `φ : R →+* CatCenter C`. -/
@[instance_reducible]
def smulOfRingMorphismOfSemiring : SMul R (X ⟶ Y) where smul a f := (φ a).app X ≫ f

/-- Definitional unfolding of `Linear.smulOfRingMorphismOfSemiring`. -/
theorem smulOfRingMorphismOfSemiring_def :
    smulOfRingMorphismOfSemiring φ X Y = ⟨fun a f ↦ (φ a).app X ≫ f⟩ := rfl
variable {X Y}
/-- Left-composition formula `a • f = (φ a).app X ≫ f` for `Linear.smulOfRingMorphismOfSemiring`. -/
theorem smulOfRingMorphismOfSemiring_smul_eq (a : R) (f : X ⟶ Y) :
    let := smulOfRingMorphismOfSemiring φ X Y; a • f = (φ a).app X ≫ f := rfl

/-- Under `Linear.smulOfRingMorphismOfSemiring`, scalar multiplication on `f : X ⟶ Y` satisfies
`a • f = f ≫ (φ a).app Y`. -/
theorem smulOfRingMorphismOfSemiring_smul_eq' (a : R) (f : X ⟶ Y) :
    let := smulOfRingMorphismOfSemiring φ X Y; a • f = f ≫ (φ a).app Y :=
  ((φ a).naturality f).symm

variable (X Y)
/-- `R`-module structure on morphisms `X ⟶ Y` in a preadditive category `C` equipped with a ring
homomorphism `φ : R →+* CatCenter C` from a semiring `R`. -/
@[instance_reducible]
def homModuleOfRingMorphismOfSemiring : Module R (X ⟶ Y) :=
  let := smulOfRingMorphismOfSemiring φ X Y
  { one_smul _ := by simp [smulOfRingMorphismOfSemiring_smul_eq]
    mul_smul _ _ _ := by simp [smulOfRingMorphismOfSemiring_smul_eq, CatCenter.mul_app]
    smul_zero _ := by simp only [smulOfRingMorphismOfSemiring_smul_eq, comp_zero]
    zero_smul _ := by simp [smulOfRingMorphismOfSemiring_smul_eq]
    smul_add _ _ := by simp [smulOfRingMorphismOfSemiring_smul_eq]
    add_smul _ _ _ := by simp [smulOfRingMorphismOfSemiring_smul_eq] }

/-- Underlying scalar multiplication of `Linear.homModuleOfRingMorphismOfSemiring`. -/
theorem homModuleOfRingMorphismOfSemiring_def :
    (homModuleOfRingMorphismOfSemiring φ X Y).toSMul = smulOfRingMorphismOfSemiring φ X Y := rfl

/-- `R`-linear structure on a preadditive category `C` induced by a ring homomorphism
`φ : R →+* CatCenter C` from a semiring `R`. -/
@[instance_reducible]
def ofRingMorphismOfSemiring : Linear R C :=
  let := homModuleOfRingMorphismOfSemiring φ
  { smul_comp := fun _ _ _ _ _ _ ↦ by simp only [smulOfRingMorphismOfSemiring_smul_eq, assoc]
    comp_smul := fun _ _ _ _ _ _ ↦ by simp only [smulOfRingMorphismOfSemiring_smul_eq', assoc] }

/-- Underlying `Hom`-module structure of `Linear.ofRingMorphismOfSemiring`. -/
theorem ofRingMorphismOfSemiring_def :
    (ofRingMorphismOfSemiring φ).homModule = homModuleOfRingMorphismOfSemiring φ := rfl
end OfRingMorphism
end CenterOfSemiring

/-- For an `R`-linear preadditive category `C` over a ring `R`, `Linear.toCatCenterOfSemiring` is
definitionally equal to `Linear.toCatCenter`. -/
theorem toCatCenterOfSemiring_eq_toCatCenter {R : Type w} [Ring R] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear R C] :
    toCatCenterOfSemiring R C = toCatCenter R C := rfl

/-- Over a ring `R`, `Linear.ofRingMorphismOfSemiring φ` on a preadditive category `C` is
definitionally equal to `Linear.ofRingMorphism φ`. -/
theorem ofRingMorphismOfSemiring_eq_ofRingMorphism {R : Type w} [Ring R] {C : Type u}
    [Category.{v} C] [Preadditive C] (φ : R →+* CatCenter C) :
    ofRingMorphismOfSemiring φ = ofRingMorphism φ := rfl
end CategoryTheory.Linear

namespace CategoryTheory.Localization
section SemiringLinear
variable (R : Type w) [Semiring R] {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive C] [Preadditive D] (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
  [L.Additive] [Linear R C]
/-- Canonical `R`-linear structure on a preadditive category `D` induced along an additive
localization functor `L : C ⥤ D` from an `R`-linear preadditive category `C` over a semiring `R`. -/
@[instance_reducible]
noncomputable def linearOfSemiring : Linear R D := Linear.ofRingMorphismOfSemiring
  ((CatCenter.localizationRingHom L W).comp (Linear.toCatCenterOfSemiring R C))

/-- Definitional unfolding of `Localization.linearOfSemiring`. -/
theorem linearOfSemiring_def : linearOfSemiring R L W = Linear.ofRingMorphismOfSemiring
  ((CatCenter.localizationRingHom L W).comp (Linear.toCatCenterOfSemiring R C)) := rfl

/-- Equipped with `Localization.linearOfSemiring R L W`, an additive localization functor
`L : C ⥤ D` from an `R`-linear category `C` is `R`-linear over any semiring `R`. -/
theorem functor_linear_of_semiring : let := linearOfSemiring R L W; Functor.Linear R L := by
  let := linearOfSemiring R L W; refine ⟨fun {X _} f r ↦ ?_⟩
  change L.map (r • f) =
    ((Linear.toCatCenterOfSemiring R C r).localization L W).app (L.obj X) ≫ L.map f
  simp [← L.map_comp]
end SemiringLinear

/-- Over a ring `R`, `Localization.linearOfSemiring R L W` is definitionally equal to
`Localization.linear R L W`. -/
theorem linearOfSemiring_eq_linear {R : Type w} [Ring R] {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive C] [Preadditive D]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] [L.Additive] [Linear R C] :
    linearOfSemiring R L W = linear R L W := rfl

section LiftingLinearIff
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {E : Type*} [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E] (L : C ⥤ D) (W : MorphismProperty C)
  [L.IsLocalization W] (R : Type*) [Semiring R] [Linear R C] [Linear R D] [Linear R E] [L.Linear R]
/-- If `G : D ⥤ E` lifts `F : C ⥤ E` along an `R`-linear localization functor `L : C ⥤ D` between
`R`-linear categories over a semiring `R`, then `F` is `R`-linear iff `G` is `R`-linear. -/
theorem functor_linear_iff_of_semiring (F : C ⥤ E) (G : D ⥤ E) [Lifting L W F G] :
    F.Linear R ↔ G.Linear R := by
  refine ⟨fun hF ↦ ?_, fun hG ↦ let := hG; Functor.linear_of_iso R (Lifting.iso L W F G)⟩
  have : (L ⋙ G).Linear R := let := hF; Functor.linear_of_iso R (Lifting.iso L W F G).symm
  have : L.EssSurj := Localization.essSurj L W
  refine (Functor.linear_iff R G).mpr fun X r ↦ ?_
  let e := L.objObjPreimageIso X
  have hsmul : r • 𝟙 X = e.inv ≫ (r • 𝟙 _) ≫ e.hom := by simp [e]
  rw [hsmul, G.map_comp, G.map_comp, ← L.map_id, ← L.map_smul, ← Functor.comp_map,
    (L ⋙ G).map_smul, Functor.map_id, Linear.smul_comp, Linear.comp_smul]
  dsimp; rw [id_comp, ← G.map_comp, e.inv_hom_id, G.map_id]
end LiftingLinearIff
end CategoryTheory.Localization

namespace CategoryTheory.Shift
/-- If `L : C ⥤ D` is an `R`-linear localization functor over a semiring `R` commuting with shifts
by an additive monoid `M` and all shift functors on `C` are `R`-linear, then every shift functor
`shiftFunctor D n` is `R`-linear. -/
theorem linear_of_localization_of_semiring (R : Type*) [Semiring R]
    {C : Type*} [Category* C] [Preadditive C] [Linear R C]
    {D : Type*} [Category* D] [Preadditive D] [Linear R D]
    {M : Type*} [AddMonoid M] [HasShift C M] [∀ n : M, (shiftFunctor C n).Linear R]
    (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] [L.Linear R] [HasShift D M] [L.CommShift M] (n : M) :
    (shiftFunctor D n).Linear R := by
  have : Localization.Lifting L W (shiftFunctor C n ⋙ L) (shiftFunctor D n) :=
    ⟨(L.commShiftIso n).symm⟩
  rw [← Localization.functor_linear_iff_of_semiring L W R (shiftFunctor C n ⋙ L) (shiftFunctor D n)]
  infer_instance
end CategoryTheory.Shift

namespace CochainComplex
section SemiringLinear
variable (R : Type t) [Semiring R] (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C]
/-- For an `R`-linear preadditive category `C` over a semiring `R`,
`CochainComplex.shiftFunctor C n` is `R`-linear for every `n : ℤ`. -/
instance instFunctorLinearShiftOfSemiring (n : ℤ) :
    Functor.Linear R (CochainComplex.shiftFunctor C n) where

/-- For an `R`-linear preadditive category `C` over a semiring `R`,
`CategoryTheory.shiftFunctor (CochainComplex C ℤ) n` is `R`-linear for every `n : ℤ`. -/
instance instFunctorLinearCategoryShiftOfSemiring (n : ℤ) :
    Functor.Linear R (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n) where

/-- For an `R`-linear preadditive category `C` with a zero object over a semiring `R`,
`CochainComplex.singleFunctor C n` is `R`-linear for every `n : ℤ`. -/
instance instFunctorLinearSingleOfSemiring [HasZeroObject C] (n : ℤ) :
    Functor.Linear R (CochainComplex.singleFunctor C n) := by
  refine (Functor.linear_iff R (CochainComplex.singleFunctor C n)).mpr fun X r ↦
    HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  by_cases hi : i = n
  · subst hi
    change ((HomologicalComplex.single C (.up ℤ) i).map (r • 𝟙 X)).f i =
      (r • 𝟙 ((HomologicalComplex.single C (.up ℤ) i).obj X)).f i
    rw [HomologicalComplex.single_map_f_self, HomologicalComplex.smul_f_apply,
      HomologicalComplex.id_f, Linear.smul_comp, Linear.comp_smul, id_comp, Iso.hom_inv_id]
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) n X i hi).eq_of_src _ _
end SemiringLinear
end CochainComplex

namespace HomotopyCategory
section SemiringLinear
variable (R : Type t) [Semiring R] (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C]
/-- For an `R`-linear preadditive category `C` over a semiring `R`,
`CategoryTheory.shiftFunctor (HomotopyCategory C (.up ℤ)) n` is `R`-linear for every `n : ℤ`. -/
instance instFunctorLinearShiftOfSemiring (n : ℤ) :
    (CategoryTheory.shiftFunctor (HomotopyCategory C (.up ℤ)) n).Linear R where
  map_smul {X Y} f r := by
    obtain ⟨K, rfl⟩ := quotient_obj_surjective X; obtain ⟨L, rfl⟩ := quotient_obj_surjective Y
    obtain ⟨φ, rfl⟩ := (quotient C (.up ℤ)).map_surjective f
    have h₁ := NatIso.naturality_1 ((quotient C (.up ℤ)).commShiftIso n) φ
    have h₂ := NatIso.naturality_1 ((quotient C (.up ℤ)).commShiftIso n) (r • φ)
    dsimp at h₁ h₂; rw [← Functor.map_smul, ← h₁, ← h₂]; simp

/-- For an `R`-linear preadditive category `C` with a zero object over a semiring `R`,
`HomotopyCategory.singleFunctor C n` is `R`-linear for every `n : ℤ`. -/
instance instFunctorLinearSingleOfSemiring [HasZeroObject C] (n : ℤ) :
    Functor.Linear R (HomotopyCategory.singleFunctor C n) :=
  Functor.linear_of_iso R (singleFunctorPostcompQuotientIso C n).symm
end SemiringLinear
end HomotopyCategory

namespace DerivedCategory
section SemiringLinear
variable (R : Type t) [Semiring R] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear R C] [HasDerivedCategory.{w} C]
/-- Canonical `R`-linear structure on `DerivedCategory C` for an `R`-linear abelian category `C`
over any semiring `R`, definitionally equal to `DerivedCategory.instLinear` when `R` is a ring. -/
noncomputable instance instLinearOfSemiring : Linear R (DerivedCategory C) :=
  Localization.linearOfSemiring R (DerivedCategory.Qh : _ ⥤ DerivedCategory C)
    (HomotopyCategory.quasiIso C _)

section DiamondChecks
open scoped ModuleCat.Algebra
example {R' : Type t} [Ring R'] {C' : Type u} [Category.{v} C'] [Abelian C'] [Linear R' C']
    [HasDerivedCategory.{w} C'] :
    DerivedCategory.instLinear R' C' = DerivedCategory.instLinearOfSemiring R' C' := rfl

example (R' : Type) [CommRing R'] (A' : Type) [Ring A'] [Algebra R' A']
    [HasDerivedCategory.{0} (ModuleCat.{0} A')] :
    (inferInstance : Linear R' (DerivedCategory (ModuleCat.{0} A'))) =
      DerivedCategory.instLinear R' (ModuleCat.{0} A') := rfl

example [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)] :
    DerivedCategory.instLinear ℤ (ModuleCat.{0} ℤ) =
      DerivedCategory.instLinearOfSemiring ℤ (ModuleCat.{0} ℤ) ∧
    (inferInstance : Linear ℕ (DerivedCategory (ModuleCat.{0} ℤ))) = Linear.preadditiveNatLinear ∧
    (inferInstance : Linear ℤ (DerivedCategory (ModuleCat.{0} ℤ))) = Linear.preadditiveIntLinear :=
  ⟨rfl, rfl, rfl⟩
end DiamondChecks

/-- For an `R`-linear abelian category `C` over a semiring `R`, `DerivedCategory.Qh` is
`R`-linear. -/
instance instFunctorLinearQhOfSemiring :
    Functor.Linear R (DerivedCategory.Qh : _ ⥤ DerivedCategory C) :=
  Localization.functor_linear_of_semiring R (DerivedCategory.Qh : _ ⥤ DerivedCategory C)
    (HomotopyCategory.quasiIso C _)

/-- For an `R`-linear abelian category `C` over a semiring `R`, `DerivedCategory.Q` is
`R`-linear. -/
instance instFunctorLinearQOfSemiring :
    Functor.Linear R (DerivedCategory.Q : _ ⥤ DerivedCategory C) :=
  Functor.linear_of_iso R (quotientCompQhIso C)

/-- For an `R`-linear abelian category `C` over a semiring `R`, `shiftFunctor (DerivedCategory C) n`
is `R`-linear for every `n : ℤ`. -/
instance instFunctorLinearShiftOfSemiring (n : ℤ) :
    (shiftFunctor (DerivedCategory C) n).Linear R :=
  Shift.linear_of_localization_of_semiring R
    (DerivedCategory.Qh : _ ⥤ DerivedCategory C) (HomotopyCategory.subcategoryAcyclic C).trW n

/-- For an `R`-linear abelian category `C` over a semiring `R`, `DerivedCategory.singleFunctor C n`
is `R`-linear for every `n : ℤ`. -/
instance instFunctorLinearSingleOfSemiring (n : ℤ) :
    Functor.Linear R (DerivedCategory.singleFunctor C n) :=
  Functor.linear_of_iso R (singleFunctorIsoCompQh C n).symm
end SemiringLinear
end DerivedCategory

example (A : Type u) [Ring A] [HasDerivedCategory.{w} (ModuleCat.{v} A)] :
    HasCoproductsOfShape ℕ (HomotopyCategory (ModuleCat.{v} A) (.up ℤ)) ∧
    IsIdempotentComplete (HomotopyCategory (ModuleCat.{v} A) (.up ℤ)) ∧
    HasCoproductsOfShape ℕ (DerivedCategory (ModuleCat.{v} A)) ∧
    IsIdempotentComplete (DerivedCategory (ModuleCat.{v} A)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

private lemma exists_nontrivial_idempotent_split_of_faithful
    {T : Type*} [Category* T] [Preadditive T] [IsIdempotentComplete T]
    (S : ModuleCat.{0} ℤ ⥤ T) [S.Additive] [S.Faithful] :
    let Z₀ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
    ∃ (e : S.obj (Z₀ ⊞ Z₀) ⟶ S.obj (Z₀ ⊞ Z₀)),
      e = S.map (biprod.fst ≫ biprod.inl) ∧ e ≫ e = e ∧ e ≠ 0 ∧ e ≠ 𝟙 _ ∧
      ∃ (Y : T) (i : Y ⟶ S.obj (Z₀ ⊞ Z₀)) (r : S.obj (Z₀ ⊞ Z₀) ⟶ Y),
        i ≫ r = 𝟙 Y ∧ r ≫ i = e ∧ ¬ IsZero Y ∧ ¬ IsIso i := by
  let Z₀ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let p : (Z₀ ⊞ Z₀) ⟶ (Z₀ ⊞ Z₀) := biprod.fst ≫ biprod.inl
  let e := S.map p
  have hp_idem : p ≫ p = p := by simp [p]
  have he_idem : e ≫ e = e := by rw [← S.map_comp, hp_idem]
  have hp_ne_zero : p ≠ 0 := fun hp0 ↦ by
    have h1 : biprod.inl ≫ p ≫ biprod.fst = biprod.inl ≫ (0 : (Z₀ ⊞ Z₀) ⟶ _) ≫ biprod.fst :=
      congrArg (fun q ↦ biprod.inl ≫ q ≫ biprod.fst) hp0
    simp only [p, assoc, biprod.inl_fst, comp_id, zero_comp, comp_zero] at h1
    exact one_ne_zero (congr(($h1).hom (1 : ℤ)))
  have hp_ne_id : p ≠ 𝟙 (Z₀ ⊞ Z₀) := fun hp1 ↦ by
    have h2 : biprod.inr ≫ p ≫ biprod.snd = biprod.inr ≫ 𝟙 (Z₀ ⊞ Z₀) ≫ biprod.snd :=
      congrArg (fun q ↦ biprod.inr ≫ q ≫ biprod.snd) hp1
    simp only [p, assoc, biprod.inl_snd, comp_zero, id_comp, biprod.inr_snd] at h2
    exact one_ne_zero (congr(($h2).hom (1 : ℤ))).symm
  have he_ne_zero : e ≠ 0 := fun h0 ↦ hp_ne_zero (S.map_injective (h0.trans (S.map_zero _ _).symm))
  have he_ne_id : e ≠ 𝟙 _ := fun h1 ↦ hp_ne_id (S.map_injective (h1.trans (S.map_id _).symm))
  obtain ⟨Y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split _ e he_idem
  refine ⟨e, rfl, he_idem, he_ne_zero, he_ne_id, Y, i, r, hir, hri,
    fun hZY ↦ he_ne_zero (hri.symm.trans (by rw [hZY.eq_of_tgt r 0, zero_comp])), fun _ ↦ ?_⟩
  exact he_ne_id (hri.symm.trans (by rw [← cancel_epi i, ← assoc, hir, id_comp, comp_id]))

private lemma not_isZero_obj_int_of_faithful {T : Type*} [Category* T] [Preadditive T]
    (S : ModuleCat.{0} ℤ ⥤ T) [S.Additive] [S.Faithful] :
    ¬ IsZero (S.obj (ModuleCat.of ℤ ℤ)) := fun hZ ↦ by
  have h10 : (𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) = 0 :=
    S.map_injective <| by rw [S.map_id, S.map_zero]; exact hZ.eq_of_src _ _
  exact one_ne_zero (congr(($h10).hom (1 : ℤ)))

namespace HomotopyCategory
/-- The degree-`0` regular complex `ℤ[0]` in `HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ)` is not a
zero object. -/
theorem not_isZero_singleFunctor_int :
    ¬ IsZero ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) :=
  _root_.not_isZero_obj_int_of_faithful (singleFunctor (ModuleCat.{0} ℤ) 0)

/-- The endomorphism ring of `ℤ[0]` in `HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ)` is
nontrivial. -/
instance instNontrivialEndSingleFunctorInt :
    Nontrivial (End ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ))) :=
  ⟨0, 1, fun h01 ↦ not_isZero_singleFunctor_int
    ((IsZero.iff_id_eq_zero _).mpr (congrArg End.asHom h01.symm))⟩

/-- The first-summand projection on `(ℤ ⊞ ℤ)[0]` in `HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ)`
is a nontrivial idempotent (`e ≠ 0`, `e ≠ 𝟙 _`) that splits through a non-zero object `Y` whose
inclusion `i` is not an isomorphism. -/
theorem exists_nontrivial_idempotent_split_singleFunctor_biprod_int :
    ∃ (e : (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ ⊞ ModuleCat.of ℤ ℤ) ⟶
        (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ ⊞ ModuleCat.of ℤ ℤ)),
      e = (singleFunctor (ModuleCat.{0} ℤ) 0).map (biprod.fst ≫ biprod.inl) ∧
      e ≫ e = e ∧ e ≠ 0 ∧ e ≠ 𝟙 _ ∧
      ∃ (Y : HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ))
        (i : Y ⟶ (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ ⊞ ModuleCat.of ℤ ℤ))
        (r : (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ ⊞ ModuleCat.of ℤ ℤ) ⟶ Y),
        i ≫ r = 𝟙 Y ∧ r ≫ i = e ∧ ¬ IsZero Y ∧ ¬ IsIso i :=
  _root_.exists_nontrivial_idempotent_split_of_faithful (singleFunctor (ModuleCat.{0} ℤ) 0)
end HomotopyCategory

namespace DerivedCategory
/-- The degree-`0` regular complex `ℤ[0]` in `DerivedCategory (ModuleCat.{0} ℤ)` is not a zero
object. -/
theorem not_isZero_singleFunctor_int [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    ¬ IsZero ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) :=
  _root_.not_isZero_obj_int_of_faithful (singleFunctor (ModuleCat.{0} ℤ) 0)

/-- The endomorphism ring of `ℤ[0]` in `DerivedCategory (ModuleCat.{0} ℤ)` is nontrivial. -/
instance instNontrivialEndSingleFunctorInt [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    Nontrivial (End ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ))) :=
  ⟨0, 1, fun h01 ↦ not_isZero_singleFunctor_int
    ((IsZero.iff_id_eq_zero _).mpr (congrArg End.asHom h01.symm))⟩

/-- The first-summand projection on `(ℤ ⊞ ℤ)[0]` in `DerivedCategory (ModuleCat.{0} ℤ)` is a
nontrivial idempotent (`e ≠ 0`, `e ≠ 𝟙 _`) that splits through a non-zero object `Y` whose
inclusion `i` is not an isomorphism. -/
theorem exists_nontrivial_idempotent_split_singleFunctor_biprod_int
    [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    ∃ (e : (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ ⊞ ModuleCat.of ℤ ℤ) ⟶
        (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ ⊞ ModuleCat.of ℤ ℤ)),
      e = (singleFunctor (ModuleCat.{0} ℤ) 0).map (biprod.fst ≫ biprod.inl) ∧
      e ≫ e = e ∧ e ≠ 0 ∧ e ≠ 𝟙 _ ∧
      ∃ (Y : DerivedCategory (ModuleCat.{0} ℤ))
        (i : Y ⟶ (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ ⊞ ModuleCat.of ℤ ℤ))
        (r : (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ ⊞ ModuleCat.of ℤ ℤ) ⟶ Y),
        i ≫ r = 𝟙 Y ∧ r ≫ i = e ∧ ¬ IsZero Y ∧ ¬ IsIso i :=
  _root_.exists_nontrivial_idempotent_split_of_faithful (singleFunctor (ModuleCat.{0} ℤ) 0)
end DerivedCategory
