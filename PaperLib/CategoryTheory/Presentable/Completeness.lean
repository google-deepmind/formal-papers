module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

import PaperLib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.SolutionSetCondition

/-!
# Completeness, Strong Epi-Mono Factorizations, Adjoint Functors, and Limit Decomposition

We establish the completeness and factorization theory of locally presentable categories together
with the Adámek–Rosický adjoint functor theorem and the countably codirected limit decomposition:

1. **Completeness of locally presentable categories**: Using density of the small full subcategory
   of `κ`-presentable objects, the restricted Yoneda embedding is reflective into a presheaf
   category `Aᵒᵖ ⥤ Type w`, yielding all `w`-small limits in `C`.
2. **Strong epimorphism–monomorphism factorizations**: Any complete, well-powered category admits
   strong epi-mono factorizations by taking the infimum in `Subobject Y` of all subobjects
   through which `f : X ⟶ Y` factors; in particular, every locally presentable category has
   strong epi-mono factorizations.
3. **Adámek–Rosický Adjoint Functor Theorem**: Between locally presentable categories, a functor
   `F : C ⥤ D` is a right adjoint if and only if it is accessible and preserves `w`-small limits.
4. **Countably codirected posets and countable-subcategory limit decomposition**: We define
   `CategoryTheory.IsCountablyCodirected`, relate it to `(Order.succ ℵ₀)`-filteredness of the
   opposite poset, prove cofinality/initiality criteria for countable unions and downward-initial
   subsets, prove that a functor preserving countable limits and countably codirected poset limits
   preserves all small limits, and prove that preservation of equalizers and countable products
   implies preservation of all countable-category limits.
5. **Concrete nontrivial witnesses**: Explicit verification on `Type u`,
   `Discrete (ULift.{u} PUnit.{1}) ⥤ Type u`, and `{ o : Ordinal // o < Ordinal.omega 1 }ᵒᵈ`.

## Main declarations

- `CategoryTheory.hasLimitsOfSize_of_isCardinalLocallyPresentable`,
  `CategoryTheory.hasLimitsOfSize_of_isLocallyPresentable`: completeness of locally `κ`-presentable
  and locally presentable categories.
- `CategoryTheory.Subobject.sInf_factors`: characterization of factorization through an arbitrary
  infimum of subobjects.
- `CategoryTheory.hasStrongEpiMonoFactorisations_of_hasLimits_of_wellPowered`,
  `CategoryTheory.hasStrongEpiMonoFactorisations_of_isCardinalLocallyPresentable`,
  `CategoryTheory.hasStrongEpiMonoFactorisations_of_isLocallyPresentable`: existence of strong
  epi-mono factorizations in complete well-powered and locally presentable categories.
- `CategoryTheory.Functor.isAccessible_of_isRightAdjoint`,
  `CategoryTheory.Functor.isRightAdjoint_of_isAccessible_of_preservesLimits`,
  `CategoryTheory.Functor.isRightAdjoint_iff_isAccessible_and_preservesLimits`: the Adámek–Rosický
  Adjoint Functor Theorem for locally presentable categories.
- `CategoryTheory.instFactIsRegularSuccAleph0`,
  `CategoryTheory.IsCountablyCodirected`, `CategoryTheory.isCountablyCodirected_iff`,
  `CategoryTheory.isCountablyCodirected_iff_of_orderIso`,
  `CategoryTheory.IsCountablyCodirected.nonempty`,
  `CategoryTheory.IsCountablyCodirected.isCofiltered`,
  `CategoryTheory.IsCountablyCodirected.iff_isCardinalFiltered_op_succ_aleph0`,
  `CategoryTheory.IsCountablyCodirected.exists_initial_of_iUnion_eq_univ`,
  `CategoryTheory.initial_incl_of_isInitial`, `CategoryTheory.isCofiltered_subtype_of_isInitial`,
  `CategoryTheory.isCountablyCodirected_subtype_of_isInitial`: countably codirected posets,
  countable union initiality, and initiality of downward-initial subposets.
- `CategoryTheory.preservesLimitsOfSize_of_preserves_countable_and_countablyCodirected`,
  `preservesLimitsOfShape_of_countableCategory_of_preservesEqualizers_and_countableProducts`:
  decomposition of arbitrary small limits into countable limits and countably codirected poset
  limits, and equalizer–countable-product reduction for countable-category limits.
- `CategoryTheory.hasLimitsOfSize_type`,
  `CategoryTheory.hasStrongEpiMonoFactorisations_type`,
  `CategoryTheory.hasLimitsOfSize_discretePUnitFunctorType`,
  `CategoryTheory.hasStrongEpiMonoFactorisations_discretePUnitFunctorType`,
  `CategoryTheory.isRightAdjoint_coyoneda_ulift_bool`,
  `CategoryTheory.isRightAdjoint_evaluation_discretePUnitFunctorType`,
  `CategoryTheory.not_isRightAdjoint_const_pempty`,
  `CategoryTheory.isCountablyCodirected_omegaOneDual`: concrete nontrivial witnesses.

## References

* Jirí Adámek, Lurdes Sousa, *A Finitary Adjoint Functor Theorem*, arXiv:2311.14965 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open Limits Opposite

universe w w' v v' u u'

section Completeness

/-- Every locally `κ`-presentable category `C` (`κ : Cardinal.{w}` regular) has all `w`-small
limits. -/
theorem hasLimitsOfSize_of_isCardinalLocallyPresentable (C : Type u) [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable.{w} C κ] :
    HasLimitsOfSize.{w, w} C := by
  let A := SmallModel.{w} (isCardinalPresentable.{w} C κ).FullSubcategory
  let e := equivSmallModel.{w} (isCardinalPresentable.{w} C κ).FullSubcategory
  let J : A ⥤ C := e.inverse ⋙ (isCardinalPresentable.{w} C κ).ι
  let R : C ⥤ (Aᵒᵖ ⥤ Type w) := Presheaf.restrictedShrinkYoneda.{w} J
  let adj : shrinkYoneda.{w}.leftKanExtension J ⊣ R :=
    Presheaf.restrictedShrinkYonedaAdjunction.{w} (shrinkYoneda.{w}.leftKanExtensionUnit J)
  let _ : Reflective R := ⟨_, adj⟩
  exact hasLimits_of_reflective R

/-- Every locally presentable category `C` (relative to universe `w`) has all `w`-small limits. -/
theorem hasLimitsOfSize_of_isLocallyPresentable (C : Type u) [Category.{v} C]
    [IsLocallyPresentable.{w} C] :
    HasLimitsOfSize.{w, w} C := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  exact hasLimitsOfSize_of_isCardinalLocallyPresentable C κ

end Completeness

section StrongEpiMonoFactorisation

/-- A morphism `f : A ⟶ B` factors through an arbitrary infimum `sInf s` in `Subobject B` if and
only if it factors through every subobject `P ∈ s`. -/
@[simp]
theorem Subobject.sInf_factors {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    [WellPowered.{w} C] [HasWidePullbacks.{w} C] {A B : C} (s : Set (Subobject B))
    (f : A ⟶ B) :
    (Subobject.sInf.{w} s).Factors f ↔ ∀ P ∈ s, P.Factors f := by
  refine ⟨fun h P hP ↦ Subobject.factors_of_le f (Subobject.sInf_le s P hP) h, fun h ↦ ?_⟩
  have hmem (j : equivShrink (Subobject B) '' s) :
      (equivShrink (Subobject B)).symm j.val ∈ s := by
    obtain ⟨P, hP, hPj⟩ := j.property
    simpa [← hPj] using hP
  let c : Cone (Subobject.wideCospan s) :=
    WidePullbackShape.mkCone f
      (fun j ↦ ((equivShrink (Subobject B)).symm j.val).factorThru f (h _ (hmem j)))
      (fun j ↦ Subobject.factorThru_arrow _ _ _)
  exact (Subobject.mk_factors_iff _ _).2
    ⟨limit.lift (Subobject.wideCospan s) c, limit.lift_π c none⟩

/-- Every `w`-well-powered category with all `w`-small limits admits strong epimorphism–monomorphism
factorizations. -/
theorem hasStrongEpiMonoFactorisations_of_hasLimits_of_wellPowered (C : Type u) [Category.{v} C]
    [HasLimitsOfSize.{w, w} C] [LocallySmall.{w} C] [WellPowered.{w} C] :
    HasStrongEpiMonoFactorisations C := by
  have := hasFiniteLimits_of_hasLimitsOfSize C
  refine HasStrongEpiMonoFactorisations.mk fun {X Y} f ↦ ?_
  let S : Set (Subobject Y) := { P : Subobject Y | P.Factors f }
  let M : Subobject Y := Subobject.sInf.{w} S
  have hMf : M.Factors f := (Subobject.sInf_factors.{w} S f).2 fun _ hP ↦ hP
  let e : X ⟶ (M : C) := M.factorThru f hMf
  let m : (M : C) ⟶ Y := M.arrow
  have hepi : Epi e := ⟨fun {Z} u v huv ↦ by
    let q := equalizer.ι u v
    let Q : Subobject Y := Subobject.mk (q ≫ m)
    have hQf : Q.Factors f := (Subobject.mk_factors_iff (q ≫ m) f).2
      ⟨equalizer.lift e huv, show equalizer.lift e huv ≫ (MonoOver.mk (q ≫ m)).arrow = f by
        change equalizer.lift e huv ≫ (q ≫ m) = f
        rw [← Category.assoc, equalizer.lift_ι, Subobject.factorThru_arrow]⟩
    have hMQ : M ≤ Q := Subobject.sInf_le S Q hQf
    let s : (M : C) ⟶ equalizer u v := Subobject.ofLEMk M (q ≫ m) hMQ
    have hsq : s ≫ q = 𝟙 (M : C) := by
      rw [← cancel_mono m, Category.assoc, Category.id_comp]
      exact Subobject.ofLEMk_comp hMQ
    calc u = (s ≫ q) ≫ u := by rw [hsq, Category.id_comp]
      _ = s ≫ (q ≫ v) := by rw [Category.assoc, equalizer.condition]
      _ = (s ≫ q) ≫ v := by rw [Category.assoc]
      _ = v := by rw [hsq, Category.id_comp]⟩
  have hstrong : StrongEpi e := StrongEpi.mk' fun A B z _ u v sq ↦ by
    let Q : Subobject Y := Subobject.mk (pullback.snd z v ≫ m)
    have hQf : Q.Factors f := (Subobject.mk_factors_iff (pullback.snd z v ≫ m) f).2
      ⟨pullback.lift u e sq.w, show pullback.lift u e sq.w ≫
          (MonoOver.mk (pullback.snd z v ≫ m)).arrow = f by
        change pullback.lift u e sq.w ≫ (pullback.snd z v ≫ m) = f
        rw [← Category.assoc, pullback.lift_snd, Subobject.factorThru_arrow]⟩
    have hMQ : M ≤ Q := Subobject.sInf_le S Q hQf
    let s : (M : C) ⟶ pullback z v := Subobject.ofLEMk M (pullback.snd z v ≫ m) hMQ
    have hsp₂ : s ≫ pullback.snd z v = 𝟙 (M : C) := by
      rw [← cancel_mono m, Category.assoc, Category.id_comp]
      exact Subobject.ofLEMk_comp hMQ
    refine CommSq.HasLift.mk'
      { l := s ≫ pullback.fst z v
        fac_left := by
          rw [← cancel_mono z, Category.assoc, Category.assoc, pullback.condition,
            reassoc_of% hsp₂, sq.w]
        fac_right := by
          rw [Category.assoc, pullback.condition, reassoc_of% hsp₂] }
  exact { I := (M : C), e := e, m := m, fac := M.factorThru_arrow f hMf }

/-- Every locally `κ`-presentable category (`κ : Cardinal.{w}` regular) admits strong
epimorphism–monomorphism factorizations. -/
theorem hasStrongEpiMonoFactorisations_of_isCardinalLocallyPresentable (C : Type u)
    [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable.{w} C κ] :
    HasStrongEpiMonoFactorisations C :=
  have := hasLimitsOfSize_of_isCardinalLocallyPresentable C κ
  have := wellPowered_of_isCardinalLocallyPresentable C κ
  hasStrongEpiMonoFactorisations_of_hasLimits_of_wellPowered.{w} C

/-- Every locally presentable category admits strong epimorphism–monomorphism factorizations. -/
theorem hasStrongEpiMonoFactorisations_of_isLocallyPresentable (C : Type u) [Category.{v} C]
    [IsLocallyPresentable.{w} C] :
    HasStrongEpiMonoFactorisations C := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  exact hasStrongEpiMonoFactorisations_of_isCardinalLocallyPresentable C κ

end StrongEpiMonoFactorisation

section AdjointFunctorTheorem

private noncomputable def isColimitOfReflectsFullFaithful {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] {J : Type w} [Category.{w'} J]
    (H : C ⥤ D) [H.Full] [H.Faithful] {K : J ⥤ C} {c : Cocone K}
    (ht : IsColimit (H.mapCocone c)) : IsColimit c where
  desc s := H.preimage (ht.desc (H.mapCocone s))
  fac s j := H.map_injective (by
    rw [H.map_comp, H.map_preimage]
    exact ht.fac (H.mapCocone s) j)
  uniq s m hm := H.map_injective ((ht.uniq (H.mapCocone s) (H.map m) fun j ↦ by
    dsimp
    rw [← H.map_comp, hm j]).trans (H.map_preimage _).symm)

/-- **Adámek–Rosický Adjoint Functor Theorem (accessibility of right adjoints)**: every right
adjoint functor between locally presentable categories is accessible. -/
theorem Functor.isAccessible_of_isRightAdjoint {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] [IsLocallyPresentable.{w} C]
    [IsLocallyPresentable.{w} D] (F : C ⥤ D) [F.IsRightAdjoint] :
    F.IsAccessible.{w} := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} D
  obtain ⟨κ', _, hle⟩ :=
    ObjectProperty.le_isCardinalPresentable ((isCardinalPresentable.{w} D κ).map F.leftAdjoint)
  refine ⟨κ', inferInstance, ⟨fun J _ _ ↦ ⟨fun {G} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩⟩
  let I := (isCardinalPresentable.{w} D κ).ι
  let R := Presheaf.restrictedYoneda I
  refine ⟨isColimitOfReflectsFullFaithful R ?_⟩
  refine evaluationJointlyReflectsColimits _ fun X ↦ ?_
  have hX : IsCardinalPresentable (F.leftAdjoint.obj X.unop.obj) κ' :=
    hle _ ⟨X.unop.obj, X.unop.property, ⟨Iso.refl _⟩⟩
  have _ : PreservesColimitsOfShape J (coyoneda.obj (op (F.leftAdjoint.obj X.unop.obj))) :=
    Functor.preservesColimitsOfShape_of_isCardinalAccessible
      (coyoneda.obj (op (F.leftAdjoint.obj X.unop.obj))) κ' J
  have adj := Adjunction.ofIsRightAdjoint F
  let iso : F ⋙ R ⋙ (evaluation _ _).obj X ⋙ uliftFunctor.{v} ≅
      coyoneda.obj (op (F.leftAdjoint.obj X.unop.obj)) ⋙ uliftFunctor.{v'} :=
    NatIso.ofComponents
      (fun Z ↦ (Equiv.ulift.trans ((adj.homEquiv X.unop.obj Z).symm.trans Equiv.ulift.symm)).toIso)
      fun {Z₁ Z₂} g ↦ by
        ext ⟨f⟩
        apply ULift.down_injective
        simpa [R, I] using adj.homEquiv_naturality_right_symm f g
  have _ : PreservesColimit G (F ⋙ R ⋙ (evaluation _ _).obj X ⋙ uliftFunctor.{v}) :=
    preservesColimit_of_natIso G iso.symm
  exact isColimitOfReflectsFullFaithful uliftFunctor.{v}
    (isColimitOfPreserves (F ⋙ R ⋙ (evaluation _ _).obj X ⋙ uliftFunctor.{v}) hc)

/-- **Adámek–Rosický Adjoint Functor Theorem (existence of left adjoints)**: every accessible
`w`-small-limit-preserving functor between locally presentable categories (relative to universe
`w`) is a right adjoint. -/
theorem Functor.isRightAdjoint_of_isAccessible_of_preservesLimits
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D]
    (F : C ⥤ D) [F.IsAccessible.{w}] [PreservesLimitsOfSize.{w, w} F] :
    F.IsRightAdjoint :=
  have := hasLimitsOfSize_of_isLocallyPresentable C
  isRightAdjoint_of_preservesLimits_of_solutionSetCondition F
    (SolutionSetCondition.of_isCardinalAccessible.{w} F)

/-- **Adámek–Rosický Adjoint Functor Theorem**: a functor between locally presentable categories
(relative to universe `w`) is a right adjoint if and only if it is accessible and preserves all
`w`-small limits. -/
theorem Functor.isRightAdjoint_iff_isAccessible_and_preservesLimits
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D]
    (F : C ⥤ D) :
    F.IsRightAdjoint ↔ F.IsAccessible.{w} ∧ Nonempty (PreservesLimitsOfSize.{w, w} F) :=
  ⟨fun _ ↦ ⟨isAccessible_of_isRightAdjoint F, ⟨inferInstance⟩⟩,
    fun ⟨_, ⟨_⟩⟩ ↦ isRightAdjoint_of_isAccessible_of_preservesLimits F⟩

end AdjointFunctorTheorem

section CountablyCodirected

/-- Regularity of the successor cardinal `Order.succ ℵ₀ = ℵ₁`. -/
instance instFactIsRegularSuccAleph0 : Fact (Order.succ Cardinal.aleph0.{w}).IsRegular :=
  ⟨Cardinal.isRegular_succ le_rfl⟩

/-- A preordered type `I` is countably codirected if every countable subset `s ⊆ I` admits a
lower bound `b ≤ x` for all `x ∈ s`. -/
class IsCountablyCodirected (I : Type u) [Preorder I] : Prop where
  /-- Every countable subset admits a common lower bound. -/
  exists_le : ∀ s : Set I, s.Countable → ∃ b : I, ∀ x ∈ s, b ≤ x

/-- Characterization of `IsCountablyCodirected`. -/
@[simp, grind =]
lemma isCountablyCodirected_iff (I : Type u) [Preorder I] :
    IsCountablyCodirected I ↔ ∀ s : Set I, s.Countable → ∃ b : I, ∀ x ∈ s, b ≤ x :=
  ⟨fun h ↦ h.exists_le, fun h ↦ ⟨h⟩⟩

/-- Order-isomorphic preorders are simultaneously countably codirected. -/
lemma isCountablyCodirected_iff_of_orderIso {I : Type u} {I' : Type u'}
    [Preorder I] [Preorder I'] (e : I ≃o I') :
    IsCountablyCodirected I ↔ IsCountablyCodirected I' := by
  simp only [isCountablyCodirected_iff]
  constructor
  · intro h s hs
    obtain ⟨b, hb⟩ := h (e.symm '' s) (hs.image e.symm)
    refine ⟨e b, fun x hx ↦ ?_⟩
    simpa only [OrderIso.apply_symm_apply] using e.monotone (hb (e.symm x) ⟨x, hx, rfl⟩)
  · intro h s hs
    obtain ⟨b, hb⟩ := h (e '' s) (hs.image e)
    refine ⟨e.symm b, fun x hx ↦ ?_⟩
    simpa only [OrderIso.symm_apply_apply] using e.symm.monotone (hb (e x) ⟨x, hx, rfl⟩)

/-- Every countably codirected preorder is nonempty (taking a lower bound for `∅`). -/
theorem IsCountablyCodirected.nonempty {I : Type u} [Preorder I]
    [IsCountablyCodirected I] : Nonempty I :=
  let ⟨b, _⟩ := IsCountablyCodirected.exists_le (∅ : Set I) Set.countable_empty
  ⟨b⟩

/-- Every countably codirected preorder is a cofiltered category. -/
instance (priority := 100) IsCountablyCodirected.isCofiltered (I : Type u) [Preorder I]
    [IsCountablyCodirected I] : IsCofiltered I where
  nonempty := IsCountablyCodirected.nonempty
  cone_objs X Y :=
    let ⟨b, hb⟩ := IsCountablyCodirected.exists_le ({X, Y} : Set I)
      (Set.Finite.countable ((Set.finite_singleton Y).insert X))
    ⟨b, homOfLE (hb X (Set.mem_insert X _)),
      homOfLE (hb Y (Set.mem_insert_of_mem X rfl)), trivial⟩
  cone_maps _ _ _ _ := ⟨_, 𝟙 _, by subsingleton⟩

/-- A preorder `I` is countably codirected if and only if its opposite category `Iᵒᵖ` is
`(Order.succ ℵ₀)`-filtered. -/
theorem IsCountablyCodirected.iff_isCardinalFiltered_op_succ_aleph0 (I : Type u) [Preorder I] :
    IsCountablyCodirected I ↔ IsCardinalFiltered Iᵒᵖ (Order.succ Cardinal.aleph0.{w}) := by
  constructor
  · intro _
    refine ⟨fun {A _} F hA ↦ ?_⟩
    have hA_obj := hasCardinalLT_of_hasCardinalLT_arrow hA
    rw [hasCardinalLT_iff_cardinal_mk_lt, Order.lt_succ_iff, Cardinal.mk_le_aleph0_iff] at hA_obj
    obtain ⟨b, hb⟩ :=
      IsCountablyCodirected.exists_le (Set.range fun a : A ↦ (F.obj a).unop) (Set.countable_range _)
    exact ⟨Cocone.mk (op b)
      { app a := (homOfLE (hb _ ⟨a, rfl⟩)).op
        naturality _ _ _ := by subsingleton }⟩
  · intro h
    refine ⟨fun s hs ↦ ?_⟩
    have : Countable s := hs.to_subtype
    have hcard :
        HasCardinalLT (Arrow (Discrete (Shrink.{w} s))) (Order.succ Cardinal.aleph0.{w}) := by
      rw [hasCardinalLT_arrow_discrete_iff, hasCardinalLT_iff_cardinal_mk_lt, Order.lt_succ_iff,
        Cardinal.mk_le_aleph0_iff]
      exact Countable.of_equiv _ (equivShrink.{w} s)
    let F : Discrete (Shrink.{w} s) ⥤ Iᵒᵖ :=
      Discrete.functor fun a ↦ op ((equivShrink.{w} s).symm a).val
    obtain ⟨c⟩ := h.nonempty_cocone F hcard
    refine ⟨c.pt.unop, fun x hx ↦ ?_⟩
    have hle : c.pt.unop ≤ ((equivShrink.{w} s).symm (equivShrink.{w} s ⟨x, hx⟩)).val :=
      leOfHom (c.ι.app ⟨equivShrink.{w} s ⟨x, hx⟩⟩).unop
    simpa only [Equiv.symm_apply_apply] using hle

/-- If a countably codirected preorder `I` is covered by countably many subsets `S k` (`k : ℕ`),
then at least one `S k` is downward initial in `I`. -/
theorem IsCountablyCodirected.exists_initial_of_iUnion_eq_univ {I : Type u} [Preorder I]
    [IsCountablyCodirected I] (S : ℕ → Set I) (hS : (⋃ k : ℕ, S k) = Set.univ) :
    ∃ k : ℕ, ∀ i : I, ∃ j ∈ S k, j ≤ i := by
  by_contra! hnot
  choose f hf using hnot
  obtain ⟨b, hb⟩ := IsCountablyCodirected.exists_le (Set.range f) (Set.countable_range f)
  have hb_univ : b ∈ ⋃ k : ℕ, S k := hS.symm ▸ Set.mem_univ b
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hb_univ
  exact hf k b hk (hb (f k) ⟨k, rfl⟩)

/-- A downward-initial subset `S` of a cofiltered preorder `I` is itself cofiltered. -/
theorem isCofiltered_subtype_of_isInitial {I : Type u} [Preorder I] [IsCofiltered I]
    (S : Set I) (hS : ∀ i : I, ∃ j ∈ S, j ≤ i) : IsCofiltered S := by
  let F : S ⥤ I := Monotone.functor (f := (Subtype.val : S → I)) fun _ _ h ↦ h
  have : F.Faithful := ⟨fun _ ↦ by subsingleton⟩
  have : F.Full := ⟨fun f ↦ ⟨homOfLE f.le, by subsingleton⟩⟩
  exact IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful F fun i ↦
    let ⟨j, hj, hji⟩ := hS i
    ⟨⟨j, hj⟩, ⟨homOfLE hji⟩⟩

/-- A downward-initial subset `S` of a countably codirected preorder `I` is itself countably
codirected. -/
theorem isCountablyCodirected_subtype_of_isInitial {I : Type u} [Preorder I]
    [IsCountablyCodirected I] (S : Set I) (hS : ∀ i : I, ∃ j ∈ S, j ≤ i) :
    IsCountablyCodirected S := by
  refine ⟨fun t ht ↦ ?_⟩
  obtain ⟨b, hb⟩ := IsCountablyCodirected.exists_le (Subtype.val '' t) (ht.image Subtype.val)
  obtain ⟨j, hj, hjb⟩ := hS b
  exact ⟨⟨j, hj⟩, fun y hy ↦ hjb.trans (hb y.val ⟨y, hy, rfl⟩)⟩

/-- The inclusion functor of a downward-initial subset `S` of a cofiltered preorder `I` is
initial. -/
theorem initial_incl_of_isInitial {I : Type u} [Preorder I] [IsCofiltered I]
    (S : Set I) (hS : ∀ i : I, ∃ j ∈ S, j ≤ i) :
    (Monotone.functor (f := (Subtype.val : S → I)) fun _ _ h ↦ h).Initial := by
  let F : S ⥤ I := Monotone.functor (f := (Subtype.val : S → I)) fun _ _ h ↦ h
  have : F.Faithful := ⟨fun _ ↦ by subsingleton⟩
  have : F.Full := ⟨fun f ↦ ⟨homOfLE f.le, by subsingleton⟩⟩
  exact Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful F fun i ↦
    let ⟨j, hj, hji⟩ := hS i
    ⟨⟨j, hj⟩, ⟨homOfLE hji⟩⟩

end CountablyCodirected

section LimitDecomposition

private structure CountableSubcategory (J : Type w) [SmallCategory J] where
  obj : Set J
  hom : MorphismProperty J
  src : ∀ {x y : J} {f : x ⟶ y}, hom f → x ∈ obj
  tgt : ∀ {x y : J} {f : x ⟶ y}, hom f → y ∈ obj
  id_mem : ∀ {x : J}, x ∈ obj → hom (𝟙 x)
  comp_mem : ∀ {x y z : J} {f : x ⟶ y} {g : y ⟶ z}, hom f → hom g → hom (f ≫ g)
  countable_obj : obj.Countable
  countable_hom : ∀ x y : J, { f : x ⟶ y | hom f }.Countable

private lemma CountableSubcategory.ext {J : Type w} [SmallCategory J]
    {S₁ S₂ : CountableSubcategory J} (hobj : S₁.obj = S₂.obj)
    (hhom : ∀ {x y : J} (f : x ⟶ y), S₁.hom f ↔ S₂.hom f) : S₁ = S₂ := by
  cases S₁
  cases S₂
  rename_i hom₁ _ _ _ _ _ _ _ hom₂ _ _ _ _ _ _
  have hhom' : hom₁ = hom₂ := by
    funext x y f
    exact propext (hhom f)
  subst hobj
  subst hhom'
  rfl

private instance instPartialOrderCountableSubcategory (J : Type w) [SmallCategory J] :
    PartialOrder (CountableSubcategory J) where
  le S₁ S₂ := S₂.obj ⊆ S₁.obj ∧ S₂.hom ≤ S₁.hom
  le_refl _ := ⟨Set.Subset.rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₂₃.1.trans h₁₂.1, h₂₃.2.trans h₁₂.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := CountableSubcategory.ext
    (Set.Subset.antisymm h₂₁.1 h₁₂.1) (fun f ↦ ⟨fun hf ↦ h₂₁.2 _ hf, fun hf ↦ h₁₂.2 _ hf⟩)

private structure SubcatObj {J : Type w} [SmallCategory J] (S : CountableSubcategory J) where
  obj : J
  prop : obj ∈ S.obj

private structure SubcatHom {J : Type w} [SmallCategory J] {S : CountableSubcategory J}
    (X Y : SubcatObj S) where
  hom : X.obj ⟶ Y.obj
  prop : S.hom hom

private lemma SubcatHom.ext {J : Type w} [SmallCategory J] {S : CountableSubcategory J}
    {X Y : SubcatObj S} {f g : SubcatHom X Y} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  subst h
  rfl

private instance instSmallCategorySubcatObj {J : Type w} [SmallCategory J]
    (S : CountableSubcategory J) : SmallCategory (SubcatObj S) where
  Hom X Y := SubcatHom X Y
  id X := ⟨𝟙 X.obj, S.id_mem X.prop⟩
  comp f g := ⟨f.hom ≫ g.hom, S.comp_mem f.prop g.prop⟩
  id_comp f := SubcatHom.ext (Category.id_comp f.hom)
  comp_id f := SubcatHom.ext (Category.comp_id f.hom)
  assoc f g h := SubcatHom.ext (Category.assoc f.hom g.hom h.hom)

private instance instCountableSubcatObj {J : Type w} [SmallCategory J]
    (S : CountableSubcategory J) : Countable (SubcatObj S) :=
  have := S.countable_obj.to_subtype
  Countable.of_equiv S.obj
    ⟨fun x ↦ ⟨x.val, x.property⟩, fun x ↦ ⟨x.obj, x.prop⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instCountableSubcatHom {J : Type w} [SmallCategory J]
    {S : CountableSubcategory J} (X Y : SubcatObj S) : Countable (X ⟶ Y) :=
  have := (S.countable_hom X.obj Y.obj).to_subtype
  Countable.of_equiv { f : X.obj ⟶ Y.obj | S.hom f }
    ⟨fun f ↦ ⟨f.val, f.property⟩, fun f ↦ ⟨f.hom, f.prop⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private abbrev subcatIncl {J : Type w} [SmallCategory J] (S : CountableSubcategory J) :
    SubcatObj S ⥤ J where
  obj X := X.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev subcatMapLE {J : Type w} [SmallCategory J] {S₁ S₂ : CountableSubcategory J}
    (h : S₁ ≤ S₂) : SubcatObj S₂ ⥤ SubcatObj S₁ where
  obj X := ⟨X.obj, h.1 X.prop⟩
  map f := ⟨f.hom, h.2 _ f.prop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private inductive GenHom {J : Type w} [SmallCategory J]
    (obj₀ : Set J) (hom₀ : MorphismProperty J) : ∀ {x y : J}, (x ⟶ y) → Prop
  | id {x : J} : x ∈ obj₀ → GenHom obj₀ hom₀ (𝟙 x)
  | cons {x y z : J} {f : x ⟶ y} {g : y ⟶ z} :
      hom₀ f → GenHom obj₀ hom₀ g → GenHom obj₀ hom₀ (f ≫ g)

private lemma GenHom.comp {J : Type w} [SmallCategory J]
    {obj₀ : Set J} {hom₀ : MorphismProperty J}
    {x y z : J} {f : x ⟶ y} {g : y ⟶ z}
    (hf : GenHom obj₀ hom₀ f) (hg : GenHom obj₀ hom₀ g) :
    GenHom obj₀ hom₀ (f ≫ g) := by
  induction hf with
  | id _ => simpa only [Category.id_comp] using hg
  | cons hf₁ _ ih =>
    rw [Category.assoc]
    exact GenHom.cons hf₁ (ih hg)

private lemma GenHom.of {J : Type w} [SmallCategory J]
    {obj₀ : Set J} {hom₀ : MorphismProperty J}
    (htgt : ∀ {x y : J} {f : x ⟶ y}, hom₀ f → y ∈ obj₀)
    {x y : J} {f : x ⟶ y} (hf : hom₀ f) : GenHom obj₀ hom₀ f := by
  simpa only [Category.comp_id] using GenHom.cons hf (GenHom.id (htgt hf))

private lemma GenHom.src {J : Type w} [SmallCategory J]
    {obj₀ : Set J} {hom₀ : MorphismProperty J}
    (hsrc : ∀ {x y : J} {f : x ⟶ y}, hom₀ f → x ∈ obj₀)
    {x y : J} {f : x ⟶ y} (hf : GenHom obj₀ hom₀ f) : x ∈ obj₀ := by
  cases hf with
  | id hx => exact hx
  | cons hf₁ _ => exact hsrc hf₁

private lemma GenHom.tgt {J : Type w} [SmallCategory J]
    {obj₀ : Set J} {hom₀ : MorphismProperty J}
    {x y : J} {f : x ⟶ y} (hf : GenHom obj₀ hom₀ f) : y ∈ obj₀ := by
  induction hf with
  | id hy => exact hy
  | cons _ _ ih => exact ih

private noncomputable def evalGenList {J : Type w} [SmallCategory J]
    (obj₀ : Set J) (hom₀ : MorphismProperty J) (x : J) :
    List (Σ (a b : obj₀), { f : a.val ⟶ b.val // hom₀ f }) → Option (Σ y : J, x ⟶ y)
  | [] => some ⟨x, 𝟙 x⟩
  | ⟨a, b, f, _⟩ :: rest =>
      @dite _ (x = a.val) (Classical.propDecidable _)
        (fun h ↦
          match evalGenList obj₀ hom₀ b.val rest with
          | some ⟨z, g⟩ => some ⟨z, eqToHom h ≫ f ≫ g⟩
          | none => none)
        (fun _ ↦ none)

private lemma exists_evalGenList {J : Type w} [SmallCategory J]
    {obj₀ : Set J} {hom₀ : MorphismProperty J}
    (hsrc : ∀ {x y : J} {f : x ⟶ y}, hom₀ f → x ∈ obj₀)
    (htgt : ∀ {x y : J} {f : x ⟶ y}, hom₀ f → y ∈ obj₀)
    {x y : J} {f : x ⟶ y} (hf : GenHom obj₀ hom₀ f) :
    ∃ l : List (Σ (a b : obj₀), { f : a.val ⟶ b.val // hom₀ f }),
      evalGenList obj₀ hom₀ x l = some ⟨y, f⟩ := by
  induction hf with
  | id _ => exact ⟨[], rfl⟩
  | @cons x y z f g hf₁ _ ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨⟨⟨x, hsrc hf₁⟩, ⟨y, htgt hf₁⟩, f, hf₁⟩ :: l, ?_⟩
    simp [evalGenList, hl]

private noncomputable def subcatClosure {J : Type w} [SmallCategory J]
    (obj₀ : Set J) (hom₀ : MorphismProperty J)
    (hsrc : ∀ {x y : J} {f : x ⟶ y}, hom₀ f → x ∈ obj₀)
    (htgt : ∀ {x y : J} {f : x ⟶ y}, hom₀ f → y ∈ obj₀)
    (hobj : obj₀.Countable) (hhom : ∀ x y : J, { f : x ⟶ y | hom₀ f }.Countable) :
    CountableSubcategory J where
  obj := obj₀
  hom _ _ f := GenHom obj₀ hom₀ f
  src hf := GenHom.src hsrc hf
  tgt hf := GenHom.tgt hf
  id_mem hx := GenHom.id hx
  comp_mem hf hg := GenHom.comp hf hg
  countable_obj := hobj
  countable_hom x y := by
    have _ : Countable obj₀ := hobj.to_subtype
    have _ (a b : obj₀) : Countable { f : a.val ⟶ b.val // hom₀ f } := (hhom a.val b.val).to_subtype
    let code (f : { f : x ⟶ y | GenHom obj₀ hom₀ f }) :=
      (exists_evalGenList hsrc htgt f.property).choose
    have hcode : Function.Injective code := by
      intro f₁ f₂ hEq
      have h₁ := (exists_evalGenList hsrc htgt f₁.property).choose_spec
      have h₂ := (exists_evalGenList hsrc htgt f₂.property).choose_spec
      change evalGenList obj₀ hom₀ x (code f₁) = some ⟨y, f₁.val⟩ at h₁
      change evalGenList obj₀ hom₀ x (code f₂) = some ⟨y, f₂.val⟩ at h₂
      rw [hEq, h₂] at h₁
      exact Subtype.ext (eq_of_heq (Sigma.mk.inj (Option.some.inj h₁)).2.symm)
    exact (Function.Injective.countable hcode).to_set

@[simp]
private lemma subcatClosure_obj {J : Type w} [SmallCategory J]
    (obj₀ : Set J) (hom₀ : MorphismProperty J)
    (hsrc : ∀ {x y : J} {f : x ⟶ y}, hom₀ f → x ∈ obj₀)
    (htgt : ∀ {x y : J} {f : x ⟶ y}, hom₀ f → y ∈ obj₀)
    (hobj : obj₀.Countable) (hhom : ∀ x y : J, { f : x ⟶ y | hom₀ f }.Countable) :
    (subcatClosure obj₀ hom₀ hsrc htgt hobj hhom).obj = obj₀ :=
  rfl

@[simp]
private lemma subcatClosure_hom {J : Type w} [SmallCategory J]
    (obj₀ : Set J) (hom₀ : MorphismProperty J)
    (hsrc : ∀ {x y : J} {f : x ⟶ y}, hom₀ f → x ∈ obj₀)
    (htgt : ∀ {x y : J} {f : x ⟶ y}, hom₀ f → y ∈ obj₀)
    (hobj : obj₀.Countable) (hhom : ∀ x y : J, { f : x ⟶ y | hom₀ f }.Countable)
    {x y : J} (f : x ⟶ y) :
    (subcatClosure obj₀ hom₀ hsrc htgt hobj hhom).hom f ↔ GenHom obj₀ hom₀ f :=
  Iff.rfl

private noncomputable instance instIsCountablyCodirectedCountableSubcategory
    (J : Type w) [SmallCategory J] : IsCountablyCodirected (CountableSubcategory J) where
  exists_le 𝒜 h𝒜 := by
    let obj₀ : Set J := ⋃ S ∈ 𝒜, S.obj
    let hom₀ : MorphismProperty J := fun _ _ f ↦ ∃ S ∈ 𝒜, S.hom f
    have hsrc {x y : J} {f : x ⟶ y} (hf : hom₀ f) : x ∈ obj₀ :=
      let ⟨S, hS, hSf⟩ := hf
      Set.mem_biUnion hS (S.src hSf)
    have htgt {x y : J} {f : x ⟶ y} (hf : hom₀ f) : y ∈ obj₀ :=
      let ⟨S, hS, hSf⟩ := hf
      Set.mem_biUnion hS (S.tgt hSf)
    have hobj : obj₀.Countable := h𝒜.biUnion fun S _ ↦ S.countable_obj
    have hhom (x y : J) : { f : x ⟶ y | hom₀ f }.Countable := by
      have hsub : { f : x ⟶ y | hom₀ f } = ⋃ S ∈ 𝒜, { f : x ⟶ y | S.hom f } := by
        ext f
        simp [hom₀]
      rw [hsub]
      exact h𝒜.biUnion fun S _ ↦ S.countable_hom x y
    refine ⟨subcatClosure obj₀ hom₀ hsrc htgt hobj hhom, fun S hS ↦ ⟨?_, ?_⟩⟩
    · exact Set.subset_biUnion_of_mem (u := fun S ↦ S.obj) hS
    · intro x y f hf
      exact GenHom.of htgt ⟨S, hS, hf⟩

private noncomputable def singletonSubcat {J : Type w} [SmallCategory J] (j : J) :
    CountableSubcategory J :=
  subcatClosure {j} (⊥ : MorphismProperty J) (fun hf ↦ False.elim hf) (fun hf ↦ False.elim hf)
    (Set.countable_singleton j) (fun _ _ ↦ Set.countable_empty)

private lemma mem_singletonSubcat {J : Type w} [SmallCategory J] (j : J) :
    j ∈ (singletonSubcat j).obj := by
  dsimp [singletonSubcat]
  exact Set.mem_singleton j

private lemma singletonSubcat_hom {J : Type w} [SmallCategory J] {j : J} {x y : J}
    (f : x ⟶ y) : (singletonSubcat j).hom f ↔ GenHom {j} (⊥ : MorphismProperty J) f :=
  Iff.rfl

private lemma singletonSubcat_le_of_mem {J : Type w} [SmallCategory J]
    {S : CountableSubcategory J} {j : J} (hj : j ∈ S.obj) : S ≤ singletonSubcat j := by
  refine ⟨fun x hx ↦ ?_, fun x y f hf ↦ ?_⟩
  · dsimp [singletonSubcat] at hx
    rcases Set.mem_singleton_iff.1 hx with rfl
    exact hj
  · rw [singletonSubcat_hom] at hf
    induction hf with
    | id hx =>
      rcases Set.mem_singleton_iff.1 hx with rfl
      exact S.id_mem hj
    | cons hf₁ _ _ => exact False.elim hf₁

private noncomputable def pairArrowSubcat {J : Type w} [SmallCategory J] {j₁ j₂ : J}
    (f : j₁ ⟶ j₂) : CountableSubcategory J :=
  subcatClosure {j₁, j₂}
    (fun x y g ↦ ∃ (hx : x = j₁) (hy : y = j₂), g = eqToHom hx ≫ f ≫ eqToHom hy.symm :
      MorphismProperty J)
    (fun ⟨hx, _⟩ ↦ hx ▸ Set.mem_insert j₁ {j₂})
    (fun ⟨_, hy, _⟩ ↦ hy ▸ Set.mem_insert_of_mem j₁ rfl)
    (Set.Finite.countable ((Set.finite_singleton j₂).insert j₁))
    (fun _ _ ↦ Set.Subsingleton.countable fun _ ⟨_, _, hg₁⟩ _ ⟨_, _, hg₂⟩ ↦
      hg₁.trans hg₂.symm)

private lemma pairArrowSubcat_le_left {J : Type w} [SmallCategory J] {j₁ j₂ : J} (f : j₁ ⟶ j₂) :
    pairArrowSubcat f ≤ singletonSubcat j₁ :=
  singletonSubcat_le_of_mem (by dsimp [pairArrowSubcat]; exact Set.mem_insert j₁ {j₂})

private lemma pairArrowSubcat_le_right {J : Type w} [SmallCategory J] {j₁ j₂ : J} (f : j₁ ⟶ j₂) :
    pairArrowSubcat f ≤ singletonSubcat j₂ :=
  singletonSubcat_le_of_mem (by dsimp [pairArrowSubcat]; exact Set.mem_insert_of_mem j₁ rfl)

private lemma hom_mem_pairArrowSubcat {J : Type w} [SmallCategory J] {j₁ j₂ : J} (f : j₁ ⟶ j₂) :
    (pairArrowSubcat f).hom f := by
  refine GenHom.of (hom₀ := (fun x y g ↦
      ∃ (hx : x = j₁) (hy : y = j₂), g = eqToHom hx ≫ f ≫ eqToHom hy.symm : MorphismProperty J))
    (fun ⟨_, hy, _⟩ ↦ hy ▸ Set.mem_insert_of_mem j₁ rfl) ⟨rfl, rfl, by simp⟩

private abbrev subcatWhisker {C : Type u} [Category.{v} C] {J : Type w} [SmallCategory J]
    (G : J ⥤ C) {S₁ S₂ : CountableSubcategory J} (h : S₁ ≤ S₂)
    (c : Cone (subcatIncl S₁ ⋙ G)) : Cone (subcatIncl S₂ ⋙ G) where
  pt := c.pt
  π.app x := c.π.app ((subcatMapLE h).obj x)
  π.naturality _ _ f := c.π.naturality ((subcatMapLE h).map f)

private noncomputable abbrev subcatLimitDiagram {C : Type u} [Category.{v} C]
    {J : Type w} [SmallCategory J] (G : J ⥤ C) [HasLimitsOfSize.{w, w} C] :
    CountableSubcategory J ⥤ C where
  obj S := limit (subcatIncl S ⋙ G)
  map {S₁ S₂} h := limit.lift (subcatIncl S₂ ⋙ G)
    (subcatWhisker G (leOfHom h) (limit.cone (subcatIncl S₁ ⋙ G)))
  map_id S := limit.hom_ext fun x ↦ by
    rw [limit.lift_π]
    dsimp
    rw [Category.id_comp]
  map_comp {S₁ S₂ S₃} f g := limit.hom_ext fun x ↦ by
    rw [Category.assoc, limit.lift_π, limit.lift_π]
    dsimp
    rw [limit.lift_π]
    rfl

@[reassoc]
private lemma subcatLimitDiagram_map_π {C : Type u} [Category.{v} C]
    {J : Type w} [SmallCategory J] (G : J ⥤ C) [HasLimitsOfSize.{w, w} C]
    {S₁ S₂ : CountableSubcategory J} (h : S₁ ⟶ S₂) (x : SubcatObj S₂) :
    (subcatLimitDiagram G).map h ≫ limit.π (subcatIncl S₂ ⋙ G) x =
      limit.π (subcatIncl S₁ ⋙ G) ((subcatMapLE (leOfHom h)).obj x) := by
  dsimp
  rw [limit.lift_π]
  rfl

private noncomputable abbrev subcatLimitCone {C : Type u} [Category.{v} C]
    {J : Type w} [SmallCategory J] (G : J ⥤ C) [HasLimitsOfSize.{w, w} C] :
    Cone (subcatLimitDiagram G) where
  pt := limit G
  π.app S := limit.lift (subcatIncl S ⋙ G) ((limit.cone G).whisker (subcatIncl S))
  π.naturality {S₁ S₂} h := limit.hom_ext fun x ↦ by
    dsimp
    rw [Category.id_comp, Category.assoc, subcatLimitDiagram_map_π G h x,
      limit.lift_π, limit.lift_π]
    rfl

@[reassoc]
private lemma subcatLimitCone_π_app_π {C : Type u} [Category.{v} C]
    {J : Type w} [SmallCategory J] (G : J ⥤ C) [HasLimitsOfSize.{w, w} C]
    (S : CountableSubcategory J) (x : SubcatObj S) :
    (subcatLimitCone G).π.app S ≫ limit.π (subcatIncl S ⋙ G) x = limit.π G x.obj := by
  dsimp
  rw [limit.lift_π]
  rfl

private noncomputable def isLimitSubcatLimitCone {C : Type u} [Category.{v} C]
    {J : Type w} [SmallCategory J] (G : J ⥤ C) [HasLimitsOfSize.{w, w} C] :
    IsLimit (subcatLimitCone G) where
  lift c := limit.lift G
    { pt := c.pt
      π.app j := c.π.app (singletonSubcat j) ≫
        limit.π (subcatIncl (singletonSubcat j) ⋙ G) ⟨j, mem_singletonSubcat j⟩
      π.naturality {j₁ j₂} f := by
        dsimp
        rw [Category.id_comp]
        have h₁ : c.π.app (pairArrowSubcat f) ≫
            (subcatLimitDiagram G).map (homOfLE (pairArrowSubcat_le_left f)) =
            c.π.app (singletonSubcat j₁) :=
          c.w (homOfLE (pairArrowSubcat_le_left f))
        have h₂ : c.π.app (pairArrowSubcat f) ≫
            (subcatLimitDiagram G).map (homOfLE (pairArrowSubcat_le_right f)) =
            c.π.app (singletonSubcat j₂) :=
          c.w (homOfLE (pairArrowSubcat_le_right f))
        rw [← h₁, ← h₂, Category.assoc,
          subcatLimitDiagram_map_π G (homOfLE (pairArrowSubcat_le_right f))
            ⟨j₂, mem_singletonSubcat j₂⟩,
          Category.assoc, Category.assoc,
          subcatLimitDiagram_map_π_assoc G (homOfLE (pairArrowSubcat_le_left f))
            ⟨j₁, mem_singletonSubcat j₁⟩]
        have hw := limit.w (subcatIncl (pairArrowSubcat f) ⋙ G)
          (⟨f, hom_mem_pairArrowSubcat f⟩ :
            (⟨j₁, by dsimp [pairArrowSubcat]; exact Set.mem_insert j₁ {j₂}⟩ :
                SubcatObj (pairArrowSubcat f)) ⟶
              ⟨j₂, by dsimp [pairArrowSubcat]; exact Set.mem_insert_of_mem j₁ rfl⟩)
        dsimp at hw
        rw [hw] }
  fac c S := limit.hom_ext fun x ↦ by
    have hS : c.π.app S ≫ (subcatLimitDiagram G).map (homOfLE (singletonSubcat_le_of_mem x.prop)) =
        c.π.app (singletonSubcat x.obj) :=
      c.w (homOfLE (singletonSubcat_le_of_mem x.prop))
    dsimp
    rw [Category.assoc, subcatLimitCone_π_app_π, limit.lift_π]
    dsimp
    rw [← hS, Category.assoc, subcatLimitDiagram_map_π]
  uniq c m hm := limit.hom_ext fun j ↦ by
    rw [limit.lift_π]
    have hmj := congrArg (· ≫ limit.π (subcatIncl (singletonSubcat j) ⋙ G)
      ⟨j, mem_singletonSubcat j⟩) (hm (singletonSubcat j))
    dsimp at hmj ⊢
    rw [Category.assoc, subcatLimitCone_π_app_π] at hmj
    exact hmj

private noncomputable abbrev decompCone {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] {J : Type w} [SmallCategory J]
    (G : J ⥤ C) [HasLimitsOfSize.{w, w} C] (F : C ⥤ D)
    (hsub : ∀ S : CountableSubcategory J,
      IsLimit (F.mapCone (limit.cone (subcatIncl S ⋙ G))))
    (s : Cone (G ⋙ F)) : Cone (subcatLimitDiagram G ⋙ F) where
  pt := s.pt
  π.app S := (hsub S).lift (s.whisker (subcatIncl S))
  π.naturality {S₁ S₂} h := by
    dsimp
    rw [Category.id_comp]
    refine (hsub S₂).hom_ext fun x ↦ ?_
    have hfac₂ := (hsub S₂).fac (s.whisker (subcatIncl S₂)) x
    have hfac₁ := (hsub S₁).fac (s.whisker (subcatIncl S₁)) ((subcatMapLE (leOfHom h)).obj x)
    dsimp at hfac₂ hfac₁ ⊢
    rw [hfac₂, Category.assoc, ← F.map_comp, subcatLimitDiagram_map_π G h x]
    exact hfac₁.symm

private noncomputable def isLimitMapConeOfDecomp {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] {J : Type w} [SmallCategory J]
    (G : J ⥤ C) [HasLimitsOfSize.{w, w} C] (F : C ⥤ D)
    (hsub : ∀ S : CountableSubcategory J,
      IsLimit (F.mapCone (limit.cone (subcatIncl S ⋙ G))))
    (hcod : IsLimit (F.mapCone (subcatLimitCone G))) :
    IsLimit (F.mapCone (limit.cone G)) where
  lift s := hcod.lift (decompCone G F hsub s)
  fac s j := by
    have h₁ := hcod.fac (decompCone G F hsub s) (singletonSubcat j)
    have h₂ := congrArg
      (· ≫ F.map (limit.π (subcatIncl (singletonSubcat j) ⋙ G) ⟨j, mem_singletonSubcat j⟩)) h₁
    dsimp at h₂ ⊢
    rw [Category.assoc, ← F.map_comp, subcatLimitCone_π_app_π] at h₂
    exact h₂.trans ((hsub (singletonSubcat j)).fac (s.whisker (subcatIncl (singletonSubcat j)))
      ⟨j, mem_singletonSubcat j⟩)
  uniq s m hm := by
    refine hcod.uniq (decompCone G F hsub s) m fun S ↦ (hsub S).hom_ext fun x ↦ ?_
    dsimp
    rw [Category.assoc, ← F.map_comp, subcatLimitCone_π_app_π]
    have hfac := (hsub S).fac (s.whisker (subcatIncl S)) x
    dsimp at hfac
    rw [hfac]
    exact hm x.obj

/-- If `F : C ⥤ D` preserves limits of all `w`-small countable categories and all `w`-small
countably codirected posets, and `C` has `w`-small limits, then `F` preserves all `w`-small
limits. -/
theorem preservesLimitsOfSize_of_preserves_countable_and_countablyCodirected
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [HasLimitsOfSize.{w, w} C] (F : C ⥤ D)
    (hcount : ∀ (J : Type w) [SmallCategory J] [Countable J]
      [∀ x y : J, Countable (x ⟶ y)], PreservesLimitsOfShape J F)
    (hcodir : ∀ (I : Type w) [PartialOrder I] [IsCountablyCodirected I],
      PreservesLimitsOfShape I F) :
    PreservesLimitsOfSize.{w, w} F where
  preservesLimitsOfShape {J _} :=
    { preservesLimit {G} :=
        have _ (S : CountableSubcategory J) : PreservesLimitsOfShape (SubcatObj S) F :=
          hcount (SubcatObj S)
        have _ : PreservesLimitsOfShape (CountableSubcategory J) F :=
          hcodir (CountableSubcategory J)
        preservesLimit_of_preserves_limit_cone (limit.isLimit G)
          (isLimitMapConeOfDecomp G F
            (fun S ↦ isLimitOfPreserves F (limit.isLimit (subcatIncl S ⋙ G)))
            (isLimitOfPreserves F (isLimitSubcatLimitCone G))) }

/-- If `C` has equalizers (in particular if `C` is finitely complete) and countable products, and
`F : C ⥤ D` preserves equalizers and countable products, then `F` preserves limits indexed by any
countable category `J` in arbitrary universes. -/
theorem preservesLimitsOfShape_of_countableCategory_of_preservesEqualizers_and_countableProducts
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [HasEqualizers C] [HasCountableProducts C] (F : C ⥤ D)
    [PreservesLimitsOfShape WalkingParallelPair F]
    [∀ (α : Type) [Countable α], PreservesLimitsOfShape (Discrete α) F]
    (J : Type w') [Category.{v'} J] [Countable J] [∀ x y : J, Countable (x ⟶ y)] :
    PreservesLimitsOfShape J F := by
  have : CountableCategory J := ⟨inferInstance, inferInstance⟩
  let J' := CountableCategory.HomAsType J
  have _ : Countable (Σ p : J' × J', p.1 ⟶ p.2) := inferInstance
  have _ : PreservesLimitsOfShape J' F := preservesLimit_of_preservesEqualizers_and_product F
  exact preservesLimitsOfShape_of_equiv (CountableCategory.homAsTypeEquiv J) F

end LimitDecomposition

section Witnesses

/-- Concrete nontrivial witness: `Type u` has all `u`-small limits via local presentability. -/
theorem hasLimitsOfSize_type : HasLimitsOfSize.{u, u} (Type u) :=
  hasLimitsOfSize_of_isLocallyPresentable (Type u)

/-- Concrete nontrivial witness: `Type u` has strong epimorphism–monomorphism factorizations. -/
theorem hasStrongEpiMonoFactorisations_type : HasStrongEpiMonoFactorisations (Type u) :=
  hasStrongEpiMonoFactorisations_of_isLocallyPresentable (Type u)

/-- Concrete nontrivial witness: `Discrete (ULift.{u} PUnit.{1}) ⥤ Type u` has all `u`-small
limits. -/
theorem hasLimitsOfSize_discretePUnitFunctorType :
    HasLimitsOfSize.{u, u} (Discrete (ULift.{u} PUnit.{1}) ⥤ Type u) :=
  hasLimitsOfSize_of_isLocallyPresentable (Discrete (ULift.{u} PUnit.{1}) ⥤ Type u)

/-- Concrete nontrivial witness: `Discrete (ULift.{u} PUnit.{1}) ⥤ Type u` has strong
epimorphism–monomorphism factorizations. -/
theorem hasStrongEpiMonoFactorisations_discretePUnitFunctorType :
    HasStrongEpiMonoFactorisations (Discrete (ULift.{u} PUnit.{1}) ⥤ Type u) :=
  hasStrongEpiMonoFactorisations_of_isLocallyPresentable
    (Discrete (ULift.{u} PUnit.{1}) ⥤ Type u)

/-- Concrete positive witness for the Adámek–Rosický Adjoint Functor Theorem on `Type u`:
`coyoneda.obj (op (ULift.{u} Bool)) : Type u ⥤ Type u` is accessible and limit-preserving, hence a
right adjoint. -/
theorem isRightAdjoint_coyoneda_ulift_bool :
    (coyoneda.obj (op (ULift.{u} Bool))).IsRightAdjoint := by
  have _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have hfin : HasCardinalLT (ULift.{u} Bool) Cardinal.aleph0.{u} := by
    rw [hasCardinalLT_aleph0_iff]
    infer_instance
  have _ : IsCardinalPresentable (ULift.{u} Bool) Cardinal.aleph0.{u} :=
    hfin.isCardinalPresentable
  have hacc : (coyoneda.obj (op (ULift.{u} Bool))).IsAccessible.{u} :=
    Functor.isAccessible_of_isCardinalAccessible _ Cardinal.aleph0.{u}
  exact (Functor.isRightAdjoint_iff_isAccessible_and_preservesLimits
    (coyoneda.obj (op (ULift.{u} Bool)))).2 ⟨hacc, ⟨inferInstance⟩⟩

/-- Concrete positive witness on `Discrete (ULift.{u} PUnit.{1}) ⥤ Type u`: the evaluation
functor at the unique object is accessible and limit-preserving, hence a right adjoint. -/
theorem isRightAdjoint_evaluation_discretePUnitFunctorType :
    ((evaluation (Discrete (ULift.{u} PUnit.{1})) (Type u)).obj
      ⟨ULift.up PUnit.unit⟩).IsRightAdjoint := by
  have _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let E : (Discrete (ULift.{u} PUnit.{1}) ⥤ Type u) ⥤ Type u :=
    (evaluation (Discrete (ULift.{u} PUnit.{1})) (Type u)).obj ⟨ULift.up PUnit.unit⟩
  have hacc : E.IsAccessible.{u} :=
    Functor.isAccessible_of_isCardinalAccessible E Cardinal.aleph0.{u}
  exact (Functor.isRightAdjoint_iff_isAccessible_and_preservesLimits E).2
    ⟨hacc, ⟨inferInstance⟩⟩

/-- Concrete negative witness on `Type u`: the constant empty functor is accessible yet fails to
preserve terminal objects, so it is not a right adjoint. -/
theorem not_isRightAdjoint_const_pempty :
    ¬ ((Functor.const (Type u)).obj PEmpty.{u + 1}).IsRightAdjoint := by
  intro hR
  have hlim :
      Nonempty (PreservesLimitsOfSize.{u, u} ((Functor.const (Type u)).obj PEmpty.{u + 1})) :=
    ((Functor.isRightAdjoint_iff_isAccessible_and_preservesLimits
      ((Functor.const (Type u)).obj PEmpty.{u + 1})).1 hR).2
  obtain ⟨hpres⟩ := hlim
  have hterm : IsTerminal (((Functor.const (Type u)).obj PEmpty.{u + 1}).obj PUnit.{u + 1}) :=
    Types.isTerminalPUnit.isTerminalObj _ PUnit.{u + 1}
  exact PEmpty.elim (hterm.from PUnit.{u + 1} PUnit.unit)

/-- Concrete nontrivial witness of a countably codirected poset with no least element: the dual
of ordinals strictly below `ω₁`. -/
theorem isCountablyCodirected_omegaOneDual :
    IsCountablyCodirected { o : Ordinal.{0} // o < Ordinal.omega 1 }ᵒᵈ := by
  refine ⟨fun s hs ↦ ?_⟩
  have _ : Countable s := hs.to_subtype
  let f : s → Ordinal := fun x ↦ (OrderDual.ofDual x.val).val
  have hsup : ⨆ x : s, f x < Ordinal.omega 1 :=
    Ordinal.iSup_lt_omega_one fun x ↦ (OrderDual.ofDual x.val).property
  have hbdd : BddAbove (Set.range f) :=
    ⟨Ordinal.omega 1, Set.forall_mem_range.2 fun x ↦ (OrderDual.ofDual x.val).property.le⟩
  refine ⟨OrderDual.toDual ⟨⨆ x : s, f x, hsup⟩, fun x hx ↦ ?_⟩
  exact OrderDual.toDual_le_toDual.2 (le_ciSup hbdd ⟨x, hx⟩)

end Witnesses

end CategoryTheory
