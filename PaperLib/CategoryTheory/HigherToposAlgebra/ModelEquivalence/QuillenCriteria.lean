module

public import PaperLib.AlgebraicTopology.ModelCategory.Basic.Constructions
public import PaperLib.AlgebraicTopology.ModelCategory.Basic.Extremal
public import PaperLib.AlgebraicTopology.ModelCategory.Basic.Saturation
public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Basic
public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Gluing
public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Separation
public import PaperLib.AlgebraicTopology.ModelCategory.QuillenAdjunction.Basic
public import PaperLib.AlgebraicTopology.ModelCategory.QuillenAdjunction.DerivedAdjunction
public import PaperLib.AlgebraicTopology.ModelCategory.QuillenAdjunction.Equivalence
public import PaperLib.CategoryTheory.RegularCategory.LiftingProperties.CellularClosure
public import PaperLib.CategoryTheory.RegularCategory.LiftingProperties.WeakFactorization
public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
public import Mathlib.AlgebraicTopology.ModelCategory.Homotopy
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# General Model-Categorical Recognition, Properness, and Quillen Adjunction Criteria

This helper module collects general model-categorical infrastructure shared across the Joyal,
Bergner, Rezk, Lurie, and Joyal–Tierney constructions:

1. `hasSmallObjectArgument_of_isLocallyPresentable`: every small morphism property in a locally
   presentable category permits the small object argument.
2. `modelCategoryOfSmallGenerators`: combinatorial model category recognition from small generating
   sets `I`, `J` and a 2-out-of-3 class `W`.
3. `weakEquivalence_of_bijective_homotopy_to_fibrant`: Yoneda detection of weak equivalences between
   cofibrant objects via right homotopy classes into fibrant targets.
4. `isLeftProper_of_all_cofibrant`: every model category in which all objects are cofibrant is left
   proper (proved cleanly via `ModelCategory.over`).
5. `isQuillen_of_preserves_cofibrations_and_fibrations_between_fibrant`: Joyal–Tierney Quillen
   adjunction criterion when all objects of the source model category are cofibrant.

## References

* Reid Barton, *A short proof of the Frobenius property for generic fibrations*,
  arXiv:2402.04227 (2024) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open PaperLib.CategoryTheory.MorphismProperty
  (hasSmallObjectArgument_of_isCardinalPresentable
    isWeakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument)

universe v u v₁ u₁ v₂ u₂

namespace HomotopicalAlgebra.ModelEquivalence

/-! ### 1. Small Object Argument in Locally Presentable Categories -/

section SmallObject

variable {C : Type u} [Category.{v} C]

/-- Every locally `v`-presentable category has all `v`-small colimits. -/
theorem hasColimitsOfSize_of_isLocallyPresentable [IsLocallyPresentable.{v} C] :
    HasColimitsOfSize.{v, v} C := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} C
  infer_instance

/-- Every small morphism property in a locally `v`-presentable category permits the small object
argument in universe `v`. -/
theorem hasSmallObjectArgument_of_isLocallyPresentable [IsLocallyPresentable.{v} C]
    (I : MorphismProperty C) [I.IsSmall.{v}] :
    HasSmallObjectArgument.{v} I := by
  classical
  have : HasColimitsOfSize.{v, v} C := hasColimitsOfSize_of_isLocallyPresentable.{v}
  let ι : Type v := Shrink.{v} I.toSet
  let e : ι ≃ I.toSet := (equivShrink I.toSet).symm
  have hpres (i : ι) : IsPresentable.{v} (e i).val.left := inferInstance
  let κObj : ι → Cardinal.{v} := fun i ↦ (hpres i).exists_cardinal.choose
  have hκReg (i : ι) : Fact (κObj i).IsRegular := (hpres i).exists_cardinal.choose_spec.choose
  have hκPres (i : ι) : IsCardinalPresentable (e i).val.left (κObj i) :=
    (hpres i).exists_cardinal.choose_spec.choose_spec
  obtain ⟨κ₀, hκ₀Reg, hκ₀⟩ :=
    HasCardinalLT.exists_regular_cardinal_forall (fun i : ι ↦ (κObj i).ord.ToType)
  let κ : Cardinal.{v} := Order.succ (max Cardinal.aleph0.{v} κ₀)
  have hκInf : Cardinal.aleph0.{v} ≤ max Cardinal.aleph0.{v} κ₀ := le_max_left _ _
  have hκIsReg : κ.IsRegular := Cardinal.isRegular_succ hκInf
  have : Fact κ.IsRegular := ⟨hκIsReg⟩
  have hκPos : 0 < κ.ord := by
    rw [Cardinal.ord_pos]
    exact lt_of_lt_of_le Cardinal.aleph0_pos (hκInf.trans (Order.le_succ _))
  let : Nonempty κ.ord.ToType := Ordinal.nonempty_toType_iff.mpr hκPos.ne'
  let : OrderBot κ.ord.ToType := WellFoundedLT.toOrderBot κ.ord.ToType
  refine hasSmallObjectArgument_of_isCardinalPresentable.{v} I κ fun {A B} f hf ↦ ?_
  let i : ι := e.symm ⟨Arrow.mk f, hf⟩
  have heq : (e i).val.left = A := by
    have : e i = ⟨Arrow.mk f, hf⟩ := e.apply_symm_apply _
    exact congrArg (fun x ↦ x.val.left) this
  have hlt : κObj i < κ₀ := by
    simpa only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord] using hκ₀ i
  have hle : κObj i ≤ κ := hlt.le.trans ((le_max_right _ _).trans (Order.le_succ _))
  have : Fact (κObj i).IsRegular := hκReg i
  have : IsCardinalPresentable (e i).val.left (κObj i) := hκPres i
  have : IsCardinalPresentable (e i).val.left κ := isCardinalPresentable_of_le (e i).val.left hle
  exact heq ▸ this

end SmallObject

/-! ### 2. Combinatorial Model Category Recognition -/

section Recognition

variable {C : Type u} [Category.{v} C]

/-- Construct a `ModelCategory C` from small generating sets `I` and `J` and a 2-out-of-3 class `W`
on a locally presentable category with finite limits. -/
@[expose, instance_reducible]
noncomputable def modelCategoryOfSmallGenerators [IsLocallyPresentable.{v} C] [HasFiniteLimits C]
    (I J W : MorphismProperty C) [I.IsSmall.{v}] [J.IsSmall.{v}] [W.HasTwoOutOfThreeProperty]
    (hI_W : I.rlp ≤ W) (hI_J : I.rlp ≤ J.rlp) (hJ_W : J.rlp.llp ≤ W)
    (hJW_I : J.rlp ⊓ W ≤ I.rlp) : ModelCategory C :=
  let _ : HasColimitsOfSize.{v, v} C := hasColimitsOfSize_of_isLocallyPresentable.{v}
  let _ : HasFiniteColimits C := hasFiniteColimits_of_hasColimitsOfSize C
  let _ : HasSmallObjectArgument.{v} I := hasSmallObjectArgument_of_isLocallyPresentable I
  let _ : HasSmallObjectArgument.{v} J := hasSmallObjectArgument_of_isLocallyPresentable J
  let hWFS_I : I.rlp.llp.IsWeakFactorizationSystem I.rlp :=
    isWeakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument.{v} I
  let hWFS_J : J.rlp.llp.IsWeakFactorizationSystem J.rlp :=
    isWeakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument.{v} J
  let hTrivFib : J.rlp ⊓ W = I.rlp :=
    le_antisymm hJW_I fun _ _ _ hf ↦ ⟨hI_J _ hf, hI_W _ hf⟩
  let hJ_le_I : J.rlp.llp ≤ I.rlp.llp := fun _ _ _ hf _ _ g hp ↦ hf g (hI_J g hp)
  let hTrivCof : I.rlp.llp ⊓ W = J.rlp.llp := by
    refine le_antisymm (fun {A B} f hf ↦ ?_) (fun {A B} f hf ↦ ⟨hJ_le_I _ hf, hJ_W _ hf⟩)
    have fac := MorphismProperty.factorizationData J.rlp.llp J.rlp f
    have hfac_i_W : W fac.i := hJ_W _ fac.hi
    have hfac_p_W : W fac.p := W.of_precomp fac.i fac.p hfac_i_W (by rw [fac.fac]; exact hf.2)
    have hfac_p_I : I.rlp fac.p := hJW_I _ ⟨fac.hp, hfac_p_W⟩
    have : HasLiftingProperty f fac.p :=
      MorphismProperty.hasLiftingProperty_of_wfs f fac.p hf.1 hfac_p_I
    have sq : CommSq fac.i f fac.p (𝟙 B) := ⟨by rw [fac.fac, Category.comp_id]⟩
    have hret : RetractArrow f fac.i :=
      { i := { left := 𝟙 A, right := sq.lift, w := by dsimp; rw [Category.id_comp, sq.fac_left] }
        r := { left := 𝟙 A, right := fac.p, w := by dsimp; rw [Category.id_comp, fac.fac] }
        retract := by
          ext
          · exact Category.id_comp (𝟙 A)
          · exact sq.fac_right }
    have : J.rlp.llp.IsStableUnderRetracts := inferInstance
    exact MorphismProperty.of_retract hret fac.hi
  @ModelCategory.mk' C _ ⟨J.rlp⟩ ⟨I.rlp.llp⟩ ⟨W⟩ _ _ ‹W.HasTwoOutOfThreeProperty›
    (by change I.rlp.llp.IsWeakFactorizationSystem (J.rlp ⊓ W); rwa [hTrivFib])
    (by change (I.rlp.llp ⊓ W).IsWeakFactorizationSystem J.rlp; rwa [hTrivCof])

lemma modelCategoryOfSmallGenerators_cofibrations [IsLocallyPresentable.{v} C] [HasFiniteLimits C]
    (I J W : MorphismProperty C) [I.IsSmall.{v}] [J.IsSmall.{v}] [W.HasTwoOutOfThreeProperty]
    (hI_W : I.rlp ≤ W) (hI_J : I.rlp ≤ J.rlp) (hJ_W : J.rlp.llp ≤ W)
    (hJW_I : J.rlp ⊓ W ≤ I.rlp) :
    @cofibrations C _
        (modelCategoryOfSmallGenerators I J W hI_W hI_J hJ_W hJW_I).categoryWithCofibrations =
      I.rlp.llp := rfl

lemma modelCategoryOfSmallGenerators_fibrations [IsLocallyPresentable.{v} C] [HasFiniteLimits C]
    (I J W : MorphismProperty C) [I.IsSmall.{v}] [J.IsSmall.{v}] [W.HasTwoOutOfThreeProperty]
    (hI_W : I.rlp ≤ W) (hI_J : I.rlp ≤ J.rlp) (hJ_W : J.rlp.llp ≤ W)
    (hJW_I : J.rlp ⊓ W ≤ I.rlp) :
    @fibrations C _
        (modelCategoryOfSmallGenerators I J W hI_W hI_J hJ_W hJW_I).categoryWithFibrations =
      J.rlp := rfl

lemma modelCategoryOfSmallGenerators_weakEquivalences [IsLocallyPresentable.{v} C]
    [HasFiniteLimits C] (I J W : MorphismProperty C) [I.IsSmall.{v}] [J.IsSmall.{v}]
    [W.HasTwoOutOfThreeProperty] (hI_W : I.rlp ≤ W) (hI_J : I.rlp ≤ J.rlp) (hJ_W : J.rlp.llp ≤ W)
    (hJW_I : J.rlp ⊓ W ≤ I.rlp) :
    @weakEquivalences C _
        (modelCategoryOfSmallGenerators I J W hI_W hI_J hJ_W hJW_I).categoryWithWeakEquivalences =
      W := rfl

lemma modelCategoryOfSmallGenerators_trivialFibrations [IsLocallyPresentable.{v} C]
    [HasFiniteLimits C] (I J W : MorphismProperty C) [I.IsSmall.{v}] [J.IsSmall.{v}]
    [W.HasTwoOutOfThreeProperty] (hI_W : I.rlp ≤ W) (hI_J : I.rlp ≤ J.rlp) (hJ_W : J.rlp.llp ≤ W)
    (hJW_I : J.rlp ⊓ W ≤ I.rlp) :
    @trivialFibrations C _
      (modelCategoryOfSmallGenerators I J W hI_W hI_J hJ_W hJW_I).categoryWithFibrations
      (modelCategoryOfSmallGenerators I J W hI_W hI_J hJ_W hJW_I).categoryWithWeakEquivalences =
      I.rlp :=
  le_antisymm hJW_I fun _ _ _ hf ↦ ⟨hI_J _ hf, hI_W _ hf⟩

end Recognition

/-! ### 3. Yoneda Detection of Weak Equivalences Between Cofibrant Objects -/

section YonedaDetection

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- A morphism `f : A ⟶ B` between cofibrant objects is a weak equivalence if, for every fibrant
object `Z`, precomposition with `f` is bijective on morphisms in the homotopy category (equivalently
on right-homotopy classes into `Z`). -/
theorem weakEquivalence_of_bijective_homotopy_to_fibrant {A B : C} [IsCofibrant A] [IsCofibrant B]
    (f : A ⟶ B)
    (hsurj : ∀ (Z : C) [IsFibrant Z] (g : A ⟶ Z), ∃ h : B ⟶ Z, RightHomotopyRel (f ≫ h) g)
    (hinj : ∀ (Z : C) [IsFibrant Z] (h₀ h₁ : B ⟶ Z),
      RightHomotopyRel (f ≫ h₀) (f ≫ h₁) → RightHomotopyRel h₀ h₁) :
    WeakEquivalence f := by
  let L := (weakEquivalences C).Q
  rw [← isIso_map_iff_weakEquivalence L f]
  have hbij_fib (Z : C) [IsFibrant Z] :
      Function.Bijective (fun (ψ : L.obj B ⟶ L.obj Z) ↦ L.map f ≫ ψ) := by
    constructor
    · intro ψ₀ ψ₁ hψ
      obtain ⟨h₀, rfl⟩ := map_surjective_of_isLocalization L B Z ψ₀
      obtain ⟨h₁, rfl⟩ := map_surjective_of_isLocalization L B Z ψ₁
      dsimp only at hψ
      rw [← L.map_comp, ← L.map_comp] at hψ
      have hrel : RightHomotopyRel (f ≫ h₀) (f ≫ h₁) :=
        (RightHomotopyRel.iff_map_eq L A Z).mpr hψ
      exact (RightHomotopyRel.iff_map_eq L B Z).mp (hinj Z h₀ h₁ hrel)
    · intro φ
      obtain ⟨g, rfl⟩ := map_surjective_of_isLocalization L A Z φ
      obtain ⟨h, hrel⟩ := hsurj Z g
      refine ⟨L.map h, ?_⟩
      dsimp only
      rw [← L.map_comp]
      exact (RightHomotopyRel.iff_map_eq L A Z).mp hrel
  have hbij (Y : (weakEquivalences C).Localization) :
      Function.Bijective (fun (ψ : L.obj B ⟶ Y) ↦ L.map f ≫ ψ) := by
    obtain ⟨W, ⟨eW⟩⟩ := Localization.essSurj L (weakEquivalences C) |>.mem_essImage Y
    let fac := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C)
      (terminal.from W)
    have : IsFibrant fac.Z := by
      rw [isFibrant_iff_of_isTerminal fac.p terminalIsTerminal]
      exact (fibration_iff _).mpr fac.hp
    have : WeakEquivalence fac.i := (weakEquivalence_iff _).mpr fac.hi.2
    have : IsIso (L.map fac.i) :=
      Localization.inverts L (weakEquivalences C) fac.i (mem_weakEquivalences fac.i)
    let e : L.obj fac.Z ≅ Y := (asIso (L.map fac.i)).symm ≪≫ eW
    have hcomp : (fun (ψ : L.obj B ⟶ Y) ↦ L.map f ≫ ψ) =
        (fun χ ↦ χ ≫ e.hom) ∘ (fun (ψ : L.obj B ⟶ L.obj fac.Z) ↦ L.map f ≫ ψ) ∘
          (fun ψ ↦ ψ ≫ e.inv) := by
      funext ψ
      simp [Category.assoc]
    rw [hcomp]
    refine (Equiv.bijective ⟨(· ≫ e.hom), (· ≫ e.inv), fun _ ↦ by simp, fun _ ↦ by simp⟩).comp ?_
    exact (hbij_fib fac.Z).comp
      (Equiv.bijective ⟨(· ≫ e.inv), (· ≫ e.hom), fun _ ↦ by simp, fun _ ↦ by simp⟩)
  obtain ⟨g, hg⟩ := (hbij (L.obj A)).2 (𝟙 (L.obj A))
  dsimp only at hg
  have hg' : L.map f ≫ (g ≫ L.map f) = L.map f ≫ 𝟙 (L.obj B) := by
    rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]
  exact ⟨⟨g, hg, (hbij (L.obj B)).1 hg'⟩⟩

end YonedaDetection

/-! ### 4. Left Properness When All Objects Are Cofibrant -/

section AllCofibrant

variable {C : Type u} [Category.{v} C] [ModelCategory C]

private lemma exists_pushout_desc_homotopic (hAll : ∀ X : C, IsCofibrant X)
    {A B X B' Z : C} {i : A ⟶ B} {f : A ⟶ X} {f' : B ⟶ B'} {i' : X ⟶ B'}
    (hpo : IsPushout i f f' i') [Cofibration i] [WeakEquivalence f] [IsFibrant Z] (g : B ⟶ Z) :
    ∃ k : B' ⟶ Z, RightHomotopyRel (f' ≫ k) g := by
  have : IsCofibrant A := hAll A
  have : IsCofibrant X := hAll X
  obtain ⟨h₀_cls, hh₀⟩ := (RightHomotopyClass.precomp_bijective_of_weakEquivalence Z f).2
    (RightHomotopyClass.mk (i ≫ g))
  obtain ⟨h₀, rfl⟩ := h₀_cls.mk_surjective
  dsimp only at hh₀
  rw [RightHomotopyClass.precomp_mk, RightHomotopyClass.mk_eq_mk_iff] at hh₀
  obtain ⟨P, _⟩ := PathObject.exists_very_good Z
  have hrel : RightHomotopyRel (i ≫ g) (f ≫ h₀) := hh₀.symm
  let H : P.RightHomotopy (i ≫ g) (f ≫ h₀) := hrel.rightHomotopy P
  have : Fibration P.p₀ := inferInstance
  have : WeakEquivalence P.p₀ := inferInstance
  have sq : CommSq H.h i P.p₀ g := ⟨H.h₀⟩
  let H' : B ⟶ P.P := sq.lift
  let g₁ : B ⟶ Z := H' ≫ P.p₁
  have hcomm : i ≫ g₁ = f ≫ h₀ := by
    change i ≫ H' ≫ P.p₁ = f ≫ h₀
    rw [← Category.assoc, sq.fac_left, H.h₁]
  let k : B' ⟶ Z := hpo.desc g₁ h₀ hcomm
  refine ⟨k, (RightHomotopyRel.symm ⟨P, ⟨{ h := H', h₀ := sq.fac_right, h₁ := ?_ }⟩⟩)⟩
  rw [hpo.inl_desc]

private lemma isPushout_over {C : Type u} [Category.{v} C] {S : C}
    {A B X B' : Over S} {i : A ⟶ B} {f : A ⟶ X} {f' : B ⟶ B'} {i' : X ⟶ B'}
    (hpo : IsPushout i.left f.left f'.left i'.left) (hw : i ≫ f' = f ≫ i') :
    IsPushout i f f' i' := by
  refine IsPushout.of_isColimit (c := PushoutCocone.mk f' i' hw)
    (PushoutCocone.IsColimit.mk hw
      (fun s ↦ Over.homMk
        (hpo.desc s.inl.left s.inr.left
          (by simpa only [Over.comp_left] using congrArg CommaMorphism.left s.condition))
        (hpo.hom_ext
          (by rw [← Category.assoc, hpo.inl_desc, Over.w s.inl, Over.w f'])
          (by rw [← Category.assoc, hpo.inr_desc, Over.w s.inr, Over.w i'])))
      (fun s ↦ by
        ext
        simp only [Over.comp_left, Over.homMk_left, hpo.inl_desc])
      (fun s ↦ by
        ext
        simp only [Over.comp_left, Over.homMk_left, hpo.inr_desc])
      (fun s m hm₁ hm₂ ↦ by
        ext
        refine hpo.hom_ext ?_ ?_
        · simp only [Over.homMk_left, hpo.inl_desc]
          simpa only [Over.comp_left] using congrArg CommaMorphism.left hm₁
        · simp only [Over.homMk_left, hpo.inr_desc]
          simpa only [Over.comp_left] using congrArg CommaMorphism.left hm₂))

/-- Every model category in which all objects are cofibrant is left proper. -/
theorem isLeftProper_of_all_cofibrant (hAll : ∀ X : C, IsCofibrant X) : IsLeftProper C := by
  rw [isLeftProper_iff]
  intro A B X B' i f f' i' hi hf hpo
  have : IsCofibrant B := hAll B
  have : IsCofibrant B' := hAll B'
  refine weakEquivalence_of_bijective_homotopy_to_fibrant f'
    (fun Z _ g ↦ exists_pushout_desc_homotopic hAll hpo g) fun Z _ k₀ k₁ hrel ↦ ?_
  obtain ⟨P, _⟩ := PathObject.exists_very_good Z
  let H_B : P.RightHomotopy (f' ≫ k₀) (f' ≫ k₁) := hrel.rightHomotopy P
  let S := Z ⨯ Z
  have hAllOver : ∀ W : Over S, IsCofibrant W := fun W ↦ by
    rw [isCofibrant_over_iff]
    exact hAll W.left
  let objA : Over S := Over.mk (prod.lift (i ≫ f' ≫ k₀) (i ≫ f' ≫ k₁))
  let objB : Over S := Over.mk (prod.lift (f' ≫ k₀) (f' ≫ k₁))
  let objX : Over S := Over.mk (prod.lift (i' ≫ k₀) (i' ≫ k₁))
  let objB' : Over S := Over.mk (prod.lift k₀ k₁)
  let objP : Over S := Over.mk P.p
  have : IsFibrant objP := by
    rw [isFibrant_over_iff]
    change Fibration P.p
    infer_instance
  let iO : objA ⟶ objB := Over.homMk i (by ext <;> simp [objA, objB])
  let fO : objA ⟶ objX := Over.homMk f (by
    ext <;> simp [objA, objX, ← Category.assoc, hpo.w])
  let f'O : objB ⟶ objB' := Over.homMk f' (by ext <;> simp [objB, objB'])
  let i'O : objX ⟶ objB' := Over.homMk i' (by ext <;> simp [objX, objB'])
  let gO : objB ⟶ objP := Over.homMk H_B.h (by
    ext
    · simp only [objP, objB, CategoryTheory.Over.mk_hom, Category.assoc, P.p_fst, H_B.h₀,
        prod.lift_fst]
    · simp only [objP, objB, CategoryTheory.Over.mk_hom, Category.assoc, P.p_snd, H_B.h₁,
        prod.lift_snd])
  have hwO : iO ≫ f'O = fO ≫ i'O := by
    ext
    exact hpo.w
  have hpoO : IsPushout iO fO f'O i'O := isPushout_over hpo hwO
  have : Cofibration iO := by
    simp only [cofibration_iff, cofibrations_over_def, MorphismProperty.over_iff]
    exact (cofibration_iff _).mp hi
  have : WeakEquivalence fO := by
    simp only [weakEquivalence_iff, weakEquivalences_over_def, MorphismProperty.over_iff]
    exact (weakEquivalence_iff _).mp hf
  obtain ⟨kO, _⟩ := exists_pushout_desc_homotopic hAllOver hpoO gO
  refine ⟨P, ⟨{ h := kO.left, h₀ := ?_, h₁ := ?_ }⟩⟩
  · have := congrArg (· ≫ prod.fst) kO.w
    simpa [objP, objB', Category.assoc, P.p_fst] using this
  · have := congrArg (· ≫ prod.snd) kO.w
    simpa [objP, objB', Category.assoc, P.p_snd] using this

end AllCofibrant

/-! ### 5. Joyal–Tierney Quillen Adjunction Criterion -/

section QuillenCriterion

variable {C : Type u₁} [Category.{v₁} C] [ModelCategory C]
variable {D : Type u₂} [Category.{v₂} D] [ModelCategory D]

/-- **Joyal–Tierney Quillen Adjunction Criterion**: if every object of `C` is cofibrant, `L`
preserves cofibrations, and `R` preserves fibrant objects and fibrations between fibrant objects,
then `adj : L ⊣ R` is a Quillen adjunction. -/
theorem isQuillen_of_preserves_cofibrations_and_fibrations_between_fibrant
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (hAllCof : ∀ X : C, IsCofibrant X)
    (hCof : ∀ ⦃A B : C⦄ (i : A ⟶ B), Cofibration i → Cofibration (L.map i))
    (hFibObj : ∀ Z : D, IsFibrant Z → IsFibrant (R.obj Z))
    (hFib : ∀ ⦃X Y : D⦄ (p : X ⟶ Y),
      IsFibrant X → IsFibrant Y → Fibration p → Fibration (R.map p)) :
    adj.IsQuillen := by
  have : L.IsLeftAdjoint := adj.isLeftAdjoint
  rw [adj.isQuillen_iff, Functor.isLeftQuillen_iff]
  refine ⟨fun {A B} i hi ↦ hCof i hi, fun {A B} j hj hjW ↦ ?_⟩
  have hL_cofObj (X : C) : IsCofibrant (L.obj X) := by
    have : IsCofibrant X := hAllCof X
    have : Cofibration (initial.to X) := (isCofibrant_iff X).mp ‹_›
    have hLinit : IsInitial (L.obj (⊥_ C)) :=
      IsInitial.ofUniqueHom
        (fun Y ↦ (adj.homEquiv (⊥_ C) Y).symm (initial.to (R.obj Y)))
        (fun Y m ↦ by
          apply (adj.homEquiv (⊥_ C) Y).injective
          rw [Equiv.apply_symm_apply]
          exact initial.hom_ext _ _)
    rw [isCofibrant_iff_of_isInitial (L.map (initial.to X)) hLinit]
    exact hCof (initial.to X) ‹_›
  have : IsCofibrant (L.obj A) := hL_cofObj A
  have : IsCofibrant (L.obj B) := hL_cofObj B
  refine weakEquivalence_of_bijective_homotopy_to_fibrant (L.map j) ?_ ?_
  · intro Z _ g
    have : IsFibrant (R.obj Z) := hFibObj Z ‹_›
    have sq : CommSq (adj.homEquiv A Z g) j (terminal.from (R.obj Z)) (terminal.from B) :=
      ⟨terminal.hom_ext _ _⟩
    refine ⟨(adj.homEquiv B Z).symm sq.lift, ?_⟩
    have hfac : L.map j ≫ (adj.homEquiv B Z).symm sq.lift = g := by
      rw [← adj.homEquiv_naturality_left_symm, sq.fac_left, Equiv.symm_apply_apply]
    rw [hfac]
    exact RightHomotopyRel.refl g
  · intro Z _ h₀ h₁ hrel
    obtain ⟨P, _⟩ := PathObject.exists_very_good Z
    let H : P.RightHomotopy (L.map j ≫ h₀) (L.map j ≫ h₁) := hrel.rightHomotopy P
    have hZZ_fib : IsFibrant (Z ⨯ Z) := by
      have htrm : IsPullback (prod.fst : Z ⨯ Z ⟶ Z) (prod.snd : Z ⨯ Z ⟶ Z)
          (terminal.from Z) (terminal.from Z) :=
        IsPullback.of_isLimit
          (c := PullbackCone.mk prod.fst prod.snd (terminal.hom_ext _ _))
          (PullbackCone.IsLimit.mk (terminal.hom_ext _ _) (fun s ↦ prod.lift s.fst s.snd)
            (fun _ ↦ prod.lift_fst _ _) (fun _ ↦ prod.lift_snd _ _)
            (fun _ _ h₁ h₂ ↦ prod.hom_ext (by rw [prod.lift_fst]; exact h₁)
              (by rw [prod.lift_snd]; exact h₂)))
      have : Fibration (prod.fst : Z ⨯ Z ⟶ Z) :=
        (fibration_iff _).mpr (MorphismProperty.of_isPullback htrm.flip (mem_fibrations _))
      exact isFibrant_of_fibration (prod.fst : Z ⨯ Z ⟶ Z)
    have hP_fib : IsFibrant P.P := isFibrant_of_fibration P.p
    have hRp_fib : Fibration (R.map P.p) := hFib P.p hP_fib hZZ_fib inferInstance
    have hw : adj.homEquiv A P.P H.h ≫ R.map P.p =
        j ≫ adj.homEquiv B (Z ⨯ Z) (prod.lift h₀ h₁) := by
      rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left]
      congr 1
      ext
      · simp [Category.assoc, P.p_fst, H.h₀]
      · simp [Category.assoc, P.p_snd, H.h₁]
    have sq : CommSq (adj.homEquiv A P.P H.h) j (R.map P.p)
        (adj.homEquiv B (Z ⨯ Z) (prod.lift h₀ h₁)) := ⟨hw⟩
    let k : L.obj B ⟶ P.P := (adj.homEquiv B P.P).symm sq.lift
    have hk : k ≫ P.p = prod.lift h₀ h₁ := by
      rw [← adj.homEquiv_naturality_right_symm, sq.fac_right, Equiv.symm_apply_apply]
    refine ⟨P, ⟨{ h := k, h₀ := ?_, h₁ := ?_ }⟩⟩
    · have := congrArg (· ≫ prod.fst) hk
      simpa [Category.assoc, P.p_fst] using this
    · have := congrArg (· ≫ prod.snd) hk
      simpa [Category.assoc, P.p_snd] using this

end QuillenCriterion

end HomotopicalAlgebra.ModelEquivalence
