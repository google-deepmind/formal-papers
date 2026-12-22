module

public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.OplaxTwoTrans
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.LaxGray

/-!
# The Oplax Gray-Category of Small $2$-Categories

Formalizes the canonical `Sesquicategory`, `BoxCategory`, and `OplaxGrayCategory` instances on
`CategoryTheory.TwoCat` (re-exporting `TwoFunctor`, `OplaxTwoTrans`, and `TwoModification`),
where `(OplaxGrayCategory.interchange α β).app A = β.nat (α.app A)` definitionally (`rfl`),
together with an explicit universe-polymorphic separation witness proving that
`TwoCat.{u}` is neither a `PseudoGrayCategory` nor a `StrictThreeCategory`.

## Main declarations

- `CategoryTheory.TwoCat.instSesquicategoryTwoCat`, `CategoryTheory.TwoCat.instBoxCategoryTwoCat`,
  `CategoryTheory.TwoCat.instOplaxGrayCategoryTwoCat`.
- `CategoryTheory.TwoCat.whiskerLeft_twoCat_app`, `CategoryTheory.TwoCat.whiskerRight_twoCat_app`,
  `CategoryTheory.TwoCat.hComp₃_twoCat_app`, `CategoryTheory.TwoCat.whiskerLeft₃_twoCat_app`,
  `CategoryTheory.TwoCat.whiskerRight₃_twoCat_app`, `CategoryTheory.TwoCat.interchange_twoCat_app`.
- `CategoryTheory.TwoCat.not_isIso_interchange_twoCat`,
  `CategoryTheory.TwoCat.not_pseudoGrayCategory_twoCat`,
  `CategoryTheory.TwoCat.not_strictThreeCategory_twoCat`.

## References

* Edward Morehouse, *$2$-Categories from a Gray Perspective*, arXiv:2203.08783 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open scoped Sesquicategory TwoCategory BoxCategory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

/-! ## Canonical Sesquicategory, BoxCategory, and OplaxGrayCategory on TwoCat -/

namespace TwoCat

private lemma eq_of_heq_hom {C : Type u₁} [Category.{v₁} C] {X₁ X₂ Y₁ Y₂ : C}
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (h : HEq f g) :
    f = eqToHom hX ≫ g ≫ eqToHom hY.symm := by
  subst hX; subst hY; simp [eq_of_heq h]

private lemma eqToHom_conj_ext {C : Type u₁} [TwoCategory.{w₁, v₁} C]
    {D : Type u₂} [TwoCategory.{w₂, v₂} D] {F₁ F₂ F₃ F₄ : TwoFunctor C D}
    {β : OplaxTwoTrans F₁ F₄} (h₁ : F₁ = F₂) (α : OplaxTwoTrans F₂ F₃) (h₂ : F₃ = F₄)
    (happ : ∀ A : C, HEq (β.app A) (α.app A))
    (hnat : ∀ {A B : C} (f : A ⟶ B), HEq (β.nat f) (α.nat f)) :
    β = eqToHom h₁ ≫ α ≫ eqToHom h₂ := by
  subst h₁; subst h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact OplaxTwoTrans.ext (fun A => eq_of_heq (happ A)) (fun {A B} f =>
    eq_of_heq_hom (congrArg (F₁.map f ≫ ·) (eq_of_heq (happ B)))
      (congrArg (· ≫ F₃.map f) (eq_of_heq (happ A))) (hnat f))

/-- Canonical `Sesquicategory` instance on `TwoCat.{u}` with strict $2$-functors as $1$-cells
and oplax $2$-natural transformations as $2$-cells. -/
noncomputable instance instSesquicategoryTwoCat : Sesquicategory.{u, u} TwoCat.{u} where
  toCategory := instCategoryTwoCat
  homCategory _ _ := instCategoryTwoFunctor
  whiskerLeft F _ _ β := OplaxTwoTrans.whiskerLeft F β
  whiskerRight α H := OplaxTwoTrans.whiskerRight α H
  whiskerLeft_id := by
    intro _ _ _ F G
    refine OplaxTwoTrans.ext (fun _ => rfl) (fun {A B} f => ?_)
    have h : (OplaxTwoTrans.id G).nat (F.map f) =
        eqToHom (rfl : G.map (F.map f) ≫ 𝟙 (G.obj (F.obj B)) = _) ≫
          eqToHom ((Category.comp_id (G.map (F.map f))).trans
            (Category.id_comp (G.map (F.map f))).symm) ≫
          eqToHom (rfl : 𝟙 (G.obj (F.obj A)) ≫ G.map (F.map f) = _) := by
      rw [OplaxTwoTrans.id_nat_apply]
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    exact h
  whiskerLeft_comp := by intros; rfl
  id_whiskerRight := by
    intro _ _ _ F H
    refine OplaxTwoTrans.ext (fun A => H.map_id (F.obj A)) (fun {A B} f => ?_)
    have h :
        eqToHom (H.map_comp (F.map f) (𝟙 (F.obj B))).symm ≫
            H.map₂ ((OplaxTwoTrans.id F).nat f) ≫
            eqToHom (H.map_comp (𝟙 (F.obj A)) (F.map f)) =
          eqToHom (by rw [H.map_id]) ≫
            eqToHom ((Category.comp_id (H.map (F.map f))).trans
              (Category.id_comp (H.map (F.map f))).symm) ≫
            eqToHom (by rw [H.map_id]) := by
      rw [OplaxTwoTrans.id_nat_apply]
      simp [H.map₂_eqToHom, eqToHom_trans]
    exact h
  comp_whiskerRight := by
    intro _ _ _ F F' F'' α β H
    refine OplaxTwoTrans.ext (fun A => H.map_comp (α.app A) (β.app A)) (fun {A B} f => ?_)
    exact OplaxTwoTrans.map₂_vcomp_nat α β H f
  id_whiskerLeft := @fun _ _ _ _ α => by
    exact eqToHom_conj_ext _ α _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  whiskerRight_id := @fun A B F F' α => by
    exact eqToHom_conj_ext _ α _ (fun _ => HEq.rfl) (fun {X Y} f => by
      have h : eqToHom (rfl : F.map f ≫ α.app Y = F.map f ≫ α.app Y).symm ≫
          α.nat f ≫ eqToHom (rfl : α.app X ≫ F'.map f = α.app X ≫ F'.map f) = α.nat f := by
        simp
      exact heq_of_eq h)
  comp_whiskerLeft := @fun _ _ _ _ _ _ _ _ γ => by
    exact eqToHom_conj_ext _ _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  whiskerRight_comp := @fun _ _ _ _ F F' α G H => by
    exact eqToHom_conj_ext _ _ _ (fun _ => HEq.rfl) (fun {X Y} f => by
      have h :
          eqToHom (by rw [G.map_comp, H.map_comp] :
              H.map (G.map (F.map f ≫ α.app Y)) = _).symm ≫
            H.map₂ (G.map₂ (α.nat f)) ≫
            eqToHom (by rw [G.map_comp, H.map_comp] :
              H.map (G.map (α.app X ≫ F'.map f)) = _) =
          eqToHom (H.map_comp (G.map (F.map f)) (G.map (α.app Y))).symm ≫
            H.map₂ (eqToHom (G.map_comp (F.map f) (α.app Y)).symm ≫ G.map₂ (α.nat f) ≫
              eqToHom (G.map_comp (α.app X) (F'.map f))) ≫
            eqToHom (H.map_comp (G.map (α.app X)) (G.map (F'.map f))) := by
        simp [H.map₂_comp, H.map₂_eqToHom, eqToHom_trans_assoc, eqToHom_trans]
      exact heq_of_eq h)
  whisker_assoc := @fun _ _ _ _ _ _ _ _ _ => by
    exact eqToHom_conj_ext _ _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)

@[simp] lemma whiskerLeft_twoCat_app {C D E : TwoCat.{u}} (F : C ⟶ D) {G G' : D ⟶ E}
    (β : G ⟶ G') (A : C) : (F ◁₂ β).app A = β.app (F.obj A) := rfl

@[simp] lemma whiskerRight_twoCat_app {C D E : TwoCat.{u}} {F F' : C ⟶ D}
    (α : F ⟶ F') (H : D ⟶ E) (A : C) : (α ▷₂ H).app A = H.map (α.app A) := rfl

private lemma heq_of_eq_conj {C : Type u₁} [Category.{v₁} C] {X₁ X₂ Y₁ Y₂ : C}
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} {hX : X₁ = X₂} {hY : Y₂ = Y₁}
    (h : f = eqToHom hX ≫ g ≫ eqToHom hY) : HEq f g := by
  subst hX; subst hY; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact heq_of_eq h

private lemma heq_of_eq_conj_rfl {C : Type u₁} [Category.{v₁} C] {X₁ X₁' X₂ Y₁ Y₁' Y₂ : C}
    {f : X₁ ⟶ Y₁} {f' : X₁' ⟶ Y₁'} {g : X₂ ⟶ Y₂} {hX : X₁' = X₂} {hY : Y₂ = Y₁'}
    (h : f' = eqToHom hX ≫ g ≫ eqToHom hY) (hf : HEq f f' := by exact HEq.rfl) :
    HEq f g :=
  hf.trans (heq_of_eq_conj (hX := hX) (hY := hY) h)

private lemma mod_eqToHom_conj_ext {C : Type u₁} [TwoCategory.{w₁, v₁} C]
    {D : Type u₂} [TwoCategory.{w₂, v₂} D] {F G : TwoFunctor C D}
    {α₁ α₂ α₃ α₄ : OplaxTwoTrans F G} {Δ : α₁ ⟶ α₄}
    (h₁ : α₁ = α₂) (Γ : α₂ ⟶ α₃) (h₂ : α₃ = α₄)
    (happ : ∀ A : C, HEq (Δ.app A) (Γ.app A)) :
    Δ = eqToHom h₁ ≫ Γ ≫ eqToHom h₂ := by
  subst h₁; subst h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact TwoModification.hom_ext (fun A => eq_of_heq (happ A))

private lemma mod_comp2_conj_ext {C : Type u₁} [TwoCategory.{w₁, v₁} C]
    {D : Type u₂} [TwoCategory.{w₂, v₂} D] {F G : TwoFunctor C D}
    {α₁ α₂ α₃ α₄ α₅ α₆ : OplaxTwoTrans F G} {Δ : α₁ ⟶ α₆}
    (h₁ : α₁ = α₂) (Γ₁ : α₂ ⟶ α₃) (h₂ : α₃ = α₄) (Γ₂ : α₄ ⟶ α₅) (h₃ : α₅ = α₆)
    (happ : ∀ A : C, ∃ (p₁ : α₁.app A = α₂.app A) (p₂ : α₃.app A = α₄.app A)
      (p₃ : α₅.app A = α₆.app A),
      Δ.app A = eqToHom p₁ ≫ Γ₁.app A ≫ eqToHom p₂ ≫ Γ₂.app A ≫ eqToHom p₃) :
    Δ = eqToHom h₁ ≫ Γ₁ ≫ eqToHom h₂ ≫ Γ₂ ≫ eqToHom h₃ := by
  subst h₁; subst h₂; subst h₃
  refine TwoModification.hom_ext (fun A => ?_)
  rcases happ A with ⟨p₁, p₂, p₃, hA⟩
  simpa using hA

private lemma mod_hComp₃_id_eqToHom {C : Type u₁} [TwoCategory.{w₁, v₁} C]
    {D : Type u₂} [TwoCategory.{w₂, v₂} D] {F₁ F₃ : TwoFunctor C D}
    {α β : OplaxTwoTrans F₁ F₃} (Γ : α ⟶ β)
    (p₁ : OplaxTwoTrans F₁ F₁) (hp₁ : p₁ = 𝟙 F₁)
    (p₃ : OplaxTwoTrans F₃ F₃) (hp₃ : p₃ = 𝟙 F₃)
    (h₁ : p₁.vcomp (α.vcomp p₃) = α)
    (h₂ : β = p₁.vcomp (β.vcomp p₃)) :
    TwoModification.hComp₃ (TwoModification.id p₁)
      (TwoModification.hComp₃ Γ (TwoModification.id p₃)) =
      eqToHom h₁ ≫ Γ ≫ eqToHom h₂ := by
  subst hp₁; subst hp₃
  refine mod_eqToHom_conj_ext _ Γ _ (fun A => ?_)
  have hf :
      𝟙 (𝟙 (F₁.obj A)) ·₂ (Γ.app A ·₂ 𝟙 (𝟙 (F₃.obj A))) =
        eqToHom (by rw [Category.comp_id, Category.id_comp]) ≫
          Γ.app A ≫
          eqToHom (by rw [Category.comp_id, Category.id_comp]) := by
    rw [TwoCategory.hComp₂_id_left, TwoCategory.hComp₂_id_right]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact heq_of_eq_conj_rfl hf

private lemma mod_whisker_conj_ext {C : Type u₁} [TwoCategory.{w₁, v₁} C]
    {D : Type u₂} [TwoCategory.{w₂, v₂} D] {F₁ F₂ F₃ F₄ : TwoFunctor C D}
    {δ₁ δ₂ : OplaxTwoTrans F₁ F₄} (Δ : δ₁ ⟶ δ₂)
    (e₁ : F₁ = F₂) {α β : OplaxTwoTrans F₂ F₃} (Γ : α ⟶ β) (e₂ : F₃ = F₄)
    (h₁ : δ₁ = eqToHom e₁ ≫ α ≫ eqToHom e₂)
    (h₂ : eqToHom e₁ ≫ β ≫ eqToHom e₂ = δ₂)
    (happ : ∀ A : C, HEq (Δ.app A) (Γ.app A)) :
    Δ = eqToHom h₁ ≫ (TwoModification.hComp₃ (TwoModification.id (eqToHom e₁ : OplaxTwoTrans F₁ F₂))
      (TwoModification.hComp₃ Γ (TwoModification.id (eqToHom e₂ : OplaxTwoTrans F₃ F₄)))) ≫
      eqToHom h₂ := by
  subst e₁; subst e₂
  have hp₁ : (eqToHom (rfl : F₁ = F₁) : OplaxTwoTrans F₁ F₁).vcomp
      (α.vcomp (eqToHom (rfl : F₃ = F₃))) = α := by
    change eqToHom (rfl : F₁ = F₁) ≫ α ≫ eqToHom (rfl : F₃ = F₃) = α; simp
  have hp₂ : β = (eqToHom (rfl : F₁ = F₁) : OplaxTwoTrans F₁ F₁).vcomp
      (β.vcomp (eqToHom (rfl : F₃ = F₃))) := by
    change β = eqToHom (rfl : F₁ = F₁) ≫ β ≫ eqToHom (rfl : F₃ = F₃); simp
  have hmid := mod_hComp₃_id_eqToHom Γ _ (eqToHom_refl F₁ rfl) _ (eqToHom_refl F₃ rfl) hp₁ hp₂
  rw [hmid, Category.assoc (eqToHom hp₁) (Γ ≫ eqToHom hp₂) (eqToHom h₂),
    ← Category.assoc (eqToHom h₁) (eqToHom hp₁), eqToHom_trans,
    Category.assoc Γ (eqToHom hp₂) (eqToHom h₂), eqToHom_trans]
  exact mod_eqToHom_conj_ext _ Γ _ happ

/-- Canonical `BoxCategory` instance on `TwoCat.{u}` with `TwoModification` as $3$-cells. -/
noncomputable instance instBoxCategoryTwoCat : BoxCategory.{u, u, u} TwoCat.{u} where
  toSesquicategory := instSesquicategoryTwoCat
  cellHomCategory f f' := @TwoModification.instCategoryOplaxTwoTrans _ _ _ _ f f'
  hComp₃ Γ Δ := TwoModification.hComp₃ Γ Δ
  whiskerLeft₃ := @fun _ _ _ F _ _ _ _ Φ => TwoModification.whiskerLeft F Φ
  whiskerRight₃ Γ H := TwoModification.whiskerRight Γ H
  hComp₃_id := @fun _ _ _ _ _ α β => by
    apply TwoModification.hom_ext; intro A
    change (𝟙 (α.app A) ·₂ 𝟙 (β.app A)) = 𝟙 (α.app A ≫ β.app A)
    simp [TwoCategory.hComp₂_def]
  hComp₃_id_left := by
    intro _ _ _ _ _ _ Γ
    exact mod_eqToHom_conj_ext _ Γ _
      (fun A => heq_of_eq_conj_rfl (TwoCategory.hComp₂_id_left (Γ.app A)))
  hComp₃_id_right := by
    intro _ _ _ _ _ _ Γ
    exact mod_eqToHom_conj_ext _ Γ _
      (fun A => heq_of_eq_conj_rfl (TwoCategory.hComp₂_id_right (Γ.app A)))
  hComp₃_assoc := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ Γ Δ Λ
    exact mod_eqToHom_conj_ext _ (TwoModification.hComp₃ Γ (TwoModification.hComp₃ Δ Λ)) _
      (fun A => heq_of_eq_conj_rfl (TwoCategory.hComp₂_assoc (Γ.app A) (Δ.app A) (Λ.app A)))
  middle_four_exchange₃ := by
    intros; apply TwoModification.hom_ext; intro A; exact TwoCategory.middle_four_exchange _ _ _ _
  id_whiskerRight₃ := @fun _ _ _ _ _ α H =>
    TwoModification.hom_ext (fun A => H.map₂_id (α.app A))
  whiskerLeft₃_id := @fun _ _ _ _ _ _ β => TwoModification.hom_ext (fun _ => rfl)
  comp_whiskerRight₃ := @fun _ _ _ _ _ _ _ _ Γ Γ' H =>
    TwoModification.hom_ext (fun A => H.map₂_comp (Γ.app A) (Γ'.app A))
  whiskerLeft₃_comp := @fun _ _ _ _ _ _ _ _ _ Φ Φ' => TwoModification.hom_ext (fun _ => rfl)
  whiskerRight₃_hComp₃ := by
    intro _ _ _ _ _ _ _ _ _ _ Γ Δ H
    exact mod_eqToHom_conj_ext _
      (TwoModification.hComp₃ (TwoModification.whiskerRight Γ H) (TwoModification.whiskerRight Δ H))
      _ (fun A => heq_of_eq_conj_rfl (H.map_hComp₂ (Γ.app A) (Δ.app A)))
  whiskerLeft₃_hComp₃ := by
    intro _ _ _ F _ _ _ _ _ _ _ Φ Ψ
    exact mod_eqToHom_conj_ext _
      (TwoModification.hComp₃ (TwoModification.whiskerLeft F Φ) (TwoModification.whiskerLeft F Ψ))
      _ (fun _ => HEq.rfl)
  whiskerRight₃_id := by
    intro _ _ _ _ _ _ Γ; exact mod_whisker_conj_ext _ _ Γ _ _ _ (fun _ => HEq.rfl)
  id_whiskerLeft₃ := by
    intro _ _ _ _ _ _ Γ; exact mod_whisker_conj_ext _ _ Γ _ _ _ (fun _ => HEq.rfl)
  whiskerRight₃_comp := by
    intro _ _ _ _ _ _ _ _ Γ g h
    exact mod_whisker_conj_ext _ _
      (TwoModification.whiskerRight (TwoModification.whiskerRight Γ g) h) _ _ _ (fun _ => HEq.rfl)
  comp_whiskerLeft₃ := by
    intro _ _ _ _ _ _ _ _ _ _ Γ
    exact mod_whisker_conj_ext _ _ (TwoModification.whiskerLeft _ (TwoModification.whiskerLeft _ Γ))
      _ _ _ (fun _ => HEq.rfl)
  whisker_assoc₃ := by
    intro _ _ _ _ f _ _ _ _ Φ h
    exact mod_whisker_conj_ext _ _
      (TwoModification.whiskerLeft f (TwoModification.whiskerRight Φ h)) _ _ _ (fun _ => HEq.rfl)

@[simp] lemma hComp₃_twoCat_app {C D : TwoCat.{u}} {F G H : C ⟶ D}
    {α α' : F ⟶ G} {β β' : G ⟶ H} (Γ : α ⟶ α') (Δ : β ⟶ β') (A : C) :
    (Γ ·₃ Δ).app A = Γ.app A ·₂ Δ.app A := rfl

@[simp] lemma whiskerLeft₃_twoCat_app {C D E : TwoCat.{u}} (F : C ⟶ D) {G G' : D ⟶ E}
    {β β' : G ⟶ G'} (Φ : β ⟶ β') (A : C) : (F ◁₃ Φ).app A = Φ.app (F.obj A) := rfl

@[simp] lemma whiskerRight₃_twoCat_app {C D E : TwoCat.{u}} {F F' : C ⟶ D}
    {α α' : F ⟶ F'} (Γ : α ⟶ α') (H : D ⟶ E) (A : C) :
    (Γ ▷₃ H).app A = H.map₂ (Γ.app A) := rfl

/-- Canonical `OplaxGrayCategory` instance on `TwoCat.{u}`, whose interchangers satisfy
`(OplaxGrayCategory.interchange α β).app A = β.nat (α.app A)` definitionally (`rfl`). -/
noncomputable instance instOplaxGrayCategoryTwoCat : OplaxGrayCategory.{u, u, u} TwoCat.{u} where
  toBoxCategory := instBoxCategoryTwoCat
  interchange α β := OplaxTwoTrans.interchange α β
  interchange_id_left := by
    intro _ _ _ F g g' β
    exact mod_eqToHom_conj_ext _ (𝟙 _) _ (fun A => by
      have h : β.nat (𝟙 (F.obj A)) =
          eqToHom (by rw [g.map_id, Category.id_comp]) ≫
            𝟙 (β.app (F.obj A)) ≫
            eqToHom (by rw [g'.map_id, Category.comp_id]) := by
        rw [β.nat_id (F.obj A)]; simp
      exact heq_of_eq_conj_rfl h)
  interchange_id_right := by
    intro _ _ _ _ _ α G
    exact mod_eqToHom_conj_ext _ (𝟙 _) _ (fun A => by
      have h : (OplaxTwoTrans.id G).nat (α.app A) =
          eqToHom (Category.comp_id (G.map (α.app A))) ≫
            𝟙 (G.map (α.app A)) ≫
            eqToHom (Category.id_comp (G.map (α.app A))).symm := by
        rw [OplaxTwoTrans.id_nat_apply]; simp
      exact heq_of_eq_conj_rfl h)
  interchange_comp_left := by
    intro _ _ _ _ _ f'' g g' α α' β
    exact mod_comp2_conj_ext _ _ _ _ _ (fun A => ⟨_, _, _, by
      have h0 : β.nat (α.app A ≫ α'.app A) =
          eqToHom (by rw [g.map_comp, Category.assoc] :
              g.map (α.app A ≫ α'.app A) ≫ β.app (f''.obj A) = _) ≫
            (𝟙 (g.map (α.app A)) ·₂ β.nat (α'.app A)) ≫
            eqToHom (Category.assoc (g.map (α.app A)) _ (g'.map (α'.app A))).symm ≫
            (β.nat (α.app A) ·₂ 𝟙 (g'.map (α'.app A))) ≫
            eqToHom (by rw [Category.assoc, g'.map_comp] :
              _ = β.app _ ≫ g'.map (α.app A ≫ α'.app A)) := by
        rw [TwoCategory.id_hComp₂, TwoCategory.hComp₂_id, β.nat_comp (α.app A) (α'.app A)]
      exact h0⟩)
  interchange_comp_right := by
    intro _ _ _ f f' g _ _ α β β'
    exact mod_comp2_conj_ext _ _ _ _ _ (fun A => ⟨_, _, _, by
      have h0 : (β.vcomp β').nat (α.app A) =
          eqToHom (Category.assoc (g.map (α.app A)) (β.app (f'.obj A)) _).symm ≫
            (β.nat (α.app A) ·₂ 𝟙 (β'.app (f'.obj A))) ≫
            eqToHom (Category.assoc (β.app (f.obj A)) _ (β'.app (f'.obj A))) ≫
            (𝟙 (β.app (f.obj A)) ·₂ β'.nat (α.app A)) ≫
            eqToHom (Category.assoc (β.app (f.obj A)) (β'.app (f.obj A)) _).symm := by
        rw [TwoCategory.hComp₂_id, TwoCategory.id_hComp₂]; rfl
      exact h0⟩)
  interchange_whiskerLeft := by
    intro _ _ _ _ f _ _ _ _ β γ
    exact mod_whisker_conj_ext _ _ (TwoModification.whiskerLeft f (OplaxTwoTrans.interchange β γ))
      _ _ _ (fun _ => HEq.rfl)
  interchange_whiskerRight := by
    intro _ _ _ _ _ _ _ _ α β h
    exact mod_whisker_conj_ext _ _ (TwoModification.whiskerRight (OplaxTwoTrans.interchange α β) h)
      _ _ _ (fun A => heq_of_eq_conj_rfl (rfl : (OplaxTwoTrans.whiskerRight β h).nat (α.app A) = _))
  interchange_medial := by
    intro _ _ _ _ _ _ α g _ _ γ
    exact mod_whisker_conj_ext _ _ (OplaxTwoTrans.interchange α (OplaxTwoTrans.whiskerLeft g γ))
      _ _ _ (fun _ => HEq.rfl)
  interchange_natural_left := by
    intro _ _ _ f f' g g' _ _ Γ β; apply TwoModification.hom_ext; intro x
    change (g.map₂ (Γ.app x) ·₂ 𝟙 (β.app (f'.obj x))) ≫ β.nat _ =
      β.nat _ ≫ (𝟙 (β.app (f.obj x)) ·₂ g'.map₂ (Γ.app x))
    rw [TwoCategory.hComp₂_id, TwoCategory.id_hComp₂]
    exact β.nat_naturality (Γ.app x)
  interchange_natural_right := by
    intro _ _ _ f f' g g' α _ _ Δ; apply TwoModification.hom_ext; intro x
    change (𝟙 (g.map (α.app x)) ·₂ Δ.app (f'.obj x)) ≫ _ =
      _ ≫ (Δ.app (f.obj x) ·₂ 𝟙 (g'.map (α.app x)))
    rw [TwoCategory.id_hComp₂, TwoCategory.hComp₂_id]
    exact Δ.nat (α.app x)

@[simp] lemma interchange_twoCat_app {C D E : TwoCat.{u}} {F F' : C ⟶ D} {G G' : D ⟶ E}
    (α : F ⟶ F') (β : G ⟶ G') (A : C) :
    (OplaxGrayCategory.interchange α β).app A = β.nat (α.app A) := rfl

section SeparationWitness

/-- $0$-cell carrier for the locally discrete walking-arrow $2$-category `walkArrowTwoCat`. -/
structure WalkArrow : Type u where
  /-- Underlying boolean index (`false` = source, `true` = target). -/
  toBool : ULift.{u} Bool

/-- $0$-cell carrier for the walking-$2$-cell $2$-category `walkCellTwoCat`. -/
structure WalkCell : Type u where
  /-- Underlying boolean index (`false` = source, `true` = target). -/
  toBool : ULift.{u} Bool

/-- $1$-cell inductive index for the locally discrete walking-arrow $2$-category
`walkArrowTwoCat`. -/
inductive WalkArrowHom0 : Bool → Bool → Type
  | id (b : Bool) : WalkArrowHom0 b b
  | step : WalkArrowHom0 false true

/-- Diagrammatic $1$-cell composition for `WalkArrowHom0`. -/
def walkArrowComp :
    {a b c : Bool} → WalkArrowHom0 a b → WalkArrowHom0 b c → WalkArrowHom0 a c
  | _, _, _, .id _, g => g
  | _, _, _, .step, .id true => .step

lemma walkArrowComp_id_left :
    ∀ {a b : Bool} (f : WalkArrowHom0 a b), walkArrowComp (.id a) f = f
  | _, _, .id _ => rfl
  | _, _, .step => rfl

lemma walkArrowComp_id_right :
    ∀ {a b : Bool} (f : WalkArrowHom0 a b), walkArrowComp f (.id b) = f
  | _, _, .id _ => rfl
  | _, _, .step => rfl

lemma walkArrowComp_assoc :
    ∀ {a b c d : Bool} (f : WalkArrowHom0 a b) (g : WalkArrowHom0 b c) (h : WalkArrowHom0 c d),
      walkArrowComp (walkArrowComp f g) h = walkArrowComp f (walkArrowComp g h)
  | _, _, _, _, .id _, _, _ => rfl
  | _, _, _, _, .step, .id true, .id true => rfl

/-- Canonical `TwoCategory` structure on `WalkArrow.{u}` representing the locally discrete
walking-arrow $2$-category `𝟐`. -/
@[instance_reducible]
instance instTwoCategoryWalkArrow : TwoCategory.{u, u} WalkArrow.{u} where
  Hom a b := ULift.{u} (WalkArrowHom0 a.toBool.down b.toBool.down)
  id a := ⟨.id a.toBool.down⟩
  comp f g := ⟨walkArrowComp f.down g.down⟩
  id_comp f := congrArg ULift.up (walkArrowComp_id_left f.down)
  comp_id f := congrArg ULift.up (walkArrowComp_id_right f.down)
  assoc f g h := congrArg ULift.up (walkArrowComp_assoc f.down g.down h.down)
  homCategory _ _ :=
    { Hom := fun f g => ULift.{u} (PLift (f = g))
      id := fun _ => ⟨⟨rfl⟩⟩
      comp := fun η₁ η₂ => ⟨⟨η₁.down.down.trans η₂.down.down⟩⟩ }
  whiskerLeft := @fun _ _ _ f _ _ β =>
    ⟨⟨congrArg (fun x => ULift.up (walkArrowComp f.down x)) (congrArg ULift.down β.down.down)⟩⟩
  whiskerRight := @fun _ _ _ _ _ α g =>
    ⟨⟨congrArg (fun x => ULift.up (walkArrowComp x g.down)) (congrArg ULift.down α.down.down)⟩⟩
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  id_whiskerLeft := by intros; rfl
  whiskerRight_id := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; rfl

/-- The locally discrete walking-arrow $2$-category `𝟐` in `TwoCat.{u}`. -/
def walkArrowTwoCat : TwoCat.{u} :=
  TwoCat.of WalkArrow.{u}

/-- $1$-cell inductive index for the walking-$2$-cell $2$-category `walkCellTwoCat`. -/
inductive WalkCell1 : Bool → Bool → Type
  | id (b : Bool) : WalkCell1 b b
  | p : WalkCell1 false true
  | q : WalkCell1 false true

/-- Diagrammatic $1$-cell composition for `WalkCell1`. -/
def walkCellComp : {a b c : Bool} → WalkCell1 a b → WalkCell1 b c → WalkCell1 a c
  | _, _, _, .id _, g => g
  | _, _, _, .p, .id true => .p
  | _, _, _, .q, .id true => .q

lemma walkCellComp_id_left :
    ∀ {a b : Bool} (f : WalkCell1 a b), walkCellComp (.id a) f = f
  | _, _, .id _ => rfl
  | _, _, .p => rfl
  | _, _, .q => rfl

lemma walkCellComp_id_right :
    ∀ {a b : Bool} (f : WalkCell1 a b), walkCellComp f (.id b) = f
  | _, _, .id _ => rfl
  | _, _, .p => rfl
  | _, _, .q => rfl

lemma walkCellComp_assoc :
    ∀ {a b c d : Bool} (f : WalkCell1 a b) (g : WalkCell1 b c) (h : WalkCell1 c d),
      walkCellComp (walkCellComp f g) h = walkCellComp f (walkCellComp g h)
  | _, _, _, _, .id _, _, _ => rfl
  | _, _, _, _, .p, .id true, .id true => rfl
  | _, _, _, _, .q, .id true, .id true => rfl

/-- $2$-cell inductive index for `walkCellTwoCat`: identities plus a single arrow
`theta : p ⇒ q`. -/
inductive WalkCell2 : ∀ {a b : Bool}, WalkCell1 a b → WalkCell1 a b → Type
  | id {a b : Bool} (f : WalkCell1 a b) : WalkCell2 f f
  | theta : WalkCell2 .p .q

/-- Vertical $2$-cell composition in `WalkCell2`. -/
def walkCell2Comp :
    ∀ {a b : Bool} {f g h : WalkCell1 a b}, WalkCell2 f g → WalkCell2 g h → WalkCell2 f h
  | _, _, _, _, _, .id _, η => η
  | _, _, _, _, _, .theta, .id _ => .theta

lemma walkCell2_subsingleton :
    ∀ {a b : Bool} {f g : WalkCell1 a b} (x y : WalkCell2 f g), x = y
  | _, _, _, _, .id _, .id _ => rfl
  | _, _, _, _, .theta, .theta => rfl

/-- Left $1$-cell whiskering on `WalkCell2`. -/
def walkCellWhiskerLeft :
    ∀ {a b c : Bool} (f : WalkCell1 a b) {g g' : WalkCell1 b c},
      WalkCell2 g g' → WalkCell2 (walkCellComp f g) (walkCellComp f g')
  | _, _, _, .id _, _, _, η => η
  | _, _, _, .p, _, _, .id _ => .id _
  | _, _, _, .q, _, _, .id _ => .id _

/-- Right $1$-cell whiskering on `WalkCell2`. -/
def walkCellWhiskerRight :
    ∀ {a b c : Bool} {f f' : WalkCell1 a b},
      WalkCell2 f f' → (g : WalkCell1 b c) →
      WalkCell2 (walkCellComp f g) (walkCellComp f' g)
  | _, _, _, _, _, .id _, _g => .id _
  | _, _, _, _, _, .theta, .id true => .theta

/-- Canonical `TwoCategory` structure on `WalkCell.{u}` representing the walking-$2$-cell
$2$-category `C₂` with a unique non-identity $2$-cell `θ : p ⇒ q` and no $2$-cell `q ⇒ p`. -/
@[instance_reducible]
instance instTwoCategoryWalkCell : TwoCategory.{u, u} WalkCell.{u} where
  Hom a b := ULift.{u} (WalkCell1 a.toBool.down b.toBool.down)
  id a := ⟨.id a.toBool.down⟩
  comp f g := ⟨walkCellComp f.down g.down⟩
  id_comp f := congrArg ULift.up (walkCellComp_id_left f.down)
  comp_id f := congrArg ULift.up (walkCellComp_id_right f.down)
  assoc f g h := congrArg ULift.up (walkCellComp_assoc f.down g.down h.down)
  homCategory _ _ :=
    { Hom := fun f g => ULift.{u} (WalkCell2 f.down g.down)
      id := fun f => ⟨.id f.down⟩
      comp := fun η₁ η₂ => ⟨walkCell2Comp η₁.down η₂.down⟩
      id_comp := by
        intro _ _ _; exact congrArg ULift.up (walkCell2_subsingleton _ _)
      comp_id := by
        intro _ _ _; exact congrArg ULift.up (walkCell2_subsingleton _ _)
      assoc := by
        intro _ _ _ _ _ _ _; exact congrArg ULift.up (walkCell2_subsingleton _ _) }
  whiskerLeft := @fun _ _ _ f _ _ η => ⟨walkCellWhiskerLeft f.down η.down⟩
  whiskerRight := @fun _ _ _ _ _ η g => ⟨walkCellWhiskerRight η.down g.down⟩
  whiskerLeft_id := by
    intro _ _ _ _ _; exact congrArg ULift.up (walkCell2_subsingleton _ _)
  whiskerLeft_comp := by
    intro _ _ _ _ _ _ _ _ _; exact congrArg ULift.up (walkCell2_subsingleton _ _)
  id_whiskerRight := by
    intro _ _ _ _ _; exact congrArg ULift.up (walkCell2_subsingleton _ _)
  comp_whiskerRight := by
    intro _ _ _ _ _ _ _ _ _; exact congrArg ULift.up (walkCell2_subsingleton _ _)
  id_whiskerLeft := by
    intro _ _ _ _ _; exact congrArg ULift.up (walkCell2_subsingleton _ _)
  whiskerRight_id := by
    intro _ _ _ _ _; exact congrArg ULift.up (walkCell2_subsingleton _ _)
  comp_whiskerLeft := by
    intro _ _ _ _ _ _ _ _ _; exact congrArg ULift.up (walkCell2_subsingleton _ _)
  whiskerRight_comp := by
    intro _ _ _ _ _ _ _ _ _; exact congrArg ULift.up (walkCell2_subsingleton _ _)
  whisker_assoc := by
    intro _ _ _ _ _ _ _ _ _; exact congrArg ULift.up (walkCell2_subsingleton _ _)
  whisker_exchange := by
    intro _ _ _ _ _ _ _ _ _; exact congrArg ULift.up (walkCell2_subsingleton _ _)

/-- The walking-$2$-cell $2$-category `C₂` in `TwoCat.{u}`. -/
def walkCellTwoCat : TwoCat.{u} :=
  TwoCat.of WalkCell.{u}

section
attribute [local instance] terminalTwoCategory

/-- Strict $2$-functor `𝟏 ⟶ 𝟐` picking `false`. -/
def sepF : terminal.{u} ⟶ walkArrowTwoCat.{u} :=
  @TwoFunctor.mk (ULift.{u} PUnit.{1}) terminalTwoCategory.{u}
    WalkArrow.{u} instTwoCategoryWalkArrow.{u}
    (fun _ => ⟨⟨false⟩⟩)
    (fun _ => ⟨.id false⟩)
    (fun _ => ⟨⟨rfl⟩⟩)
    (fun _ => rfl) (fun _ _ => rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

/-- Strict $2$-functor `𝟏 ⟶ 𝟐` picking `true`. -/
def sepF' : terminal.{u} ⟶ walkArrowTwoCat.{u} :=
  @TwoFunctor.mk (ULift.{u} PUnit.{1}) terminalTwoCategory.{u}
    WalkArrow.{u} instTwoCategoryWalkArrow.{u}
    (fun _ => ⟨⟨true⟩⟩)
    (fun _ => ⟨.id true⟩)
    (fun _ => ⟨⟨rfl⟩⟩)
    (fun _ => rfl) (fun _ _ => rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

/-- Oplax $2$-natural transformation `sepF ⟶ sepF'` picking `step : false ⟶ true`. -/
def sepAlpha : (sepF.{u}) ⟶ (sepF'.{u}) :=
  @OplaxTwoTrans.mk (ULift.{u} PUnit.{1}) terminalTwoCategory.{u}
    WalkArrow.{u} instTwoCategoryWalkArrow.{u} sepF sepF'
    (fun _ => ⟨.step⟩)
    (fun _ => ⟨⟨rfl⟩⟩)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

end

/-- $1$-cell assignment of `sepG : 𝟐 ⟶ C₂` sending `step ↦ p`. -/
def sepGMap : {a b : Bool} → WalkArrowHom0 a b → WalkCell1 a b
  | _, _, .id b => .id b
  | _, _, .step => .p

/-- $1$-cell assignment of `sepG' : 𝟐 ⟶ C₂` sending `step ↦ q`. -/
def sepG'Map : {a b : Bool} → WalkArrowHom0 a b → WalkCell1 a b
  | _, _, .id b => .id b
  | _, _, .step => .q

lemma sepGMap_comp :
    ∀ {a b c : Bool} (f : WalkArrowHom0 a b) (g : WalkArrowHom0 b c),
      sepGMap (walkArrowComp f g) = walkCellComp (sepGMap f) (sepGMap g)
  | _, _, _, .id _, _ => rfl
  | _, _, _, .step, .id true => rfl

lemma sepG'Map_comp :
    ∀ {a b c : Bool} (f : WalkArrowHom0 a b) (g : WalkArrowHom0 b c),
      sepG'Map (walkArrowComp f g) = walkCellComp (sepG'Map f) (sepG'Map g)
  | _, _, _, .id _, _ => rfl
  | _, _, _, .step, .id true => rfl

/-- Strict $2$-functor `𝟐 ⟶ C₂` sending `step ↦ p`. -/
def sepG : walkArrowTwoCat.{u} ⟶ walkCellTwoCat.{u} :=
  @TwoFunctor.mk WalkArrow.{u} instTwoCategoryWalkArrow.{u}
    WalkCell.{u} instTwoCategoryWalkCell.{u}
    (fun b => ⟨b.toBool⟩)
    (fun f => ⟨sepGMap f.down⟩)
    (fun η => ⟨by cases η.down.down; exact .id _⟩)
    (fun _ => rfl)
    (fun f g => congrArg ULift.up (sepGMap_comp f.down g.down))
    (by intros; exact congrArg ULift.up (walkCell2_subsingleton _ _))
    (by intros; exact congrArg ULift.up (walkCell2_subsingleton _ _))
    (by intros; exact congrArg ULift.up (walkCell2_subsingleton _ _))
    (by intros; exact congrArg ULift.up (walkCell2_subsingleton _ _))

/-- Strict $2$-functor `𝟐 ⟶ C₂` sending `step ↦ q`. -/
def sepG' : walkArrowTwoCat.{u} ⟶ walkCellTwoCat.{u} :=
  @TwoFunctor.mk WalkArrow.{u} instTwoCategoryWalkArrow.{u}
    WalkCell.{u} instTwoCategoryWalkCell.{u}
    (fun b => ⟨b.toBool⟩)
    (fun f => ⟨sepG'Map f.down⟩)
    (fun η => ⟨by cases η.down.down; exact .id _⟩)
    (fun _ => rfl)
    (fun f g => congrArg ULift.up (sepG'Map_comp f.down g.down))
    (by intros; exact congrArg ULift.up (walkCell2_subsingleton _ _))
    (by intros; exact congrArg ULift.up (walkCell2_subsingleton _ _))
    (by intros; exact congrArg ULift.up (walkCell2_subsingleton _ _))
    (by intros; exact congrArg ULift.up (walkCell2_subsingleton _ _))

/-- Naturality $2$-cell component of `sepBeta : sepG ⟶ sepG'`. -/
def sepBetaNat0 :
    {a b : Bool} → (f : WalkArrowHom0 a b) →
      WalkCell2 (walkCellComp (sepGMap f) (.id b)) (walkCellComp (.id a) (sepG'Map f))
  | _, _, .id b => .id (.id b)
  | _, _, .step => .theta

/-- Oplax $2$-natural transformation `sepG ⟶ sepG'` with arrow component `θ : p ⇒ q` at `step`. -/
def sepBeta : (sepG.{u}) ⟶ (sepG'.{u}) :=
  @OplaxTwoTrans.mk WalkArrow.{u} instTwoCategoryWalkArrow.{u}
    WalkCell.{u} instTwoCategoryWalkCell.{u} sepG sepG'
    (fun b => ⟨.id b.toBool.down⟩)
    (fun f => ⟨sepBetaNat0 f.down⟩)
    (by intros; exact congrArg ULift.up (walkCell2_subsingleton _ _))
    (by intros; exact congrArg ULift.up (walkCell2_subsingleton _ _))
    (by intros; exact congrArg ULift.up (walkCell2_subsingleton _ _))

/-- In `TwoCat.{u}`, the two horizontal whiskering orders of `sepAlpha` and `sepBeta` disagree on
`0`-cell components (`p ≠ q`). -/
theorem not_strict_whisker_exchange_twoCat :
    ((sepAlpha.{u} ▷₂ sepG.{u}) ≫ (sepF'.{u} ◁₂ sepBeta.{u})) ≠
      ((sepF.{u} ◁₂ sepBeta.{u}) ≫ (sepAlpha.{u} ▷₂ sepG'.{u})) := by
  intro h
  have happ := congrArg (fun γ : (sepF.comp sepG) ⟶ (sepF'.comp sepG') =>
    (γ.app ⟨⟨⟩⟩).down) h
  change WalkCell1.p = WalkCell1.q at happ
  cases happ

/-- In `TwoCat.{u}`, the oplax interchanger `OplaxGrayCategory.interchange sepAlpha sepBeta`
has component `θ : p ⇒ q` with no reverse $2$-cell `q ⇒ p`, hence is not vertically invertible. -/
theorem not_isIso_interchange_twoCat :
    ¬ IsIso (OplaxGrayCategory.interchange (sepAlpha.{u}) (sepBeta.{u})) := by
  intro h
  let chi := OplaxGrayCategory.interchange (sepAlpha.{u}) (sepBeta.{u})
  have hinv := @inv _ (@TwoModification.instCategoryOplaxTwoTrans _ _ _ _ _ _) _ _ chi h
  have hq : WalkCell2 .q .p := (hinv.app ⟨⟨⟩⟩).down
  exact nomatch hq

/-- `TwoCat.{u}` equipped with `instOplaxGrayCategoryTwoCat` is not a `PseudoGrayCategory`. -/
theorem not_pseudoGrayCategory_twoCat :
    ¬ ∃ (h : PseudoGrayCategory.{u, u, u} TwoCat.{u}),
      h.toOplaxGrayCategory = instOplaxGrayCategoryTwoCat.{u} := by
  rintro ⟨h, hh⟩
  have hIso := @PseudoGrayCategory.isIso_interchange TwoCat.{u} h
  let P : OplaxGrayCategory.{u, u, u} TwoCat.{u} → Prop := fun o =>
    ∃ (_ : o = instOplaxGrayCategoryTwoCat.{u}),
      ∀ {A B D : TwoCat.{u}}
        {f f' : @Quiver.Hom TwoCat.{u}
          (@CategoryStruct.toQuiver TwoCat.{u}
            (@Category.toCategoryStruct TwoCat.{u} o.toCategory)) A B}
        {g g' : @Quiver.Hom TwoCat.{u}
          (@CategoryStruct.toQuiver TwoCat.{u}
            (@Category.toCategoryStruct TwoCat.{u} o.toCategory)) B D}
        (α : @Quiver.Hom _
          (@CategoryStruct.toQuiver _
            (@Category.toCategoryStruct _
              (@Sesquicategory.homCategory TwoCat.{u} o.toSesquicategory A B))) f f')
        (β : @Quiver.Hom _
          (@CategoryStruct.toQuiver _
            (@Category.toCategoryStruct _
              (@Sesquicategory.homCategory TwoCat.{u} o.toSesquicategory B D))) g g'),
        @IsIso _ (@BoxCategory.cellHomCategory _ o.toBoxCategory A D
          (@CategoryStruct.comp TwoCat.{u}
            (@Category.toCategoryStruct TwoCat.{u} o.toCategory) A B D f g)
          (@CategoryStruct.comp TwoCat.{u}
            (@Category.toCategoryStruct TwoCat.{u} o.toCategory) A B D f' g'))
          (@CategoryStruct.comp _
            (@Category.toCategoryStruct _
              (@Sesquicategory.homCategory TwoCat.{u} o.toSesquicategory A D)) _ _ _
            (@Sesquicategory.whiskerRight TwoCat.{u} o.toSesquicategory A B D f f' α g)
            (@Sesquicategory.whiskerLeft TwoCat.{u} o.toSesquicategory A B D f' g g' β))
          (@CategoryStruct.comp _
            (@Category.toCategoryStruct _
              (@Sesquicategory.homCategory TwoCat.{u} o.toSesquicategory A D)) _ _ _
            (@Sesquicategory.whiskerLeft TwoCat.{u} o.toSesquicategory A B D f g g' β)
            (@Sesquicategory.whiskerRight TwoCat.{u} o.toSesquicategory A B D f f' α g'))
          (@OplaxGrayCategory.interchange TwoCat.{u} o A B D f f' g g' α β)
  have hP : P h.toOplaxGrayCategory := ⟨hh, @hIso⟩
  rw [hh] at hP
  rcases hP with ⟨-, hIso'⟩
  exact not_isIso_interchange_twoCat (@hIso' _ _ _ _ _ _ _ (sepAlpha.{u}) (sepBeta.{u}))

/-- `TwoCat.{u}` equipped with `instOplaxGrayCategoryTwoCat` is not a `StrictThreeCategory`. -/
theorem not_strictThreeCategory_twoCat :
    ¬ ∃ (h : StrictThreeCategory.{u, u, u} TwoCat.{u}),
      h.toOplaxGrayCategory = instOplaxGrayCategoryTwoCat.{u} := by
  rintro ⟨h, hh⟩
  exact not_pseudoGrayCategory_twoCat ⟨@StrictThreeCategory.toPseudoGrayCategory _ h, hh⟩

end SeparationWitness

end TwoCat

end CategoryTheory
