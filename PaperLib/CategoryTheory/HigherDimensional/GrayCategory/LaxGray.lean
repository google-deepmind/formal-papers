module

public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.OplaxGray

/-!
# Lax, Pseudo, and Strict Gray-Categories

Formalizes lax Gray-categories (`CategoryTheory.LaxGrayCategory`), pseudo Gray-categories
(`CategoryTheory.PseudoGrayCategory`), strict $3$-categories
(`CategoryTheory.StrictThreeCategory`), and a concrete three-object Heisenberg-type oplax
Gray-category (`CategoryTheory.OplaxGrayCategory.NonStrictGray`) whose interchanger $3$-cells are
non-invertible, separating oplax Gray-categories from pseudo Gray-categories and strict
$3$-categories under standard Lean axioms.

## Main declarations

- `CategoryTheory.LaxGrayCategory`, `CategoryTheory.LaxGrayCategory.laxInterchange`.
- `CategoryTheory.PseudoGrayCategory`, `CategoryTheory.PseudoGrayCategory.toLaxGrayCategory`.
- `CategoryTheory.StrictThreeCategory`, `CategoryTheory.StrictThreeCategory.toTwoCategory`,
  `CategoryTheory.StrictThreeCategory.ofTwoCategory`,
  `CategoryTheory.StrictThreeCategory.toPseudoGrayCategory`.
- `CategoryTheory.OplaxGrayCategory.NonStrictGray`,
  `CategoryTheory.OplaxGrayCategory.NonStrictGray.not_isIso_interchange_nonStrictGray`,
  `CategoryTheory.OplaxGrayCategory.NonStrictGray.not_pseudoGrayCategory_nonStrictGray`,
  `CategoryTheory.OplaxGrayCategory.NonStrictGray.not_strictThreeCategory_nonStrictGray`.

## References

* Edward Morehouse, *$2$-Categories from a Gray Perspective*, arXiv:2203.08783 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open scoped Sesquicategory BoxCategory

universe w₃ w₂ v u

/-- A **lax Gray-category** is a box-category equipped with lax interchanger $3$-cells oriented
opposite to those of an oplax Gray-category:
`laxInterchange α β : (f ◁₂ β) ≫ (α ▷₂ g') ⟶ (α ▷₂ g) ≫ (f' ◁₂ β)`. -/
class LaxGrayCategory (C : Type u) extends BoxCategory.{w₃, w₂, v} C where
  /-- Lax interchanger $3$-cell
  `χ⁻¹_{α, β} : (f ◁₂ β) ≫ (α ▷₂ g') ⟶ (α ▷₂ g) ≫ (f' ◁₂ β)`. -/
  laxInterchange {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D}
    (α : f ⟶ f') (β : g ⟶ g') :
    (f ◁₂ β) ≫ (α ▷₂ g') ⟶ (α ▷₂ g) ≫ (f' ◁₂ β)
  /-- Left unit law for lax interchangers. -/
  laxInterchange_id_left :
    ∀ {A B D : C} (f : A ⟶ B) {g g' : B ⟶ D} (β : g ⟶ g'),
      laxInterchange (𝟙 f) β =
        eqToHom (by rw [Sesquicategory.id_whiskerRight, Category.comp_id]) ≫
          𝟙 (f ◁₂ β) ≫
          eqToHom (by rw [Sesquicategory.id_whiskerRight, Category.id_comp]) := by cat_disch
  /-- Right unit law for lax interchangers. -/
  laxInterchange_id_right :
    ∀ {A B D : C} {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D),
      laxInterchange α (𝟙 g) =
        eqToHom (by rw [Sesquicategory.whiskerLeft_id, Category.id_comp]) ≫
          𝟙 (α ▷₂ g) ≫
          eqToHom (by rw [Sesquicategory.whiskerLeft_id, Category.comp_id]) := by cat_disch
  /-- Lax interchanger on a vertical composite in the first index. -/
  laxInterchange_comp_left :
    ∀ {A B D : C} {f f' f'' : A ⟶ B} {g g' : B ⟶ D}
      (α : f ⟶ f') (α' : f' ⟶ f'') (β : g ⟶ g'),
      laxInterchange (α ≫ α') β =
        eqToHom (by rw [Sesquicategory.comp_whiskerRight, Category.assoc]) ≫
          (BoxCategory.hComp₃ (laxInterchange α β) (𝟙 (α' ▷₂ g'))) ≫
          eqToHom (by simp only [Category.assoc]) ≫
          (BoxCategory.hComp₃ (𝟙 (α ▷₂ g)) (laxInterchange α' β)) ≫
          eqToHom (by rw [Sesquicategory.comp_whiskerRight, Category.assoc]) := by cat_disch
  /-- Lax interchanger on a vertical composite in the second index. -/
  laxInterchange_comp_right :
    ∀ {A B D : C} {f f' : A ⟶ B} {g g' g'' : B ⟶ D}
      (α : f ⟶ f') (β : g ⟶ g') (β' : g' ⟶ g''),
      laxInterchange α (β ≫ β') =
        eqToHom (by rw [Sesquicategory.whiskerLeft_comp, Category.assoc]) ≫
          (BoxCategory.hComp₃ (𝟙 (f ◁₂ β)) (laxInterchange α β')) ≫
          eqToHom (by simp only [Category.assoc]) ≫
          (BoxCategory.hComp₃ (laxInterchange α β) (𝟙 (f' ◁₂ β'))) ≫
          eqToHom (by rw [Sesquicategory.whiskerLeft_comp, Category.assoc]) := by cat_disch
  /-- Left extremal whiskering law for lax interchangers. -/
  laxInterchange_whiskerLeft :
    ∀ {A B D E : C} (f : A ⟶ B) {g g' : B ⟶ D} {h h' : D ⟶ E}
      (β : g ⟶ g') (γ : h ⟶ h'),
      laxInterchange (f ◁₂ β) γ =
        eqToHom (eqToHom_whiskerLeft₂_interchange_tgt f β γ).symm ≫
          ((𝟙 (eqToHom (Category.assoc f g h))) ·₃
            ((f ◁₃ laxInterchange β γ) ·₃
              (𝟙 (eqToHom (Category.assoc f g' h').symm)))) ≫
          eqToHom (eqToHom_whiskerLeft₂_interchange_src f β γ).symm := by
    cat_disch
  /-- Right extremal whiskering law for lax interchangers. -/
  laxInterchange_whiskerRight :
    ∀ {A B D E : C} {f f' : A ⟶ B} {g g' : B ⟶ D}
      (α : f ⟶ f') (β : g ⟶ g') (h : D ⟶ E),
      laxInterchange α (β ▷₂ h) =
        eqToHom (eqToHom_whiskerRight₂_interchange_tgt α β h).symm ≫
          ((𝟙 (eqToHom (Category.assoc f g h).symm)) ·₃
            (((laxInterchange α β) ▷₃ h) ·₃
              (𝟙 (eqToHom (Category.assoc f' g' h))))) ≫
          eqToHom (eqToHom_whiskerRight₂_interchange_src α β h).symm := by
    cat_disch
  /-- Medial whiskering law for lax interchangers. -/
  laxInterchange_medial :
    ∀ {A B D E : C} {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D) {h h' : D ⟶ E}
      (γ : h ⟶ h'),
      laxInterchange (α ▷₂ g) γ =
        eqToHom (eqToHom_whiskerLeft₂_right α g γ).symm ≫
          ((𝟙 (eqToHom (Category.assoc f g h))) ·₃
            ((laxInterchange α (g ◁₂ γ)) ·₃
              (𝟙 (eqToHom (Category.assoc f' g h').symm)))) ≫
          eqToHom (eqToHom_whiskerRight₂_left α g γ).symm := by
    cat_disch
  /-- Naturality of lax interchangers in the first index. -/
  laxInterchange_natural_left :
    ∀ {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D} {α α' : f ⟶ f'}
      (Γ : α ⟶ α') (β : g ⟶ g'),
      ((𝟙 (f ◁₂ β)) ·₃ (Γ ▷₃ g')) ≫ laxInterchange α' β =
        laxInterchange α β ≫ ((Γ ▷₃ g) ·₃ (𝟙 (f' ◁₂ β))) := by cat_disch
  /-- Naturality of lax interchangers in the second index. -/
  laxInterchange_natural_right :
    ∀ {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D} (α : f ⟶ f')
      {β β' : g ⟶ g'} (Δ : β ⟶ β'),
      ((f ◁₃ Δ) ·₃ (𝟙 (α ▷₂ g'))) ≫ laxInterchange α β' =
        laxInterchange α β ≫ ((𝟙 (α ▷₂ g)) ·₃ (f' ◁₃ Δ)) := by cat_disch

/-- A **pseudo Gray-category** is an oplax Gray-category in which every interchanger $3$-cell is
invertible (vertical isomorphism), making it simultaneously an oplax and a lax Gray-category. -/
class PseudoGrayCategory (C : Type u) extends OplaxGrayCategory.{w₃, w₂, v} C where
  /-- Every interchanger $3$-cell in a pseudo Gray-category is vertically invertible. -/
  isIso_interchange :
    ∀ {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D} (α : f ⟶ f') (β : g ⟶ g'),
      IsIso (OplaxGrayCategory.interchange α β)

attribute [instance] PseudoGrayCategory.isIso_interchange

namespace PseudoGrayCategory

private lemma laxInterchange_comp_left_aux {C : Type u} [PseudoGrayCategory.{w₃, w₂, v} C]
    {A B D : C} {f f' f'' : A ⟶ B} {g g' : B ⟶ D}
    (α : f ⟶ f') (α' : f' ⟶ f'') (β : g ⟶ g') :
    inv (OplaxGrayCategory.interchange (α ≫ α') β) =
      eqToHom (by rw [Sesquicategory.comp_whiskerRight, Category.assoc]) ≫
        (inv (OplaxGrayCategory.interchange α β) ·₃ 𝟙 (α' ▷₂ g')) ≫
        eqToHom (by simp only [Category.assoc]) ≫
        (𝟙 (α ▷₂ g) ·₃ inv (OplaxGrayCategory.interchange α' β)) ≫
        eqToHom (by rw [Sesquicategory.comp_whiskerRight, Category.assoc]) := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [OplaxGrayCategory.interchange_comp_left]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (OplaxGrayCategory.interchange α β ·₃ 𝟙 (α' ▷₂ g'))]
  rw [← BoxCategory.middle_four_exchange₃, IsIso.hom_inv_id, Category.comp_id,
    BoxCategory.hComp₃_id, Category.id_comp]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (𝟙 (α ▷₂ g) ·₃ OplaxGrayCategory.interchange α' β)]
  rw [← BoxCategory.middle_four_exchange₃, Category.id_comp, IsIso.hom_inv_id,
    BoxCategory.hComp₃_id]
  simp

private lemma laxInterchange_comp_right_aux {C : Type u} [PseudoGrayCategory.{w₃, w₂, v} C]
    {A B D : C} {f f' : A ⟶ B} {g g' g'' : B ⟶ D}
    (α : f ⟶ f') (β : g ⟶ g') (β' : g' ⟶ g'') :
    inv (OplaxGrayCategory.interchange α (β ≫ β')) =
      eqToHom (by rw [Sesquicategory.whiskerLeft_comp, Category.assoc]) ≫
        (𝟙 (f ◁₂ β) ·₃ inv (OplaxGrayCategory.interchange α β')) ≫
        eqToHom (by simp only [Category.assoc]) ≫
        (inv (OplaxGrayCategory.interchange α β) ·₃ 𝟙 (f' ◁₂ β')) ≫
        eqToHom (by rw [Sesquicategory.whiskerLeft_comp, Category.assoc]) := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [OplaxGrayCategory.interchange_comp_right]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (𝟙 (f ◁₂ β) ·₃ OplaxGrayCategory.interchange α β')]
  rw [← BoxCategory.middle_four_exchange₃, Category.id_comp, IsIso.hom_inv_id,
    BoxCategory.hComp₃_id, Category.id_comp]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (OplaxGrayCategory.interchange α β ·₃ 𝟙 (f' ◁₂ β'))]
  rw [← BoxCategory.middle_four_exchange₃, IsIso.hom_inv_id, Category.comp_id,
    BoxCategory.hComp₃_id]
  simp

private lemma laxInterchange_whiskerLeft_aux {C : Type u} [PseudoGrayCategory.{w₃, w₂, v} C]
    {A B D E : C} (f : A ⟶ B) {g g' : B ⟶ D} {h h' : D ⟶ E}
    (β : g ⟶ g') (γ : h ⟶ h') :
    inv (OplaxGrayCategory.interchange (f ◁₂ β) γ) =
      eqToHom (eqToHom_whiskerLeft₂_interchange_tgt f β γ).symm ≫
        ((𝟙 (eqToHom (Category.assoc f g h))) ·₃
          ((f ◁₃ inv (OplaxGrayCategory.interchange β γ)) ·₃
            (𝟙 (eqToHom (Category.assoc f g' h').symm)))) ≫
        eqToHom (eqToHom_whiskerLeft₂_interchange_src f β γ).symm := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [OplaxGrayCategory.interchange_whiskerLeft]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (𝟙 (eqToHom (Category.assoc f g h)) ·₃ _)]
  rw [← BoxCategory.middle_four_exchange₃, Category.id_comp,
    ← BoxCategory.middle_four_exchange₃, Category.id_comp,
    ← BoxCategory.whiskerLeft₃_comp, IsIso.hom_inv_id, BoxCategory.whiskerLeft₃_id,
    BoxCategory.hComp₃_id, BoxCategory.hComp₃_id]
  simp

private lemma laxInterchange_whiskerRight_aux {C : Type u} [PseudoGrayCategory.{w₃, w₂, v} C]
    {A B D E : C} {f f' : A ⟶ B} {g g' : B ⟶ D}
    (α : f ⟶ f') (β : g ⟶ g') (h : D ⟶ E) :
    inv (OplaxGrayCategory.interchange α (β ▷₂ h)) =
      eqToHom (eqToHom_whiskerRight₂_interchange_tgt α β h).symm ≫
        ((𝟙 (eqToHom (Category.assoc f g h).symm)) ·₃
          (((inv (OplaxGrayCategory.interchange α β)) ▷₃ h) ·₃
            (𝟙 (eqToHom (Category.assoc f' g' h))))) ≫
        eqToHom (eqToHom_whiskerRight₂_interchange_src α β h).symm := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [OplaxGrayCategory.interchange_whiskerRight]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (𝟙 (eqToHom (Category.assoc f g h).symm) ·₃ _)]
  rw [← BoxCategory.middle_four_exchange₃, Category.id_comp,
    ← BoxCategory.middle_four_exchange₃, Category.id_comp,
    ← BoxCategory.comp_whiskerRight₃, IsIso.hom_inv_id, BoxCategory.id_whiskerRight₃,
    BoxCategory.hComp₃_id, BoxCategory.hComp₃_id]
  simp

private lemma laxInterchange_medial_aux {C : Type u} [PseudoGrayCategory.{w₃, w₂, v} C]
    {A B D E : C} {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D) {h h' : D ⟶ E}
    (γ : h ⟶ h') :
    inv (OplaxGrayCategory.interchange (α ▷₂ g) γ) =
      eqToHom (eqToHom_whiskerLeft₂_right α g γ).symm ≫
        ((𝟙 (eqToHom (Category.assoc f g h))) ·₃
          ((inv (OplaxGrayCategory.interchange α (g ◁₂ γ))) ·₃
            (𝟙 (eqToHom (Category.assoc f' g h').symm)))) ≫
        eqToHom (eqToHom_whiskerRight₂_left α g γ).symm := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [OplaxGrayCategory.interchange_medial]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (𝟙 (eqToHom (Category.assoc f g h)) ·₃ _)]
  rw [← BoxCategory.middle_four_exchange₃, Category.id_comp,
    ← BoxCategory.middle_four_exchange₃, Category.id_comp,
    IsIso.hom_inv_id, BoxCategory.hComp₃_id, BoxCategory.hComp₃_id]
  simp

/-- Every `PseudoGrayCategory` canonically induces a `LaxGrayCategory` whose lax interchangers
are the vertical inverses `inv (OplaxGrayCategory.interchange α β)`. -/
@[instance_reducible]
noncomputable def toLaxGrayCategory (C : Type u) [PseudoGrayCategory.{w₃, w₂, v} C] :
    LaxGrayCategory.{w₃, w₂, v} C where
  toBoxCategory := inferInstance
  laxInterchange := @fun {_ _ _ _ _ _ _} α β => inv (OplaxGrayCategory.interchange α β)
  laxInterchange_id_left := @fun {_ _ _} f {_ _} β => by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [OplaxGrayCategory.interchange_id_left]
    simp
  laxInterchange_id_right := @fun {_ _ _ _ _} α g => by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [OplaxGrayCategory.interchange_id_right]
    simp
  laxInterchange_comp_left := @fun {_ _ _ _ _ _ _ _} α α' β => by
    exact laxInterchange_comp_left_aux α α' β
  laxInterchange_comp_right := @fun {_ _ _ _ _ _ _ _} α β β' => by
    exact laxInterchange_comp_right_aux α β β'
  laxInterchange_whiskerLeft := @fun {_ _ _ _} f {_ _ _ _} β γ => by
    exact laxInterchange_whiskerLeft_aux f β γ
  laxInterchange_whiskerRight := @fun {_ _ _ _ _ _ _ _} α β h => by
    exact laxInterchange_whiskerRight_aux α β h
  laxInterchange_medial := @fun {_ _ _ _ _ _} α g {_ _} γ => by
    exact laxInterchange_medial_aux α g γ
  laxInterchange_natural_left := @fun {_ _ _ _ _ _ _ _ _} Γ β => by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact (OplaxGrayCategory.interchange_natural_left Γ β).symm
  laxInterchange_natural_right := @fun {_ _ _ _ _ _ _} α {_ _} Δ => by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact (OplaxGrayCategory.interchange_natural_right α Δ).symm

@[simp]
lemma toLaxGrayCategory_laxInterchange {C : Type u} [PseudoGrayCategory.{w₃, w₂, v} C]
    {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D} (α : f ⟶ f') (β : g ⟶ g') :
    @LaxGrayCategory.laxInterchange C (toLaxGrayCategory C) _ _ _ _ _ _ _ α β =
      inv (OplaxGrayCategory.interchange α β) := rfl

end PseudoGrayCategory

/-- A **strict $3$-category** is an oplax Gray-category whose interchanger $3$-cells are identity
$3$-cells (up to `eqToHom` along the underlying $2$-cell equality). -/
class StrictThreeCategory (C : Type u) extends OplaxGrayCategory.{w₃, w₂, v} C where
  /-- The underlying sesquicategory satisfies strict $2$-cell interchange. -/
  whisker_exchange :
    ∀ {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D} (α : f ⟶ f') (β : g ⟶ g'),
      (α ▷₂ g) ≫ (f' ◁₂ β) = (f ◁₂ β) ≫ (α ▷₂ g') := by cat_disch
  /-- Every interchanger $3$-cell is the vertical identity along `whisker_exchange`. -/
  interchange_eq_eqToHom :
    ∀ {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D} (α : f ⟶ f') (β : g ⟶ g'),
      OplaxGrayCategory.interchange α β = eqToHom (whisker_exchange α β) := by cat_disch

namespace StrictThreeCategory

/-- Extract the `TwoCategory` structure on the underlying sesquicategory of a
`StrictThreeCategory`. -/
@[instance_reducible]
def toTwoCategory (C : Type u) [StrictThreeCategory.{w₃, w₂, v} C] : TwoCategory.{w₂, v} C where
  toSesquicategory := inferInstance
  whisker_exchange := @fun {_ _ _ _ _ _ _} α β => StrictThreeCategory.whisker_exchange α β

/-- Any `TwoCategory` promotes to a locally discrete `StrictThreeCategory` with equality $3$-cells
given by `BoxCategory.EqThreeCell`. -/
@[instance_reducible]
def ofTwoCategory (C : Type u) [TwoCategory.{w₂, v} C] :
    StrictThreeCategory.{w₃, w₂, v} C where
  toBoxCategory := BoxCategory.EqThreeCell.ofTwoCategory C
  interchange := @fun {_ _ _ _ _ _ _} α β =>
    @BoxCategory.EqThreeCell.refl C _ _ _ _ _ _ _ (TwoCategory.whisker_exchange α β)
  whisker_exchange := @fun {_ _ _ _ _ _ _} α β => TwoCategory.whisker_exchange α β

/-- Any `StrictThreeCategory` is canonically a `PseudoGrayCategory`. -/
@[instance_reducible]
def toPseudoGrayCategory (C : Type u) [StrictThreeCategory.{w₃, w₂, v} C] :
    PseudoGrayCategory.{w₃, w₂, v} C where
  toOplaxGrayCategory := inferInstance
  isIso_interchange := @fun {_ _ _ _ _ _ _} α β => by
    rw [StrictThreeCategory.interchange_eq_eqToHom]
    infer_instance

@[simp]
lemma ofTwoCategory_interchange {C : Type u} [TwoCategory.{w₂, v} C]
    {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D} (α : f ⟶ f') (β : g ⟶ g') :
    @OplaxGrayCategory.interchange C
      (@StrictThreeCategory.toOplaxGrayCategory C (ofTwoCategory C)) _ _ _ _ _ _ _ α β =
      @BoxCategory.EqThreeCell.refl C _ _ _ _ _ _ _ (TwoCategory.whisker_exchange α β) := rfl

end StrictThreeCategory

namespace OplaxGrayCategory

section NonStrictModel

/-- Three-object index type `{a, b, c}` for `NonStrictGray`. -/
inductive NonStrictGray : Type
  | a : NonStrictGray
  | b : NonStrictGray
  | c : NonStrictGray
  deriving DecidableEq

instance : Nontrivial NonStrictGray where
  exists_pair_ne := ⟨.a, .b, by decide⟩

namespace NonStrictGray

/-- $2$-cell coordinates on `(i, j)` in `NonStrictGray`: a triple `(x, y, k) : ℕ × ℕ × ℕ`
constrained so `a ⟶ b` supports `(x, 0, 0)`, `b ⟶ c` supports `(0, y, 0)`, `a ⟶ c` supports the
full Heisenberg monoid `(x, y, k)`, and all other pairs have only `(0, 0, 0)`. -/
@[ext]
structure Hom2 (i j : NonStrictGray) where
  /-- First generator coordinate (active on `a ⟶ b` and `a ⟶ c`). -/
  x : ℕ
  /-- Second generator coordinate (active on `b ⟶ c` and `a ⟶ c`). -/
  y : ℕ
  /-- Crossing-defect coordinate (active on `a ⟶ c`, recording `y₁ * x₂`). -/
  k : ℕ
  /-- First-coordinate support invariant: active only when `i = .a` and `j ≠ .a`. -/
  hx : i ≠ .a ∨ j = .a → x = 0
  /-- Second-coordinate support invariant: active only when `i ≠ .c` and `j = .c`. -/
  hy : i = .c ∨ j ≠ .c → y = 0
  /-- Defect-coordinate support invariant: active only on `(.a, .c)`. -/
  hk : ¬ (i = .a ∧ j = .c) → k = 0
  deriving DecidableEq

/-- The identity $2$-cell `(0, 0, 0)` on `(i, j)`. -/
def hom2Id (i j : NonStrictGray) : Hom2 i j where
  x := 0
  y := 0
  k := 0
  hx _ := rfl
  hy _ := rfl
  hk _ := rfl

@[simp] lemma hom2Id_x (i j : NonStrictGray) : (hom2Id i j).x = 0 := rfl

@[simp] lemma hom2Id_y (i j : NonStrictGray) : (hom2Id i j).y = 0 := rfl

@[simp] lemma hom2Id_k (i j : NonStrictGray) : (hom2Id i j).k = 0 := rfl

private lemma hom2_eq_zero_of_eq {i : NonStrictGray} (u : Hom2 i i) : u = hom2Id i i := by
  cases i <;> ext <;> simp [u.hx, u.hy, u.hk]

/-- Ordered Heisenberg composition of $2$-cells on `(i, j)`:
`(x₁ + x₂, y₁ + y₂, k₁ + k₂ + y₁ * x₂)`. Note `y₁ * x₂ = 0` unless `(i, j) = (.a, .c)`. -/
def hom2Comp {i j : NonStrictGray} (u v : Hom2 i j) : Hom2 i j where
  x := u.x + v.x
  y := u.y + v.y
  k := u.k + v.k + u.y * v.x
  hx h := by simp [u.hx h, v.hx h]
  hy h := by simp [u.hy h, v.hy h]
  hk hij := by
    have hu : u.k = 0 := u.hk hij
    have hv : v.k = 0 := v.hk hij
    have hmul : u.y * v.x = 0 := by
      by_cases hi : i = .a
      · have hj : j ≠ .c := fun h => hij ⟨hi, h⟩
        simp [u.hy (Or.inr hj)]
      · simp [v.hx (Or.inl hi)]
    simp [hu, hv, hmul]

@[simp] lemma hom2Comp_x {i j : NonStrictGray} (u v : Hom2 i j) :
    (hom2Comp u v).x = u.x + v.x := rfl

@[simp] lemma hom2Comp_y {i j : NonStrictGray} (u v : Hom2 i j) :
    (hom2Comp u v).y = u.y + v.y := rfl

@[simp] lemma hom2Comp_k {i j : NonStrictGray} (u v : Hom2 i j) :
    (hom2Comp u v).k = u.k + v.k + u.y * v.x := rfl

lemma hom2_id_comp {i j : NonStrictGray} (u : Hom2 i j) : hom2Comp (hom2Id i j) u = u := by
  ext <;> simp

lemma hom2_comp_id {i j : NonStrictGray} (u : Hom2 i j) : hom2Comp u (hom2Id i j) = u := by
  ext <;> simp

private lemma heisenberg_assoc_third (k₁ k₂ k₃ x₂ x₃ y₁ y₂ : ℕ) :
    (k₁ + k₂ + y₁ * x₂) + k₃ + (y₁ + y₂) * x₃ =
      k₁ + (k₂ + k₃ + y₂ * x₃) + y₁ * (x₂ + x₃) := by
  rw [Nat.add_mul, Nat.mul_add]
  ac_rfl

lemma hom2_comp_assoc {i j : NonStrictGray} (u v w : Hom2 i j) :
    hom2Comp (hom2Comp u v) w = hom2Comp u (hom2Comp v w) := by
  ext
  · exact Nat.add_assoc u.x v.x w.x
  · exact Nat.add_assoc u.y v.y w.y
  · exact heisenberg_assoc_third u.k v.k w.k v.x w.x u.y v.y

/-- Rank used to define the linear-order poset $1$-cells of `NonStrictGray`. -/
def rank : NonStrictGray → ℕ
  | .a => 0
  | .b => 1
  | .c => 2

instance instCategory : Category.{0} NonStrictGray where
  Hom i j := PLift (rank i ≤ rank j)
  id i := ⟨le_rfl⟩
  comp h₁ h₂ := ⟨h₁.down.trans h₂.down⟩

instance instCategoryHom (i j : NonStrictGray) : Category.{0} (i ⟶ j) where
  Hom _ _ := Hom2 i j
  id _ := hom2Id i j
  comp := hom2Comp
  id_comp := hom2_id_comp
  comp_id := hom2_comp_id
  assoc := hom2_comp_assoc

/-- Transport `Hom2` coordinates along equalities on `(i, j)`. -/
def Hom2.transport {i₁ j₁ i₂ j₂ : NonStrictGray} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (u : Hom2 i₁ j₁) : Hom2 i₂ j₂ :=
  ⟨u.x, u.y, u.k, fun h => u.hx (hi ▸ hj ▸ h), fun h => u.hy (hi ▸ hj ▸ h),
    fun h => u.hk (fun ⟨ha, hc⟩ => h ⟨hi ▸ ha, hj ▸ hc⟩)⟩

@[simp] lemma Hom2.transport_x {i₁ j₁ i₂ j₂ : NonStrictGray} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (u : Hom2 i₁ j₁) : (Hom2.transport hi hj u).x = u.x := rfl

@[simp] lemma Hom2.transport_y {i₁ j₁ i₂ j₂ : NonStrictGray} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (u : Hom2 i₁ j₁) : (Hom2.transport hi hj u).y = u.y := rfl

@[simp] lemma Hom2.transport_k {i₁ j₁ i₂ j₂ : NonStrictGray} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (u : Hom2 i₁ j₁) : (Hom2.transport hi hj u).k = u.k := rfl

private lemma hom2_ext_eq {i j : NonStrictGray} {u v : Hom2 i j}
    (hx : u.x = v.x) (hy : u.y = v.y) (hk : u.k = v.k) : u = v := by
  ext <;> assumption

/-- Left whiskering of `β : Hom2 j k`: maps `(0, y, 0)` from `b ⟶ c` into `a ⟶ c`,
acts as identity when `i = j`, and is `0` elsewhere. -/
def wLeft (i j k : NonStrictGray) (β : Hom2 j k) : Hom2 i k :=
  match i, j, k, β with
  | .a, .a, _, β => β
  | .b, .b, _, β => β
  | .c, .c, _, β => β
  | .a, .b, .c, β =>
    { x := 0
      y := β.y
      k := 0
      hx := fun _ => rfl
      hy := fun h => by
        rcases h with h | h
        · cases h
        · exact absurd rfl h
      hk := fun h => absurd ⟨rfl, rfl⟩ h }
  | _, _, _, _ => hom2Id _ _

/-- Right whiskering of `α : Hom2 i j`: maps `(x, 0, 0)` from `a ⟶ b` into `a ⟶ c`,
acts as identity when `j = k`, and is `0` elsewhere. -/
def wRight (i j k : NonStrictGray) (α : Hom2 i j) : Hom2 i k :=
  match i, j, k, α with
  | _, .a, .a, α => α
  | _, .b, .b, α => α
  | _, .c, .c, α => α
  | .a, .b, .c, α =>
    { x := α.x
      y := 0
      k := 0
      hx := fun h => by
        rcases h with h | h
        · exact absurd rfl h
        · cases h
      hy := fun _ => rfl
      hk := fun h => absurd ⟨rfl, rfl⟩ h }
  | _, _, _, _ => hom2Id _ _

@[simp] lemma wLeft_refl (i k : NonStrictGray) (β : Hom2 i k) :
    wLeft i i k β = β := by
  cases i <;> rfl

@[simp] lemma wRight_refl (i j : NonStrictGray) (α : Hom2 i j) :
    wRight i j j α = α := by
  cases j <;> rfl

@[simp] lemma wLeft_abc_x (β : Hom2 .b .c) : (wLeft .a .b .c β).x = 0 := rfl

@[simp] lemma wLeft_abc_y (β : Hom2 .b .c) : (wLeft .a .b .c β).y = β.y := rfl

@[simp] lemma wLeft_abc_k (β : Hom2 .b .c) : (wLeft .a .b .c β).k = 0 := rfl

@[simp] lemma wRight_abc_x (α : Hom2 .a .b) : (wRight .a .b .c α).x = α.x := rfl

@[simp] lemma wRight_abc_y (α : Hom2 .a .b) : (wRight .a .b .c α).y = 0 := rfl

@[simp] lemma wRight_abc_k (α : Hom2 .a .b) : (wRight .a .b .c α).k = 0 := rfl

lemma wLeft_id (i j k : NonStrictGray) :
    wLeft i j k (hom2Id j k) = hom2Id i k := by
  cases i <;> cases j <;> cases k <;> exact hom2_ext_eq rfl rfl rfl

lemma wLeft_comp (i j k : NonStrictGray) (β γ : Hom2 j k) :
    wLeft i j k (hom2Comp β γ) = hom2Comp (wLeft i j k β) (wLeft i j k γ) := by
  cases i <;> cases j <;> cases k <;>
    apply hom2_ext_eq <;> simp [wLeft, β.hx, β.hy, γ.hx, γ.hy]

lemma id_wRight (i j k : NonStrictGray) :
    wRight i j k (hom2Id i j) = hom2Id i k := by
  cases i <;> cases j <;> cases k <;> exact hom2_ext_eq rfl rfl rfl

lemma comp_wRight (i j k : NonStrictGray) (α β : Hom2 i j) :
    wRight i j k (hom2Comp α β) = hom2Comp (wRight i j k α) (wRight i j k β) := by
  cases i <;> cases j <;> cases k <;>
    apply hom2_ext_eq <;> simp [wRight, α.hx, α.hy, β.hx, β.hy]

lemma comp_wLeft (i j k l : NonStrictGray) (f : i ⟶ j) (g : j ⟶ k) (γ : Hom2 k l) :
    wLeft i k l γ = wLeft i j l (wLeft j k l γ) := by
  rcases f with ⟨hf⟩
  rcases g with ⟨hg⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp only [rank, wLeft] at hf hg ⊢
  all_goals first | omega | (apply hom2_ext_eq <;> simp)

lemma wRight_comp (i j k l : NonStrictGray) (α : Hom2 i j) (g : j ⟶ k) (h : k ⟶ l) :
    wRight i j l α = wRight i k l (wRight i j k α) := by
  rcases g with ⟨hg⟩
  rcases h with ⟨hh⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp only [rank, wRight] at hg hh ⊢
  all_goals first | omega | (apply hom2_ext_eq <;> simp)

lemma wAssoc (i j k l : NonStrictGray) (f : i ⟶ j) (g : j ⟶ k) (β : Hom2 j k)
    (h : k ⟶ l) :
    wRight i k l (wLeft i j k β) = wLeft i j l (wRight j k l β) := by
  rcases f with ⟨hf⟩
  rcases g with ⟨hg⟩
  rcases h with ⟨hh⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp_all [rank, wLeft, wRight]

instance instSesquicategory : Sesquicategory.{0, 0} NonStrictGray where
  homCategory := instCategoryHom
  whiskerLeft := @fun i j k _ _ _ β => wLeft i j k β
  whiskerRight := @fun i j k _ _ α _ => wRight i j k α
  whiskerLeft_id := @fun i j k _ _ => wLeft_id i j k
  whiskerLeft_comp := @fun i j k _ _ _ _ β γ => wLeft_comp i j k β γ
  id_whiskerRight := @fun i j k _ _ => id_wRight i j k
  comp_whiskerRight := @fun i j k _ _ _ α β _ => comp_wRight i j k α β
  id_whiskerLeft := @fun {i _ _ _} α => by simp
  whiskerRight_id := @fun {_ j _ _} α => by simp
  comp_whiskerLeft := @fun i j k l f g _ _ γ => by simpa using comp_wLeft i j k l f g γ
  whiskerRight_comp := @fun i j k l _ _ α g h => by simpa using wRight_comp i j k l α g h
  whisker_assoc := @fun i j k l f g _ β h => by simpa using wAssoc i j k l f g β h

/-- $3$-cell partial order relation on `Hom2 i j`: equality on `(x, y)` and `u.k ≤ v.k`. -/
@[simp]
def Hom3Rel {i j : NonStrictGray} (u v : Hom2 i j) : Prop :=
  u.x = v.x ∧ u.y = v.y ∧ u.k ≤ v.k

/-- Vertical $3$-cell category on parallel $2$-cells of `NonStrictGray` via `Hom3Rel`. -/
@[instance_reducible]
def instCellHomCategory {i j : NonStrictGray} (f f' : i ⟶ j) : Category.{0} (f ⟶ f') where
  Hom α α' := PLift (Hom3Rel α α')
  id α := ⟨⟨rfl, rfl, le_rfl⟩⟩
  comp h₁ h₂ := ⟨⟨h₁.down.1.trans h₂.down.1, h₁.down.2.1.trans h₂.down.2.1,
    h₁.down.2.2.trans h₂.down.2.2⟩⟩

lemma wLeft_rel {i j k : NonStrictGray} {γ γ' : Hom2 j k}
    (h : Hom3Rel γ γ') : Hom3Rel (wLeft i j k γ) (wLeft i j k γ') := by
  cases i <;> cases j <;> cases k <;> simp_all [wLeft]

lemma wRight_rel {i j k : NonStrictGray} {α α' : Hom2 i j}
    (h : Hom3Rel α α') : Hom3Rel (wRight i j k α) (wRight i j k α') := by
  cases i <;> cases j <;> cases k <;> simp_all [wRight]

instance instBoxCategory : BoxCategory.{0, 0, 0} NonStrictGray where
  toSesquicategory := instSesquicategory
  cellHomCategory := instCellHomCategory
  hComp₃ := @fun {_ _ _ _ _ _ _ _ _} Γ Δ =>
    PLift.up ⟨congrArg₂ (· + ·) Γ.down.1 Δ.down.1, congrArg₂ (· + ·) Γ.down.2.1 Δ.down.2.1, by
      dsimp only [CategoryStruct.comp, instCategoryHom]
      rw [hom2Comp_k, hom2Comp_k, Γ.down.2.1, Δ.down.1]
      exact Nat.add_le_add (Nat.add_le_add Γ.down.2.2 Δ.down.2.2) le_rfl⟩
  whiskerLeft₃ := @fun {i j k} _ {_ _ _ _} Φ => PLift.up (wLeft_rel Φ.down)
  whiskerRight₃ := @fun {i j k _ _ _ _} Γ _ => PLift.up (wRight_rel Γ.down)

lemma interchange_rel {i j k : NonStrictGray} (hf : rank i ≤ rank j) (hg : rank j ≤ rank k)
    (α : Hom2 i j) (β : Hom2 j k) :
    Hom3Rel (hom2Comp (wRight i j k α) (wLeft i j k β))
      (hom2Comp (wLeft i j k β) (wRight i j k α)) := by
  cases i <;> cases j <;> cases k
  all_goals simp only [rank, wLeft, wRight, Hom3Rel, hom2Comp_x, hom2Comp_y, hom2Comp_k,
    hom2Id_x, hom2Id_y, hom2Id_k] at hf hg ⊢
  all_goals first
    | omega
    | refine ⟨?_, ?_, ?_⟩ <;> simp [α.hx, α.hy, α.hk, β.hx, β.hy, β.hk]

private lemma plift_eq {P : Prop} (u v : PLift P) : u = v := by
  cases u; cases v; rfl

instance instOplaxGrayCategory : OplaxGrayCategory.{0, 0, 0} NonStrictGray where
  toBoxCategory := instBoxCategory
  interchange := @fun {i j k} f _ g _ α β => PLift.up (interchange_rel f.down g.down α β)
  interchange_id_left := by intros; exact plift_eq _ _
  interchange_id_right := by intros; exact plift_eq _ _
  interchange_comp_left := by intros; exact plift_eq _ _
  interchange_comp_right := by intros; exact plift_eq _ _
  interchange_whiskerLeft := by intros; exact plift_eq _ _
  interchange_whiskerRight := by intros; exact plift_eq _ _
  interchange_medial := by intros; exact plift_eq _ _
  interchange_natural_left := by intros; exact plift_eq _ _
  interchange_natural_right := by intros; exact plift_eq _ _

/-- The canonical morphism `a ⟶ b` in `NonStrictGray`. -/
def stepAB : NonStrictGray.a ⟶ NonStrictGray.b := ⟨by decide⟩

/-- The canonical morphism `b ⟶ c` in `NonStrictGray`. -/
def stepBC : NonStrictGray.b ⟶ NonStrictGray.c := ⟨by decide⟩

/-- The nontrivial $2$-cell `(1, 0, 0) : stepAB ⟶ stepAB` in `NonStrictGray`. -/
def oneAB : stepAB ⟶ stepAB :=
  ⟨1, 0, 0, fun h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (by decide),
    fun _ => rfl, fun _ => rfl⟩

/-- The nontrivial $2$-cell `(0, 1, 0) : stepBC ⟶ stepBC` in `NonStrictGray`. -/
def oneBC : stepBC ⟶ stepBC :=
  ⟨0, 1, 0, fun _ => rfl,
    fun h => by
      rcases h with h | h
      · exact absurd h (by decide)
      · exact absurd rfl h,
    fun _ => rfl⟩

@[simp] lemma oneAB_x : oneAB.x = 1 := rfl

@[simp] lemma oneAB_y : oneAB.y = 0 := rfl

@[simp] lemma oneAB_k : oneAB.k = 0 := rfl

@[simp] lemma oneBC_x : oneBC.x = 0 := rfl

@[simp] lemma oneBC_y : oneBC.y = 1 := rfl

@[simp] lemma oneBC_k : oneBC.k = 0 := rfl

/-- The interchanger `interchange oneAB oneBC` in `NonStrictGray`
maps `(1, 1, 0)` to `(1, 1, 1)` and has no vertical inverse $3$-cell (`¬ (1 ≤ 0)`). -/
theorem not_isIso_interchange_nonStrictGray :
    ¬ IsIso (OplaxGrayCategory.interchange (C := NonStrictGray)
      (A := .a) (B := .b) (D := .c)
      (f := stepAB) (f' := stepAB) (g := stepBC) (g' := stepBC) oneAB oneBC) := by
  intro h
  let chi := OplaxGrayCategory.interchange (C := NonStrictGray)
    (A := .a) (B := .b) (D := .c)
    (f := stepAB) (f' := stepAB) (g := stepBC) (g' := stepBC) oneAB oneBC
  have invh := @inv _ (instCellHomCategory (stepAB ≫ stepBC) (stepAB ≫ stepBC)) _ _ chi h
  have hle : (1 : ℕ) ≤ 0 := invh.down.2.2
  omega

/-- `NonStrictGray` is not a `PseudoGrayCategory` extending `instOplaxGrayCategory`. -/
theorem not_pseudoGrayCategory_nonStrictGray :
    ¬ ∃ (h : PseudoGrayCategory.{0, 0, 0} NonStrictGray),
      h.toOplaxGrayCategory = instOplaxGrayCategory := by
  rintro ⟨h, hh⟩
  have hIso := @PseudoGrayCategory.isIso_interchange NonStrictGray h
  let P : OplaxGrayCategory.{0, 0, 0} NonStrictGray → Prop := fun o =>
    ∃ (q : o = instOplaxGrayCategory),
      ∀ {A B D : NonStrictGray}
        {f f' : @Quiver.Hom NonStrictGray
          (@CategoryStruct.toQuiver NonStrictGray
            (@Category.toCategoryStruct NonStrictGray o.toCategory)) A B}
        {g g' : @Quiver.Hom NonStrictGray
          (@CategoryStruct.toQuiver NonStrictGray
            (@Category.toCategoryStruct NonStrictGray o.toCategory)) B D}
        (α : @Quiver.Hom _
          (@CategoryStruct.toQuiver _
            (@Category.toCategoryStruct _
              (@Sesquicategory.homCategory NonStrictGray o.toSesquicategory A B))) f f')
        (β : @Quiver.Hom _
          (@CategoryStruct.toQuiver _
            (@Category.toCategoryStruct _
              (@Sesquicategory.homCategory NonStrictGray o.toSesquicategory B D))) g g'),
        @IsIso _ (@BoxCategory.cellHomCategory _ o.toBoxCategory A D
          (@CategoryStruct.comp NonStrictGray
            (@Category.toCategoryStruct NonStrictGray o.toCategory) A B D f g)
          (@CategoryStruct.comp NonStrictGray
            (@Category.toCategoryStruct NonStrictGray o.toCategory) A B D f' g'))
          (@CategoryStruct.comp _
            (@Category.toCategoryStruct _
              (@Sesquicategory.homCategory NonStrictGray o.toSesquicategory A D)) _ _ _
            (@Sesquicategory.whiskerRight NonStrictGray o.toSesquicategory A B D f f' α g)
            (@Sesquicategory.whiskerLeft NonStrictGray o.toSesquicategory A B D f' g g' β))
          (@CategoryStruct.comp _
            (@Category.toCategoryStruct _
              (@Sesquicategory.homCategory NonStrictGray o.toSesquicategory A D)) _ _ _
            (@Sesquicategory.whiskerLeft NonStrictGray o.toSesquicategory A B D f g g' β)
            (@Sesquicategory.whiskerRight NonStrictGray o.toSesquicategory A B D f f' α g'))
          (@OplaxGrayCategory.interchange NonStrictGray o A B D f f' g g' α β)
  have hP : P h.toOplaxGrayCategory := ⟨hh, @hIso⟩
  rw [hh] at hP
  rcases hP with ⟨-, hIso'⟩
  exact not_isIso_interchange_nonStrictGray
    (@hIso' .a .b .c stepAB stepAB stepBC stepBC oneAB oneBC)

/-- `NonStrictGray` is not a `StrictThreeCategory` extending `instOplaxGrayCategory`. -/
theorem not_strictThreeCategory_nonStrictGray :
    ¬ ∃ (h : StrictThreeCategory.{0, 0, 0} NonStrictGray),
      h.toOplaxGrayCategory = instOplaxGrayCategory := by
  rintro ⟨h, hh⟩
  exact not_pseudoGrayCategory_nonStrictGray ⟨@StrictThreeCategory.toPseudoGrayCategory _ h, hh⟩

end NonStrictGray

end NonStrictModel

end OplaxGrayCategory

end CategoryTheory
