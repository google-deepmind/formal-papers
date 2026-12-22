module

public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.BoxCategory

/-!
# Oplax Gray-Categories and Yang–Baxter Coherence

Formalizes **oplax Gray-categories** (`CategoryTheory.OplaxGrayCategory`) and the Yang–Baxter
coherence identity on top of `CategoryTheory.BoxCategory`:

1. **Oplax Gray-categories (`CategoryTheory.OplaxGrayCategory`)**: a box-category equipped with
   interchanger $3$-cells
   `interchange α β : (α ▷₂ g) ≫ (f' ◁₂ β) ⟶ (f ◁₂ β) ≫ (α ▷₂ g')`
   satisfying composite interchanger unit and binary laws, extremal and medial whiskering laws,
   and interchanger naturality in both indices.
2. **Derived ternary whiskered interchangers & Yang–Baxter coherence equation**:
   `interchangeLeft`, `interchangeRight`, `interchangeMedial` along $1$-cells, $3$-cell composite
   interchanger helpers, and the Yang–Baxter coherence identity
   `OplaxGrayCategory.yang_baxter` connecting `(α, β, γ)` along the compatible middle boundary `g'`
   on the left-hand side and `g` on the right-hand side.

## Main declarations

- `CategoryTheory.OplaxGrayCategory`, `CategoryTheory.OplaxGrayCategory.interchange`.
- `CategoryTheory.OplaxGrayCategory.interchangeLeft`,
  `CategoryTheory.OplaxGrayCategory.interchangeRight`,
  `CategoryTheory.OplaxGrayCategory.interchangeMedial`,
  `CategoryTheory.OplaxGrayCategory.yang_baxter`.

## References

* Edward Morehouse, *$2$-Categories from a Gray Perspective*, arXiv:2203.08783 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open scoped Sesquicategory BoxCategory

universe w₃ w₂ v u

section TransportHelpers

variable {C : Type u} [Sesquicategory.{w₂, v} C]

lemma eqToHom_whiskerLeft₂_interchange_src {A B D E : C}
    (f : A ⟶ B) {g g' : B ⟶ D} (β : g ⟶ g') {h h' : D ⟶ E} (γ : h ⟶ h') :
    ((f ◁₂ β) ▷₂ h) ≫ ((f ≫ g') ◁₂ γ) =
      (eqToHom (Category.assoc f g h) ≫
        (f ◁₂ ((β ▷₂ h) ≫ (g' ◁₂ γ))) ≫
        eqToHom (Category.assoc f g' h').symm) := by
  rw [Sesquicategory.whisker_assoc, Sesquicategory.comp_whiskerLeft,
    Sesquicategory.whiskerLeft_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

lemma eqToHom_whiskerLeft₂_interchange_tgt {A B D E : C}
    (f : A ⟶ B) {g g' : B ⟶ D} (β : g ⟶ g') {h h' : D ⟶ E} (γ : h ⟶ h') :
    (eqToHom (Category.assoc f g h) ≫
        (f ◁₂ ((g ◁₂ γ) ≫ (β ▷₂ h'))) ≫
        eqToHom (Category.assoc f g' h').symm) =
      ((f ≫ g) ◁₂ γ) ≫ ((f ◁₂ β) ▷₂ h') := by
  rw [Sesquicategory.whiskerLeft_comp, Sesquicategory.comp_whiskerLeft,
    Sesquicategory.whisker_assoc]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

lemma eqToHom_whiskerRight₂_interchange_src {A B D E : C}
    {f f' : A ⟶ B} (α : f ⟶ f') {g g' : B ⟶ D} (β : g ⟶ g') (h : D ⟶ E) :
    (α ▷₂ (g ≫ h)) ≫ (f' ◁₂ (β ▷₂ h)) =
      (eqToHom (Category.assoc f g h).symm ≫
        (((α ▷₂ g) ≫ (f' ◁₂ β)) ▷₂ h) ≫
        eqToHom (Category.assoc f' g' h)) := by
  rw [Sesquicategory.whiskerRight_comp, Sesquicategory.comp_whiskerRight,
    Sesquicategory.whisker_assoc]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

lemma eqToHom_whiskerRight₂_interchange_tgt {A B D E : C}
    {f f' : A ⟶ B} (α : f ⟶ f') {g g' : B ⟶ D} (β : g ⟶ g') (h : D ⟶ E) :
    (eqToHom (Category.assoc f g h).symm ≫
        (((f ◁₂ β) ≫ (α ▷₂ g')) ▷₂ h) ≫
        eqToHom (Category.assoc f' g' h)) =
      (f ◁₂ (β ▷₂ h)) ≫ (α ▷₂ (g' ≫ h)) := by
  rw [Sesquicategory.comp_whiskerRight, Sesquicategory.whisker_assoc,
    Sesquicategory.whiskerRight_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

lemma eqToHom_whiskerRight₂_left {A B D E : C}
    {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D) {h h' : D ⟶ E} (γ : h ⟶ h') :
    ((α ▷₂ g) ▷₂ h) ≫ ((f' ≫ g) ◁₂ γ) =
      (eqToHom (Category.assoc f g h) ≫
        ((α ▷₂ (g ≫ h)) ≫ (f' ◁₂ (g ◁₂ γ))) ≫
        eqToHom (Category.assoc f' g h').symm) := by
  rw [Sesquicategory.whiskerRight_comp, Sesquicategory.comp_whiskerLeft]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

lemma eqToHom_whiskerLeft₂_right {A B D E : C}
    {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D) {h h' : D ⟶ E} (γ : h ⟶ h') :
    (eqToHom (Category.assoc f g h) ≫
        ((f ◁₂ (g ◁₂ γ)) ≫ (α ▷₂ (g ≫ h'))) ≫
        eqToHom (Category.assoc f' g h').symm) =
      ((f ≫ g) ◁₂ γ) ≫ ((α ▷₂ g) ▷₂ h') := by
  rw [Sesquicategory.comp_whiskerLeft, Sesquicategory.whiskerRight_comp]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end TransportHelpers

/-- An **oplax Gray-category** is a box-category equipped with oplax interchanger $3$-cells
`interchange α β : (α ▷₂ g) ≫ (f' ◁₂ β) ⟶ (f ◁₂ β) ≫ (α ▷₂ g')` respecting $2$-cell
composition, extremal and medial $1$-cell whiskerings, and $3$-cell naturality in both indices. -/
class OplaxGrayCategory (C : Type u) extends BoxCategory.{w₃, w₂, v} C where
  /-- Oplax interchanger $3$-cell
  `χ_{α, β} : (α ▷₂ g) ≫ (f' ◁₂ β) ⟶ (f ◁₂ β) ≫ (α ▷₂ g')`. -/
  interchange {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D}
    (α : f ⟶ f') (β : g ⟶ g') :
    (α ▷₂ g) ≫ (f' ◁₂ β) ⟶ (f ◁₂ β) ≫ (α ▷₂ g')
  /-- Left unit law for interchangers: `χ_{𝟙 f, β} = 𝟙 (f ◁₂ β)` up to `eqToHom`. -/
  interchange_id_left :
    ∀ {A B D : C} (f : A ⟶ B) {g g' : B ⟶ D} (β : g ⟶ g'),
      interchange (𝟙 f) β =
        eqToHom (by rw [Sesquicategory.id_whiskerRight, Category.id_comp]) ≫
          𝟙 (f ◁₂ β) ≫
          eqToHom (by rw [Sesquicategory.id_whiskerRight, Category.comp_id]) := by cat_disch
  /-- Right unit law for interchangers: `χ_{α, 𝟙 g} = 𝟙 (α ▷₂ g)` up to `eqToHom`. -/
  interchange_id_right :
    ∀ {A B D : C} {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D),
      interchange α (𝟙 g) =
        eqToHom (by rw [Sesquicategory.whiskerLeft_id, Category.comp_id]) ≫
          𝟙 (α ▷₂ g) ≫
          eqToHom (by rw [Sesquicategory.whiskerLeft_id, Category.id_comp]) := by cat_disch
  /-- Interchanger on a vertical composite in the first index. -/
  interchange_comp_left :
    ∀ {A B D : C} {f f' f'' : A ⟶ B} {g g' : B ⟶ D}
      (α : f ⟶ f') (α' : f' ⟶ f'') (β : g ⟶ g'),
      interchange (α ≫ α') β =
        eqToHom (by rw [Sesquicategory.comp_whiskerRight, Category.assoc]) ≫
          (BoxCategory.hComp₃ (𝟙 (α ▷₂ g)) (interchange α' β)) ≫
          eqToHom (by simp only [Category.assoc]) ≫
          (BoxCategory.hComp₃ (interchange α β) (𝟙 (α' ▷₂ g'))) ≫
          eqToHom (by rw [Sesquicategory.comp_whiskerRight, Category.assoc]) := by cat_disch
  /-- Interchanger on a vertical composite in the second index. -/
  interchange_comp_right :
    ∀ {A B D : C} {f f' : A ⟶ B} {g g' g'' : B ⟶ D}
      (α : f ⟶ f') (β : g ⟶ g') (β' : g' ⟶ g''),
      interchange α (β ≫ β') =
        eqToHom (by rw [Sesquicategory.whiskerLeft_comp, ← Category.assoc]) ≫
          (BoxCategory.hComp₃ (interchange α β) (𝟙 (f' ◁₂ β'))) ≫
          eqToHom (by simp only [Category.assoc]) ≫
          (BoxCategory.hComp₃ (𝟙 (f ◁₂ β)) (interchange α β')) ≫
          eqToHom (by rw [Sesquicategory.whiskerLeft_comp, Category.assoc]) := by cat_disch
  /-- Left extremal whiskering law: `χ_{f ◁₂ β, γ} = f ◁₃ χ_{β, γ}` modulo `eqToHom`. -/
  interchange_whiskerLeft :
    ∀ {A B D E : C} (f : A ⟶ B) {g g' : B ⟶ D} {h h' : D ⟶ E}
      (β : g ⟶ g') (γ : h ⟶ h'),
      interchange (f ◁₂ β) γ =
        eqToHom (eqToHom_whiskerLeft₂_interchange_src f β γ) ≫
          ((𝟙 (eqToHom (Category.assoc f g h))) ·₃
            ((f ◁₃ interchange β γ) ·₃
              (𝟙 (eqToHom (Category.assoc f g' h').symm)))) ≫
          eqToHom (eqToHom_whiskerLeft₂_interchange_tgt f β γ) := by
    cat_disch
  /-- Right extremal whiskering law: `χ_{α, β ▷₂ h} = χ_{α, β} ▷₃ h` modulo `eqToHom`. -/
  interchange_whiskerRight :
    ∀ {A B D E : C} {f f' : A ⟶ B} {g g' : B ⟶ D}
      (α : f ⟶ f') (β : g ⟶ g') (h : D ⟶ E),
      interchange α (β ▷₂ h) =
        eqToHom (eqToHom_whiskerRight₂_interchange_src α β h) ≫
          ((𝟙 (eqToHom (Category.assoc f g h).symm)) ·₃
            (((interchange α β) ▷₃ h) ·₃
              (𝟙 (eqToHom (Category.assoc f' g' h))))) ≫
          eqToHom (eqToHom_whiskerRight₂_interchange_tgt α β h) := by
    cat_disch
  /-- Medial whiskering law: `χ_{α ▷₂ g, γ} = χ_{α, g ◁₂ γ}` modulo `eqToHom`. -/
  interchange_medial :
    ∀ {A B D E : C} {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D) {h h' : D ⟶ E}
      (γ : h ⟶ h'),
      interchange (α ▷₂ g) γ =
        eqToHom (eqToHom_whiskerRight₂_left α g γ) ≫
          ((𝟙 (eqToHom (Category.assoc f g h))) ·₃
            ((interchange α (g ◁₂ γ)) ·₃
              (𝟙 (eqToHom (Category.assoc f' g h').symm)))) ≫
          eqToHom (eqToHom_whiskerLeft₂_right α g γ) := by
    cat_disch
  /-- Naturality of interchangers in the first argument (`3`-cell `Γ : α ⟶ α'`). -/
  interchange_natural_left :
    ∀ {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D} {α α' : f ⟶ f'}
      (Γ : α ⟶ α') (β : g ⟶ g'),
      ((Γ ▷₃ g) ·₃ (𝟙 (f' ◁₂ β))) ≫ interchange α' β =
        interchange α β ≫ ((𝟙 (f ◁₂ β)) ·₃ (Γ ▷₃ g')) := by cat_disch
  /-- Naturality of interchangers in the second argument (`3`-cell `Δ : β ⟶ β'`). -/
  interchange_natural_right :
    ∀ {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D} (α : f ⟶ f')
      {β β' : g ⟶ g'} (Δ : β ⟶ β'),
      ((𝟙 (α ▷₂ g)) ·₃ (f' ◁₃ Δ)) ≫ interchange α β' =
        interchange α β ≫ ((f ◁₃ Δ) ·₃ (𝟙 (α ▷₂ g'))) := by cat_disch

namespace OplaxGrayCategory

section YangBaxterAndTernary

variable {C : Type u} [OplaxGrayCategory.{w₃, w₂, v} C]

/-- Left $1$-cell whiskered ternary interchanger `χ(f, β, γ) := f ◁₃ χ(β, γ)` conjugated into
`(f ◁₂ β ▷₂ h) ≫ (f ◁₂ g' ◁₂ γ) ⟶ (f ◁₂ g ◁₂ γ) ≫ (f ◁₂ β ▷₂ h')` on unbracketed composites. -/
def interchangeLeft {A B D E : C} (f : A ⟶ B) {g g' : B ⟶ D} {h h' : D ⟶ E}
    (β : g ⟶ g') (γ : h ⟶ h') :
    (f ◁₂ (β ▷₂ h)) ≫ (f ◁₂ (g' ◁₂ γ)) ⟶
      (f ◁₂ (g ◁₂ γ)) ≫ (f ◁₂ (β ▷₂ h')) :=
  eqToHom (Sesquicategory.whiskerLeft_comp f (β ▷₂ h) (g' ◁₂ γ)).symm ≫
    (f ◁₃ interchange β γ) ≫
    eqToHom (Sesquicategory.whiskerLeft_comp f (g ◁₂ γ) (β ▷₂ h'))

/-- Right $1$-cell whiskered ternary interchanger `χ(α, β, h) := χ(α, β) ▷₃ h` conjugated into
`((α ▷₂ g) ▷₂ h) ≫ ((f' ◁₂ β) ▷₂ h) ⟶ ((f ◁₂ β) ▷₂ h) ≫ ((α ▷₂ g') ▷₂ h)`. -/
def interchangeRight {A B D E : C} {f f' : A ⟶ B} {g g' : B ⟶ D}
    (α : f ⟶ f') (β : g ⟶ g') (h : D ⟶ E) :
    ((α ▷₂ g) ▷₂ h) ≫ ((f' ◁₂ β) ▷₂ h) ⟶
      ((f ◁₂ β) ▷₂ h) ≫ ((α ▷₂ g') ▷₂ h) :=
  eqToHom (Sesquicategory.comp_whiskerRight (α ▷₂ g) (f' ◁₂ β) h).symm ≫
    (interchange α β ▷₃ h) ≫
    eqToHom (Sesquicategory.comp_whiskerRight (f ◁₂ β) (α ▷₂ g') h)

/-- Medial $1$-cell whiskered ternary interchanger `χ(α, g, γ)` conjugated between
`((α ▷₂ g) ▷₂ h) ≫ ((f' ≫ g) ◁₂ γ)` and `((f ≫ g) ◁₂ γ) ≫ ((α ▷₂ g) ▷₂ h')`, defined as
`interchange (α ▷₂ g) γ`. -/
def interchangeMedial {A B D E : C} {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D)
    {h h' : D ⟶ E} (γ : h ⟶ h') :
    ((α ▷₂ g) ▷₂ h) ≫ ((f' ≫ g) ◁₂ γ) ⟶ ((f ≫ g) ◁₂ γ) ≫ ((α ▷₂ g) ▷₂ h') :=
  interchange (α ▷₂ g) γ

/-- Rewriting `f ◁₃ interchange β γ` in terms of `interchange (f ◁₂ β) γ` and `eqToHom`s. -/
lemma whiskerLeft₃_interchange {A B D E : C}
    (f : A ⟶ B) {g g' : B ⟶ D} {h h' : D ⟶ E} (β : g ⟶ g') (γ : h ⟶ h') :
    (𝟙 (eqToHom (Category.assoc f g h))) ·₃
        ((f ◁₃ interchange β γ) ·₃
          (𝟙 (eqToHom (Category.assoc f g' h').symm))) =
      eqToHom (eqToHom_whiskerLeft₂_interchange_src f β γ).symm ≫
        interchange (f ◁₂ β) γ ≫
        eqToHom (eqToHom_whiskerLeft₂_interchange_tgt f β γ).symm := by
  rw [interchange_whiskerLeft]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id, eqToHom_trans]

/-- Rewriting `interchange α β ▷₃ h` in terms of `interchange α (β ▷₂ h)` and `eqToHom`s. -/
lemma whiskerRight₃_interchange {A B D E : C}
    {f f' : A ⟶ B} {g g' : B ⟶ D} (α : f ⟶ f') (β : g ⟶ g') (h : D ⟶ E) :
    (𝟙 (eqToHom (Category.assoc f g h).symm)) ·₃
        (((interchange α β) ▷₃ h) ·₃
          (𝟙 (eqToHom (Category.assoc f' g' h)))) =
      eqToHom (eqToHom_whiskerRight₂_interchange_src α β h).symm ≫
        interchange α (β ▷₂ h) ≫
        eqToHom (eqToHom_whiskerRight₂_interchange_tgt α β h).symm := by
  rw [interchange_whiskerRight]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id, eqToHom_trans]

/-- Rewriting `interchange α (g ◁₂ γ)` in terms of `interchange (α ▷₂ g) γ` and `eqToHom`s. -/
lemma interchange_whiskerRight_eq_medial {A B D E : C}
    {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D) {h h' : D ⟶ E} (γ : h ⟶ h') :
    (𝟙 (eqToHom (Category.assoc f g h))) ·₃
        ((interchange α (g ◁₂ γ)) ·₃
          (𝟙 (eqToHom (Category.assoc f' g h').symm))) =
      eqToHom (eqToHom_whiskerRight₂_left α g γ).symm ≫
        interchange (α ▷₂ g) γ ≫
        eqToHom (eqToHom_whiskerLeft₂_right α g γ).symm := by
  rw [interchange_medial]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id, eqToHom_trans]

private lemma transport_eq_middle {A B : C} {f g : A ⟶ B} {a b c d : f ⟶ g}
    (ha : a = c) (hb : b = d) (u : a ⟶ b) (v : c ⟶ d)
    (h : eqToHom ha.symm ≫ u ≫ eqToHom hb = v) :
    u = eqToHom ha ≫ v ≫ eqToHom hb.symm := by
  subst ha hb; simpa using h

/-- Naturality of `interchange α` applied to `interchange β γ` on the right inside
`f ≫ g ≫ h ⟶ f' ≫ g' ≫ h'`. -/
lemma interchange_natural_interchangeLeft {A B D E : C}
    {f f' : A ⟶ B} (α : f ⟶ f')
    {g g' : B ⟶ D} (β : g ⟶ g')
    {h h' : D ⟶ E} (γ : h ⟶ h') :
    ((𝟙 (α ▷₂ (g ≫ h))) ·₃ (f' ◁₃ interchange β γ)) ≫
        interchange α ((g ◁₂ γ) ≫ (β ▷₂ h')) =
      interchange α ((β ▷₂ h) ≫ (g' ◁₂ γ)) ≫
        ((f ◁₃ interchange β γ) ·₃ (𝟙 (α ▷₂ (g' ≫ h')))) :=
  interchange_natural_right α (interchange β γ)

/-- Expanding `interchange α ((β ▷₂ h) ≫ (g' ◁₂ γ))` via `interchange_comp_right` yields the
ternary LHS factor `(χ(α, β ▷₂ h) ·₃ 𝟙) ≫ (𝟙 ·₃ χ(α, g' ◁₂ γ))` up to associativity. -/
lemma interchange_comp_interchangeLeft_lhs {A B D E : C}
    {f f' : A ⟶ B} (α : f ⟶ f')
    {g g' : B ⟶ D} (β : g ⟶ g')
    {h h' : D ⟶ E} (γ : h ⟶ h') :
    interchange α ((β ▷₂ h) ≫ (g' ◁₂ γ)) ≫
        ((f ◁₃ interchange β γ) ·₃ (𝟙 (α ▷₂ (g' ≫ h')))) =
      eqToHom (by rw [Sesquicategory.whiskerLeft_comp, Category.assoc]) ≫
        (interchange α (β ▷₂ h) ·₃ 𝟙 (f' ◁₂ g' ◁₂ γ)) ≫
        eqToHom (by simp only [Category.assoc]) ≫
        (𝟙 (f ◁₂ β ▷₂ h) ·₃ interchange α (g' ◁₂ γ)) ≫
        eqToHom (by rw [Sesquicategory.whiskerLeft_comp, Category.assoc]) ≫
        ((f ◁₃ interchange β γ) ·₃ (𝟙 (α ▷₂ (g' ≫ h')))) := by
  rw [interchange_comp_right]
  simp only [Category.assoc]

/-- Expanding `interchange α ((g ◁₂ γ) ≫ (β ▷₂ h'))` via `interchange_comp_right` yields
`(χ(α, g ◁₂ γ) ·₃ 𝟙) ≫ (𝟙 ·₃ χ(α, β ▷₂ h'))` up to associativity. -/
lemma interchange_comp_interchangeLeft_rhs {A B D E : C}
    {f f' : A ⟶ B} (α : f ⟶ f')
    {g g' : B ⟶ D} (β : g ⟶ g')
    {h h' : D ⟶ E} (γ : h ⟶ h') :
    ((𝟙 (α ▷₂ (g ≫ h))) ·₃ (f' ◁₃ interchange β γ)) ≫
        interchange α ((g ◁₂ γ) ≫ (β ▷₂ h')) =
      ((𝟙 (α ▷₂ (g ≫ h))) ·₃ (f' ◁₃ interchange β γ)) ≫
        eqToHom (by rw [Sesquicategory.whiskerLeft_comp]; simp only [Category.assoc]) ≫
        (interchange α (g ◁₂ γ) ·₃ 𝟙 (f' ◁₂ β ▷₂ h')) ≫
        eqToHom (by simp only [Category.assoc]) ≫
        (𝟙 (f ◁₂ g ◁₂ γ) ·₃ interchange α (β ▷₂ h')) ≫
        eqToHom (by rw [Sesquicategory.whiskerLeft_comp, Category.assoc]) := by
  rw [interchange_comp_right]

/-- **Yang–Baxter coherence theorem** in an `OplaxGrayCategory`: combining
`interchange_natural_interchangeLeft`, `interchange_comp_right`, and `interchange_whiskerRight`
identifies the two ternary reorderings of `α`, `β`, `γ` (with `g'` on the LHS middle factor and
`g` on the RHS middle factor). -/
theorem yang_baxter {A B D E : C}
    {f f' : A ⟶ B} (α : f ⟶ f')
    {g g' : B ⟶ D} (β : g ⟶ g')
    {h h' : D ⟶ E} (γ : h ⟶ h') :
    eqToHom (by rw [Sesquicategory.whiskerLeft_comp, Category.assoc]) ≫
        ((eqToHom (eqToHom_whiskerRight₂_interchange_src α β h) ≫
            ((𝟙 (eqToHom (Category.assoc f g h).symm)) ·₃
              (((interchange α β) ▷₃ h) ·₃ (𝟙 (eqToHom (Category.assoc f' g' h))))) ≫
            eqToHom (eqToHom_whiskerRight₂_interchange_tgt α β h)) ·₃
          𝟙 (f' ◁₂ g' ◁₂ γ)) ≫
        eqToHom (by simp only [Category.assoc]) ≫
        (𝟙 (f ◁₂ β ▷₂ h) ·₃ interchange α (g' ◁₂ γ)) ≫
        eqToHom (by rw [Sesquicategory.whiskerLeft_comp, Category.assoc]) ≫
        ((f ◁₃ interchange β γ) ·₃ 𝟙 (α ▷₂ (g' ≫ h'))) =
      ((𝟙 (α ▷₂ (g ≫ h))) ·₃ (f' ◁₃ interchange β γ)) ≫
        eqToHom (by rw [Sesquicategory.whiskerLeft_comp]; simp only [Category.assoc]) ≫
        (interchange α (g ◁₂ γ) ·₃ 𝟙 (f' ◁₂ β ▷₂ h')) ≫
        eqToHom (by simp only [Category.assoc]) ≫
        (𝟙 (f ◁₂ g ◁₂ γ) ·₃
          (eqToHom (eqToHom_whiskerRight₂_interchange_src α β h') ≫
            ((𝟙 (eqToHom (Category.assoc f g h').symm)) ·₃
              (((interchange α β) ▷₃ h') ·₃ (𝟙 (eqToHom (Category.assoc f' g' h'))))) ≫
            eqToHom (eqToHom_whiskerRight₂_interchange_tgt α β h'))) ≫
        eqToHom (by rw [Sesquicategory.whiskerLeft_comp, Category.assoc]) := by
  simp only [← interchange_whiskerRight]
  rw [← interchange_comp_interchangeLeft_lhs, ← interchange_comp_interchangeLeft_rhs]
  exact (interchange_natural_interchangeLeft α β γ).symm

@[simp]
lemma interchangeLeft_def {A B D E : C} (f : A ⟶ B) {g g' : B ⟶ D} {h h' : D ⟶ E}
    (β : g ⟶ g') (γ : h ⟶ h') :
    interchangeLeft f β γ =
      eqToHom (Sesquicategory.whiskerLeft_comp f (β ▷₂ h) (g' ◁₂ γ)).symm ≫
        (f ◁₃ interchange β γ) ≫
        eqToHom (Sesquicategory.whiskerLeft_comp f (g ◁₂ γ) (β ▷₂ h')) := rfl

@[simp]
lemma interchangeRight_def {A B D E : C} {f f' : A ⟶ B} {g g' : B ⟶ D}
    (α : f ⟶ f') (β : g ⟶ g') (h : D ⟶ E) :
    interchangeRight α β h =
      eqToHom (Sesquicategory.comp_whiskerRight (α ▷₂ g) (f' ◁₂ β) h).symm ≫
        (interchange α β ▷₃ h) ≫
        eqToHom (Sesquicategory.comp_whiskerRight (f ◁₂ β) (α ▷₂ g') h) := rfl

@[simp]
lemma interchangeMedial_def {A B D E : C} {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D)
    {h h' : D ⟶ E} (γ : h ⟶ h') :
    interchangeMedial α g γ = interchange (α ▷₂ g) γ := rfl

lemma medial_conj_src {A B D E : C}
    {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D) {h h' : D ⟶ E} (γ : h ⟶ h') :
    eqToHom (Category.assoc f g h).symm ≫
        (eqToHom (Category.assoc f g h) ≫ ((α ▷₂ (g ≫ h)) ≫ (f' ◁₂ (g ◁₂ γ))) ≫
          eqToHom (Category.assoc f' g h').symm) ≫
        eqToHom (Category.assoc f' g h') =
      (α ▷₂ (g ≫ h)) ≫ (f' ◁₂ (g ◁₂ γ)) := by
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id]

lemma medial_conj_tgt {A B D E : C}
    {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D) {h h' : D ⟶ E} (γ : h ⟶ h') :
    eqToHom (Category.assoc f g h).symm ≫
        (eqToHom (Category.assoc f g h) ≫ ((f ◁₂ (g ◁₂ γ)) ≫ (α ▷₂ (g ≫ h'))) ≫
          eqToHom (Category.assoc f' g h').symm) ≫
        eqToHom (Category.assoc f' g h') =
      (f ◁₂ (g ◁₂ γ)) ≫ (α ▷₂ (g ≫ h')) := by
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id]

private lemma medial_conj_cancel {A B : C} {u₁ u₂ v₁ v₂ : A ⟶ B}
    (p₁ : u₁ = u₂) (p₂ : v₁ = v₂) {α β : u₂ ⟶ v₁} (Γ : α ⟶ β)
    (h₁ : eqToHom p₁.symm ≫ (eqToHom p₁ ≫ α ≫ eqToHom p₂) ≫ eqToHom p₂.symm = α)
    (h₂ : eqToHom p₁.symm ≫ (eqToHom p₁ ≫ β ≫ eqToHom p₂) ≫ eqToHom p₂.symm = β) :
    (𝟙 (eqToHom p₁.symm)) ·₃ (((𝟙 (eqToHom p₁)) ·₃ (Γ ·₃ (𝟙 (eqToHom p₂)))) ·₃
        (𝟙 (eqToHom p₂.symm))) =
      eqToHom h₁ ≫ Γ ≫ eqToHom h₂.symm := by
  cases p₁; cases p₂
  simp only [eqToHom_refl, BoxCategory.hComp₃_id_left, BoxCategory.hComp₃_id_right,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Rewriting `interchange α (g ◁₂ γ)` directly as a conjugate of `interchangeMedial α g γ`. -/
lemma interchange_eq_medial_conjugate {A B D E : C}
    {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D) {h h' : D ⟶ E} (γ : h ⟶ h') :
    interchange α (g ◁₂ γ) =
      eqToHom (medial_conj_src α g γ).symm ≫
        ((𝟙 (eqToHom (Category.assoc f g h).symm)) ·₃
          ((eqToHom (eqToHom_whiskerRight₂_left α g γ).symm ≫
              interchangeMedial α g γ ≫
              eqToHom (eqToHom_whiskerLeft₂_right α g γ).symm) ·₃
            (𝟙 (eqToHom (Category.assoc f' g h'))))) ≫
        eqToHom (medial_conj_tgt α g γ) := by
  have hw := interchange_whiskerRight_eq_medial α g γ
  rw [← interchangeMedial_def] at hw
  have hm := congrArg
    (fun x : eqToHom (Category.assoc f g h) ≫ ((α ▷₂ (g ≫ h)) ≫ (f' ◁₂ (g ◁₂ γ))) ≫
          eqToHom (Category.assoc f' g h').symm ⟶
        eqToHom (Category.assoc f g h) ≫ ((f ◁₂ (g ◁₂ γ)) ≫ (α ▷₂ (g ≫ h'))) ≫
          eqToHom (Category.assoc f' g h').symm =>
      (𝟙 (eqToHom (Category.assoc f g h).symm)) ·₃
        (x ·₃ (𝟙 (eqToHom (Category.assoc f' g h')))))
    hw
  have hs :
      eqToHom (Category.assoc f g h).symm ≫
        (eqToHom (Category.assoc f g h) ≫ ((α ▷₂ (g ≫ h)) ≫ (f' ◁₂ (g ◁₂ γ))) ≫
          eqToHom (Category.assoc f' g h').symm) ≫
        eqToHom (Category.assoc f' g h') =
      (α ▷₂ (g ≫ h)) ≫ (f' ◁₂ (g ◁₂ γ)) := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans, Category.comp_id]
  have ht :
      eqToHom (Category.assoc f g h).symm ≫
        (eqToHom (Category.assoc f g h) ≫ ((f ◁₂ (g ◁₂ γ)) ≫ (α ▷₂ (g ≫ h'))) ≫
          eqToHom (Category.assoc f' g h').symm) ≫
        eqToHom (Category.assoc f' g h') =
      (f ◁₂ (g ◁₂ γ)) ≫ (α ▷₂ (g ≫ h')) := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans, Category.comp_id]
  rw [medial_conj_cancel (Category.assoc f g h) (Category.assoc f' g h').symm
    (interchange α (g ◁₂ γ)) hs ht] at hm
  have hm' := congrArg (fun u => eqToHom (medial_conj_src α g γ).symm ≫
    u ≫ eqToHom (medial_conj_tgt α g γ)) hm
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id] using hm'

/-- **Medial form of Yang–Baxter coherence**: substituting `interchange α (g' ◁₂ γ)` and
`interchange α (g ◁₂ γ)` via `interchange_eq_medial_conjugate` into `yang_baxter` expresses
the middle interchangers in terms of `interchangeMedial α g' γ` (LHS) and
`interchangeMedial α g γ` (RHS). -/
lemma yang_baxter_medial {A B D E : C}
    {f f' : A ⟶ B} (α : f ⟶ f')
    {g g' : B ⟶ D} (β : g ⟶ g')
    {h h' : D ⟶ E} (γ : h ⟶ h') :
    eqToHom (by rw [Sesquicategory.whiskerLeft_comp, Category.assoc]) ≫
        ((eqToHom (eqToHom_whiskerRight₂_interchange_src α β h) ≫
            ((𝟙 (eqToHom (Category.assoc f g h).symm)) ·₃
              (((interchange α β) ▷₃ h) ·₃ (𝟙 (eqToHom (Category.assoc f' g' h))))) ≫
            eqToHom (eqToHom_whiskerRight₂_interchange_tgt α β h)) ·₃
          𝟙 (f' ◁₂ g' ◁₂ γ)) ≫
        eqToHom (by simp only [Category.assoc]) ≫
        (𝟙 (f ◁₂ β ▷₂ h) ·₃
          (eqToHom (medial_conj_src α g' γ).symm ≫
            ((𝟙 (eqToHom (Category.assoc f g' h).symm)) ·₃
              ((eqToHom (eqToHom_whiskerRight₂_left α g' γ).symm ≫
                  interchangeMedial α g' γ ≫
                  eqToHom (eqToHom_whiskerLeft₂_right α g' γ).symm) ·₃
                (𝟙 (eqToHom (Category.assoc f' g' h'))))) ≫
            eqToHom (medial_conj_tgt α g' γ))) ≫
        eqToHom (by rw [Sesquicategory.whiskerLeft_comp, Category.assoc]) ≫
        ((f ◁₃ interchange β γ) ·₃ 𝟙 (α ▷₂ (g' ≫ h'))) =
      ((𝟙 (α ▷₂ (g ≫ h))) ·₃ (f' ◁₃ interchange β γ)) ≫
        eqToHom (by rw [Sesquicategory.whiskerLeft_comp]; simp only [Category.assoc]) ≫
        ((eqToHom (medial_conj_src α g γ).symm ≫
          ((𝟙 (eqToHom (Category.assoc f g h).symm)) ·₃
            ((eqToHom (eqToHom_whiskerRight₂_left α g γ).symm ≫
                interchangeMedial α g γ ≫
                eqToHom (eqToHom_whiskerLeft₂_right α g γ).symm) ·₃
              (𝟙 (eqToHom (Category.assoc f' g h'))))) ≫
          eqToHom (medial_conj_tgt α g γ)) ·₃ 𝟙 (f' ◁₂ β ▷₂ h')) ≫
        eqToHom (by simp only [Category.assoc]) ≫
        (𝟙 (f ◁₂ g ◁₂ γ) ·₃
          (eqToHom (eqToHom_whiskerRight₂_interchange_src α β h') ≫
            ((𝟙 (eqToHom (Category.assoc f g h').symm)) ·₃
              (((interchange α β) ▷₃ h') ·₃ (𝟙 (eqToHom (Category.assoc f' g' h'))))) ≫
            eqToHom (eqToHom_whiskerRight₂_interchange_tgt α β h'))) ≫
        eqToHom (by rw [Sesquicategory.whiskerLeft_comp, Category.assoc]) := by
  rw [← interchange_eq_medial_conjugate α g' γ, ← interchange_eq_medial_conjugate α g γ]
  exact yang_baxter α β γ

end YangBaxterAndTernary

end OplaxGrayCategory

end CategoryTheory
