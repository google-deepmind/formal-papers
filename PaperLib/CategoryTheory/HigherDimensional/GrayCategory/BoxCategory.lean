module

public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.Sesquicategory

/-!
# Box-Categories

Formalizes **box-categories** in the sense of Street and Morehouse: a sesquicategory of $0$-cells,
$1$-cells, and $2$-cells enriched with $3$-cells (globes between parallel $2$-cells) carrying:

1. Vertical composition of $3$-cells along $2$-cells (`Category (α ⟶ α')` via `cellHomCategory`,
   eq. `(strict 3-cell composition)`).
2. Horizontal composition of $3$-cells along $1$-cells (`hComp₃`, `·₃`), forming a strict category
   on `(f, Γ)` for each pair of $0$-cells `A, B : C` (`hComp₃_id_left`, `hComp₃_id_right`,
   `hComp₃_assoc`, eq. `(strict 3-cell horizontal composition)`), preserving identities
   (`hComp₃_id`), and satisfying middle-four exchange with vertical $3$-cell composition
   (`middle_four_exchange₃`, eq. `(3-cell exchange law)`).
3. Left and right $1$-cell whiskering of $3$-cells (`◁₃`, `▷₃`) satisfying functoriality in both
   vertical and horizontal $3$-cell composition (eq. `(3-whiskering functoriality)`), whiskering
   algebra laws with `eqToHom` along $1$-cell units and associativity (eq.
   `(3-cell whiskering algebra laws)`), and the $3$-whiskering bialgebra law (eq.
   `(3-cell whiskering bialgebra law)`).
4. **Hom $2$-categories (`BoxCategory.homTwoCategory`)**: for each pair of $0$-cells `A, B : C`,
   the $1$-cells `A ⟶ B`, $2$-cells, and $3$-cells form a `TwoCategory` (defined as an
   `@[instance_reducible] def` to avoid an instance diamond with `Sesquicategory.homCategory`),
   together with concrete `[Nontrivial]` models (`BoxCategory.ofTwoCategory`,
   `BoxCategory.NonStrictTwoCatBox`, and `BoxCategory.not_twoCategory_nonStrictTwoCatBox`)
   witnessing that box-categories strictly generalize $2$-categories.

## Main declarations

- `CategoryTheory.BoxCategory`, `CategoryTheory.BoxCategory.hComp₃`,
  `CategoryTheory.BoxCategory.whiskerLeft₃`, `CategoryTheory.BoxCategory.whiskerRight₃`.
- `CategoryTheory.BoxCategory.hComp₃_id_left`, `CategoryTheory.BoxCategory.hComp₃_id_right`,
  `CategoryTheory.BoxCategory.hComp₃_assoc`, `CategoryTheory.BoxCategory.middle_four_exchange₃`,
  `CategoryTheory.BoxCategory.whiskerLeft₃_hComp₃`,
  `CategoryTheory.BoxCategory.whiskerRight₃_hComp₃`.
- `CategoryTheory.BoxCategory.homTwoCategory`, `CategoryTheory.BoxCategory.ofTwoCategory`.
- `CategoryTheory.BoxCategory.NonStrictTwoCatBox`,
  `CategoryTheory.BoxCategory.not_twoCategory_nonStrictTwoCatBox`.

## References

* Edward Morehouse, *$2$-Categories from a Gray Perspective*, arXiv:2203.08783 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open scoped Sesquicategory

universe w₃ w₂ v u

/-- A **box-category** is a sesquicategory equipped with $3$-cells (globes between parallel
$2$-cells), strict vertical and horizontal $3$-cell compositions satisfying middle-four exchange,
and functorial left/right $1$-cell whiskerings of $3$-cells satisfying algebra and bialgebra
laws. -/
class BoxCategory (C : Type u) extends Sesquicategory.{w₂, v} C where
  /-- Vertical category structure on $2$-cells `f ⟶ f'` with $3$-cells as morphisms. -/
  cellHomCategory : ∀ {A B : C} (f f' : A ⟶ B), Category.{w₃} (f ⟶ f') := by infer_instance
  /-- Horizontal composition of $3$-cells along $1$-cells:
  `Γ ·₃ Δ : α ≫ β ⟶ α' ≫ β'` for `Γ : α ⟶ α'` and `Δ : β ⟶ β'`. -/
  hComp₃ {A B : C} {f f' f'' : A ⟶ B} {α α' : f ⟶ f'} {β β' : f' ⟶ f''}
    (Γ : α ⟶ α') (Δ : β ⟶ β') : α ≫ β ⟶ α' ≫ β'
  /-- Left $1$-cell whiskering of a $3$-cell: `f ◁₃ Φ : f ◁₂ γ ⟶ f ◁₂ γ'`. -/
  whiskerLeft₃ {A B D : C} (f : A ⟶ B) {g g' : B ⟶ D} {γ γ' : g ⟶ g'} (Φ : γ ⟶ γ') :
    f ◁₂ γ ⟶ f ◁₂ γ'
  /-- Right $1$-cell whiskering of a $3$-cell: `Γ ▷₃ g : α ▷₂ g ⟶ α' ▷₂ g`. -/
  whiskerRight₃ {A B D : C} {f f' : A ⟶ B} {α α' : f ⟶ f'} (Γ : α ⟶ α') (g : B ⟶ D) :
    α ▷₂ g ⟶ α' ▷₂ g
  /-- Horizontal composition preserves identity $3$-cells. -/
  hComp₃_id :
    ∀ {A B : C} {f f' f'' : A ⟶ B} (α : f ⟶ f') (β : f' ⟶ f''),
      hComp₃ (𝟙 α) (𝟙 β) = 𝟙 (α ≫ β) := by cat_disch
  /-- Left unit law for horizontal composition of $3$-cells. -/
  hComp₃_id_left :
    ∀ {A B : C} {f f' : A ⟶ B} {α α' : f ⟶ f'} (Γ : α ⟶ α'),
      hComp₃ (𝟙 (𝟙 f)) Γ =
        eqToHom (Category.id_comp α) ≫ Γ ≫ eqToHom (Category.id_comp α').symm := by cat_disch
  /-- Right unit law for horizontal composition of $3$-cells. -/
  hComp₃_id_right :
    ∀ {A B : C} {f f' : A ⟶ B} {α α' : f ⟶ f'} (Γ : α ⟶ α'),
      hComp₃ Γ (𝟙 (𝟙 f')) =
        eqToHom (Category.comp_id α) ≫ Γ ≫ eqToHom (Category.comp_id α').symm := by cat_disch
  /-- Associativity for horizontal composition of $3$-cells. -/
  hComp₃_assoc :
    ∀ {A B : C} {f f' f'' f''' : A ⟶ B}
      {α α' : f ⟶ f'} {β β' : f' ⟶ f''} {γ γ' : f'' ⟶ f'''}
      (Γ : α ⟶ α') (Δ : β ⟶ β') (Λ : γ ⟶ γ'),
      hComp₃ (hComp₃ Γ Δ) Λ =
        eqToHom (Category.assoc α β γ) ≫ hComp₃ Γ (hComp₃ Δ Λ) ≫
          eqToHom (Category.assoc α' β' γ').symm := by cat_disch
  /-- Middle-four exchange law between vertical and horizontal $3$-cell composition. -/
  middle_four_exchange₃ :
    ∀ {A B : C} {f f' f'' : A ⟶ B}
      {α α' α'' : f ⟶ f'} {β β' β'' : f' ⟶ f''}
      (Γ : α ⟶ α') (Φ : α' ⟶ α'') (Δ : β ⟶ β') (Ψ : β' ⟶ β''),
      hComp₃ (Γ ≫ Φ) (Δ ≫ Ψ) = hComp₃ Γ Δ ≫ hComp₃ Φ Ψ := by cat_disch
  /-- Right $3$-whiskering preserves vertical identity $3$-cells. -/
  id_whiskerRight₃ :
    ∀ {A B D : C} {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D),
      whiskerRight₃ (𝟙 α) g = 𝟙 (α ▷₂ g) := by cat_disch
  /-- Left $3$-whiskering preserves vertical identity $3$-cells. -/
  whiskerLeft₃_id :
    ∀ {A B D : C} (f : A ⟶ B) {g g' : B ⟶ D} (β : g ⟶ g'),
      whiskerLeft₃ f (𝟙 β) = 𝟙 (f ◁₂ β) := by cat_disch
  /-- Right $3$-whiskering preserves vertical composition of $3$-cells. -/
  comp_whiskerRight₃ :
    ∀ {A B D : C} {f f' : A ⟶ B} {α α' α'' : f ⟶ f'}
      (Γ : α ⟶ α') (Γ' : α' ⟶ α'') (g : B ⟶ D),
      whiskerRight₃ (Γ ≫ Γ') g = whiskerRight₃ Γ g ≫ whiskerRight₃ Γ' g := by cat_disch
  /-- Left $3$-whiskering preserves vertical composition of $3$-cells. -/
  whiskerLeft₃_comp :
    ∀ {A B D : C} (f : A ⟶ B) {g g' : B ⟶ D} {γ γ' γ'' : g ⟶ g'}
      (Φ : γ ⟶ γ') (Φ' : γ' ⟶ γ''),
      whiskerLeft₃ f (Φ ≫ Φ') = whiskerLeft₃ f Φ ≫ whiskerLeft₃ f Φ' := by cat_disch
  /-- Right $3$-whiskering preserves horizontal composition of $3$-cells. -/
  whiskerRight₃_hComp₃ :
    ∀ {A B D : C} {f f' f'' : A ⟶ B} {α α' : f ⟶ f'} {β β' : f' ⟶ f''}
      (Γ : α ⟶ α') (Δ : β ⟶ β') (g : B ⟶ D),
      whiskerRight₃ (hComp₃ Γ Δ) g =
        eqToHom (Sesquicategory.comp_whiskerRight α β g) ≫
          hComp₃ (whiskerRight₃ Γ g) (whiskerRight₃ Δ g) ≫
          eqToHom (Sesquicategory.comp_whiskerRight α' β' g).symm := by cat_disch
  /-- Left $3$-whiskering preserves horizontal composition of $3$-cells. -/
  whiskerLeft₃_hComp₃ :
    ∀ {A B D : C} (f : A ⟶ B) {g g' g'' : B ⟶ D} {γ γ' : g ⟶ g'} {δ δ' : g' ⟶ g''}
      (Φ : γ ⟶ γ') (Ψ : δ ⟶ δ'),
      whiskerLeft₃ f (hComp₃ Φ Ψ) =
        eqToHom (Sesquicategory.whiskerLeft_comp f γ δ) ≫
          hComp₃ (whiskerLeft₃ f Φ) (whiskerLeft₃ f Ψ) ≫
          eqToHom (Sesquicategory.whiskerLeft_comp f γ' δ').symm := by cat_disch
  /-- Right $3$-whiskering by an identity $1$-cell acts as identity up to `whiskerRight_id`. -/
  whiskerRight₃_id :
    ∀ {A B : C} {f f' : A ⟶ B} {α α' : f ⟶ f'} (Γ : α ⟶ α'),
      whiskerRight₃ Γ (𝟙 B) =
        eqToHom (Sesquicategory.whiskerRight_id α) ≫
          hComp₃ (𝟙 (eqToHom (Category.comp_id f)))
            (hComp₃ Γ (𝟙 (eqToHom (Category.comp_id f').symm))) ≫
          eqToHom (Sesquicategory.whiskerRight_id α').symm := by cat_disch
  /-- Left $3$-whiskering by an identity $1$-cell acts as identity up to `id_whiskerLeft`. -/
  id_whiskerLeft₃ :
    ∀ {A B : C} {f f' : A ⟶ B} {α α' : f ⟶ f'} (Γ : α ⟶ α'),
      whiskerLeft₃ (𝟙 A) Γ =
        eqToHom (Sesquicategory.id_whiskerLeft α) ≫
          hComp₃ (𝟙 (eqToHom (Category.id_comp f)))
            (hComp₃ Γ (𝟙 (eqToHom (Category.id_comp f').symm))) ≫
          eqToHom (Sesquicategory.id_whiskerLeft α').symm := by cat_disch
  /-- Right $3$-whiskering by a composite $1$-cell agrees with iterated right $3$-whiskering. -/
  whiskerRight₃_comp :
    ∀ {A B D E : C} {f f' : A ⟶ B} {α α' : f ⟶ f'} (Γ : α ⟶ α') (g : B ⟶ D) (h : D ⟶ E),
      whiskerRight₃ Γ (g ≫ h) =
        eqToHom (Sesquicategory.whiskerRight_comp α g h) ≫
          hComp₃ (𝟙 (eqToHom (Category.assoc f g h).symm))
            (hComp₃ (whiskerRight₃ (whiskerRight₃ Γ g) h)
              (𝟙 (eqToHom (Category.assoc f' g h)))) ≫
          eqToHom (Sesquicategory.whiskerRight_comp α' g h).symm := by cat_disch
  /-- Left $3$-whiskering by a composite $1$-cell agrees with iterated left $3$-whiskering. -/
  comp_whiskerLeft₃ :
    ∀ {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) {h h' : D ⟶ E} {γ γ' : h ⟶ h'} (Λ : γ ⟶ γ'),
      whiskerLeft₃ (f ≫ g) Λ =
        eqToHom (Sesquicategory.comp_whiskerLeft f g γ) ≫
          hComp₃ (𝟙 (eqToHom (Category.assoc f g h)))
            (hComp₃ (whiskerLeft₃ f (whiskerLeft₃ g Λ))
              (𝟙 (eqToHom (Category.assoc f g h').symm))) ≫
          eqToHom (Sesquicategory.comp_whiskerLeft f g γ').symm := by cat_disch
  /-- Bialgebra compatibility between left and right $3$-whiskering. -/
  whisker_assoc₃ :
    ∀ {A B D E : C} (f : A ⟶ B) {g g' : B ⟶ D} {β β' : g ⟶ g'} (Δ : β ⟶ β') (h : D ⟶ E),
      whiskerRight₃ (whiskerLeft₃ f Δ) h =
        eqToHom (Sesquicategory.whisker_assoc f β h) ≫
          hComp₃ (𝟙 (eqToHom (Category.assoc f g h)))
            (hComp₃ (whiskerLeft₃ f (whiskerRight₃ Δ h))
              (𝟙 (eqToHom (Category.assoc f g' h).symm))) ≫
          eqToHom (Sesquicategory.whisker_assoc f β' h).symm := by cat_disch

namespace BoxCategory

attribute [instance_reducible, instance 90] cellHomCategory

@[inherit_doc] scoped infixl:75 " ·₃ " => BoxCategory.hComp₃
@[inherit_doc] scoped infixr:81 " ◁₃ " => BoxCategory.whiskerLeft₃
@[inherit_doc] scoped infixl:81 " ▷₃ " => BoxCategory.whiskerRight₃

attribute [simp]
  hComp₃_id hComp₃_id_left hComp₃_id_right hComp₃_assoc middle_four_exchange₃
  id_whiskerRight₃ whiskerLeft₃_id comp_whiskerRight₃ whiskerLeft₃_comp
  whiskerRight₃_hComp₃ whiskerLeft₃_hComp₃

attribute [reassoc]
  hComp₃_id hComp₃_id_left hComp₃_id_right hComp₃_assoc middle_four_exchange₃
  id_whiskerRight₃ whiskerLeft₃_id comp_whiskerRight₃ whiskerLeft₃_comp
  whiskerRight₃_hComp₃ whiskerLeft₃_hComp₃

section BasicLemmas

variable {C : Type u} [BoxCategory.{w₃, w₂, v} C]

/-- Left $3$-whiskering of an equality `eqToHom`. -/
lemma whiskerLeft₃_eqToHom {A B D : C} (f : A ⟶ B) {g g' : B ⟶ D} {γ γ' : g ⟶ g'}
    (h : γ = γ') :
    f ◁₃ (eqToHom h) = eqToHom (congrArg (f ◁₂ ·) h) := by
  cases h; simp

/-- Right $3$-whiskering of an equality `eqToHom`. -/
lemma whiskerRight₃_eqToHom {A B D : C} {f f' : A ⟶ B} {α α' : f ⟶ f'} (h : α = α')
    (g : B ⟶ D) :
    (eqToHom h) ▷₃ g = eqToHom (congrArg (· ▷₂ g) h) := by
  cases h; simp

/-- Horizontal $3$-cell composition of `eqToHom`s reduces to `eqToHom` along `congrArg₂ (· ≫ ·)`. -/
lemma eqToHom_hComp₃_eqToHom {A B : C} {f f' f'' : A ⟶ B} {α α' : f ⟶ f'} {β β' : f' ⟶ f''}
    (h₁ : α = α') (h₂ : β = β') :
    (eqToHom h₁) ·₃ (eqToHom h₂) = eqToHom (congrArg₂ (· ≫ ·) h₁ h₂) := by
  cases h₁; cases h₂; simp

/-- Right $3$-whiskering on `A ⟶ B` as a functor on vertical hom-categories
`(f ⟶ f') ⥤ (f ≫ g ⟶ f' ≫ g)`. -/
@[simps]
def whiskerRight₃Functor {A B D : C} {f f' : A ⟶ B} (g : B ⟶ D) :
    (f ⟶ f') ⥤ (f ≫ g ⟶ f' ≫ g) where
  obj α := α ▷₂ g
  map Γ := Γ ▷₃ g

/-- Left $3$-whiskering on `B ⟶ D` as a functor on vertical hom-categories
`(g ⟶ g') ⥤ (f ≫ g ⟶ f ≫ g')`. -/
@[simps]
def whiskerLeft₃Functor {A B D : C} (f : A ⟶ B) {g g' : B ⟶ D} :
    (g ⟶ g') ⥤ (f ≫ g ⟶ f ≫ g') where
  obj β := f ◁₂ β
  map Φ := f ◁₃ Φ

/-- Horizontal whiskering of a $3$-cell on the left by a $2$-cell: `α ·₃⁻ Δ := (𝟙 α) ·₃ Δ`. -/
abbrev hWhiskerLeft₃ {A B : C} {f f' f'' : A ⟶ B} (α : f ⟶ f') {β β' : f' ⟶ f''}
    (Δ : β ⟶ β') : α ≫ β ⟶ α ≫ β' :=
  (𝟙 α) ·₃ Δ

/-- Horizontal whiskering of a $3$-cell on the right by a $2$-cell: `Γ ·₃⁺ β := Γ ·₃ (𝟙 β)`. -/
abbrev hWhiskerRight₃ {A B : C} {f f' f'' : A ⟶ B} {α α' : f ⟶ f'} (Γ : α ⟶ α')
    (β : f' ⟶ f'') : α ≫ β ⟶ α' ≫ β :=
  Γ ·₃ (𝟙 β)

/-- Interchange law inside the hom $2$-category `(A ⟶ B)`:
`(Γ ·₃ 𝟙 β) ≫ (𝟙 α' ·₃ Δ) = (𝟙 α ·₃ Δ) ≫ (Γ ·₃ 𝟙 β')` (both equal `Γ ·₃ Δ`). -/
private lemma hom_whisker_exchange {A B : C} {f f' f'' : A ⟶ B}
    {α α' : f ⟶ f'} {β β' : f' ⟶ f''} (Γ : α ⟶ α') (Δ : β ⟶ β') :
    (Γ ·₃ (𝟙 β)) ≫ ((𝟙 α') ·₃ Δ) = ((𝟙 α) ·₃ Δ) ≫ (Γ ·₃ (𝟙 β')) := by
  calc
    (Γ ·₃ (𝟙 β)) ≫ ((𝟙 α') ·₃ Δ)
        = (Γ ≫ 𝟙 α') ·₃ (𝟙 β ≫ Δ) := (middle_four_exchange₃ Γ (𝟙 α') (𝟙 β) Δ).symm
    _ = Γ ·₃ Δ := by simp
    _ = (𝟙 α ≫ Γ) ·₃ (Δ ≫ 𝟙 β') := by simp
    _ = ((𝟙 α) ·₃ Δ) ≫ (Γ ·₃ (𝟙 β')) := middle_four_exchange₃ (𝟙 α) Γ Δ (𝟙 β')

/-- Every horizontal $3$-cell composite decomposes into whiskered $3$-cells inside `(A ⟶ B)`. -/
private lemma hComp₃_eq_whisker {A B : C} {f f' f'' : A ⟶ B}
    {α α' : f ⟶ f'} {β β' : f' ⟶ f''} (Γ : α ⟶ α') (Δ : β ⟶ β') :
    Γ ·₃ Δ = (Γ ·₃ (𝟙 β)) ≫ ((𝟙 α') ·₃ Δ) := by
  calc
    Γ ·₃ Δ = (Γ ≫ 𝟙 α') ·₃ (𝟙 β ≫ Δ) := by simp
    _ = (Γ ·₃ (𝟙 β)) ≫ ((𝟙 α') ·₃ Δ) := middle_four_exchange₃ Γ (𝟙 α') (𝟙 β) Δ

private lemma homTwoCategory_id_whiskerLeft {A B : C} {f g : A ⟶ B} {α β : f ⟶ g}
    (Γ : α ⟶ β) :
    hWhiskerLeft₃ (𝟙 f) Γ =
      eqToHom (Category.id_comp α) ≫ Γ ≫ eqToHom (Category.id_comp β).symm :=
  hComp₃_id_left Γ

private lemma homTwoCategory_whiskerRight_id {A B : C} {f g : A ⟶ B} {α β : f ⟶ g}
    (Γ : α ⟶ β) :
    hWhiskerRight₃ Γ (𝟙 g) =
      eqToHom (Category.comp_id α) ≫ Γ ≫ eqToHom (Category.comp_id β).symm :=
  hComp₃_id_right Γ

private lemma homTwoCategory_comp_whiskerLeft {A B : C} {f f' f'' f''' : A ⟶ B}
    (α : f ⟶ f') (β : f' ⟶ f'') {γ γ' : f'' ⟶ f'''} (Λ : γ ⟶ γ') :
    hWhiskerLeft₃ (α ≫ β) Λ =
      eqToHom (Category.assoc α β γ) ≫ hWhiskerLeft₃ α (hWhiskerLeft₃ β Λ) ≫
        eqToHom (Category.assoc α β γ').symm := by
  simpa [hWhiskerLeft₃] using hComp₃_assoc (𝟙 α) (𝟙 β) Λ

private lemma homTwoCategory_whiskerRight_comp {A B : C} {f f' f'' f''' : A ⟶ B}
    {α α' : f ⟶ f'} (Γ : α ⟶ α') (β : f' ⟶ f'') (γ : f'' ⟶ f''') :
    hWhiskerRight₃ Γ (β ≫ γ) =
      eqToHom (Category.assoc α β γ).symm ≫ hWhiskerRight₃ (hWhiskerRight₃ Γ β) γ ≫
        eqToHom (Category.assoc α' β γ) := by
  simp [hWhiskerRight₃, Category.assoc]

private lemma homTwoCategory_whisker_assoc {A B : C} {f f' f'' f''' : A ⟶ B}
    (α : f ⟶ f') {β β' : f' ⟶ f''} (Δ : β ⟶ β') (γ : f'' ⟶ f''') :
    hWhiskerRight₃ (hWhiskerLeft₃ α Δ) γ =
      eqToHom (Category.assoc α β γ) ≫ hWhiskerLeft₃ α (hWhiskerRight₃ Δ γ) ≫
        eqToHom (Category.assoc α β' γ).symm := by
  simp [hWhiskerLeft₃, hWhiskerRight₃]

/-- For every pair of $0$-cells `A, B : C` in a box-category, the hom-category `A ⟶ B`
carries a canonical `TwoCategory` structure whose $2$-cells are $3$-cells of `C` and whose
$2$-cell whiskerings are horizontal whiskerings `hWhiskerLeft₃` and `hWhiskerRight₃`. -/
@[instance_reducible]
def homTwoCategory (A B : C) : TwoCategory.{w₃, w₂} (A ⟶ B) where
  toCategory := Sesquicategory.homCategory A B
  homCategory f g := cellHomCategory f g
  whiskerLeft := @fun {_ _ _} α {_ _} Δ => hWhiskerLeft₃ α Δ
  whiskerRight := @fun {_ _ _ _ _} Γ β => hWhiskerRight₃ Γ β
  whiskerLeft_id := @fun {_ _ _} α β => hComp₃_id α β
  whiskerLeft_comp := @fun {_ _ _} α {_ _ _} Δ₁ Δ₂ => by
    calc
      (𝟙 α) ·₃ (Δ₁ ≫ Δ₂) = (𝟙 α ≫ 𝟙 α) ·₃ (Δ₁ ≫ Δ₂) := by rw [Category.id_comp]
      _ = ((𝟙 α) ·₃ Δ₁) ≫ ((𝟙 α) ·₃ Δ₂) := middle_four_exchange₃ (𝟙 α) (𝟙 α) Δ₁ Δ₂
  id_whiskerRight := @fun {_ _ _} α β => hComp₃_id α β
  comp_whiskerRight := @fun {_ _ _ _ _ _} Γ₁ Γ₂ β => by
    calc
      (Γ₁ ≫ Γ₂) ·₃ (𝟙 β) = (Γ₁ ≫ Γ₂) ·₃ (𝟙 β ≫ 𝟙 β) := by rw [Category.id_comp]
      _ = (Γ₁ ·₃ (𝟙 β)) ≫ (Γ₂ ·₃ (𝟙 β)) := middle_four_exchange₃ Γ₁ Γ₂ (𝟙 β) (𝟙 β)
  id_whiskerLeft := @fun {_ _ _ _} Γ => by exact homTwoCategory_id_whiskerLeft Γ
  whiskerRight_id := @fun {_ _ _ _} Γ => by exact homTwoCategory_whiskerRight_id Γ
  comp_whiskerLeft := @fun {_ _ _ _} α β {_ _} Λ => by exact homTwoCategory_comp_whiskerLeft α β Λ
  whiskerRight_comp := @fun {_ _ _ _ _ _} Γ β γ => by exact homTwoCategory_whiskerRight_comp Γ β γ
  whisker_assoc := @fun {_ _ _ _} α {_ _} Δ γ => by exact homTwoCategory_whisker_assoc α Δ γ
  whisker_exchange := @fun {_ _ _ _ _ _ _} Γ Δ => by exact hom_whisker_exchange Γ Δ

end BasicLemmas

section DiscreteModel

/-- Promote any `Sesquicategory` to a locally discrete `BoxCategory` whose $3$-cells are
equality witnesses `EqThreeCell α α'` between parallel $2$-cells. -/
inductive EqThreeCell {C : Type u} [Sesquicategory.{w₂, v} C]
    {A B : C} {f f' : A ⟶ B} (α α' : f ⟶ f') : Type w₃
  | refl (h : α = α') : EqThreeCell α α'

namespace EqThreeCell

variable {C : Type u} [Sesquicategory.{w₂, v} C]

/-- Vertical `Category` instance on `f ⟶ f'` with equality witnesses `EqThreeCell` as
morphisms. Marked `@[instance_reducible]` (not a global `instance`) to avoid overlapping with
`BoxCategory.cellHomCategory` for arbitrary `[BoxCategory C]`. -/
@[instance_reducible]
def instCategory {A B : C} (f f' : A ⟶ B) : Category.{w₃} (f ⟶ f') where
  Hom α α' := EqThreeCell.{w₃} α α'
  id _ := .refl rfl
  comp {_ _ _} | .refl h₁, .refl h₂ => .refl (h₁.trans h₂)

/-- Every `Sesquicategory` promotes to a locally discrete `BoxCategory` with equality $3$-cells. -/
@[instance_reducible]
def ofSesquicategory (C : Type u) [Sesquicategory.{w₂, v} C] :
    BoxCategory.{w₃, w₂, v} C where
  toSesquicategory := inferInstance
  cellHomCategory {_ _} f f' := instCategory f f'
  hComp₃ := @fun {_ _ _ _ _ _ _ _ _} Γ Δ => match Γ, Δ with
    | .refl h₁, .refl h₂ => .refl (congrArg₂ (· ≫ ·) h₁ h₂)
  whiskerLeft₃ := @fun {_ _ _} f {_ _ _ _} Φ => match Φ with
    | .refl h => .refl (congrArg (f ◁₂ ·) h)
  whiskerRight₃ := @fun {_ _ _ _ _ _ _} Γ g => match Γ with
    | .refl h => .refl (congrArg (· ▷₂ g) h)

/-- Every `TwoCategory` promotes to a locally discrete `BoxCategory` with equality $3$-cells. -/
@[instance_reducible]
def ofTwoCategory (C : Type u) [TwoCategory.{w₂, v} C] :
    BoxCategory.{w₃, w₂, v} C :=
  ofSesquicategory C

end EqThreeCell

/-- A concrete `[Nontrivial]` box-category whose underlying sesquicategory has $3$-element
non-commutative $2$-cell monoid `{id, left, right}` (from `Sesquicategory.NonInterchangeSesqui`)
and equality $3$-cells, witnessing that `BoxCategory` strictly generalizes `TwoCategory`. -/
abbrev NonStrictTwoCatBox : Type := Sesquicategory.NonInterchangeSesqui

/-- Canonical `BoxCategory` instance on `NonStrictTwoCatBox`. -/
instance instBoxCategoryNonStrictTwoCatBox : BoxCategory.{0, 0, 0} NonStrictTwoCatBox :=
  EqThreeCell.ofSesquicategory NonStrictTwoCatBox

/-- `NonStrictTwoCatBox` is a concrete `[Nontrivial]` box-category whose underlying sesquicategory
does not satisfy the $2$-cell interchange axiom of a `TwoCategory`. -/
theorem not_twoCategory_nonStrictTwoCatBox :
    ¬ ∃ (h : TwoCategory.{0, 0} NonStrictTwoCatBox),
      h.toSesquicategory = Sesquicategory.instSesquicategoryNonInterchangeSesqui :=
  Sesquicategory.not_twoCategory_nonInterchangeSesqui

end DiscreteModel

end BoxCategory

end CategoryTheory
