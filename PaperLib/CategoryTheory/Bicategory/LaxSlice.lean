module

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.Order.Fin.Basic

/-!
# Lax Slice and Pseudo-Slice Strict 2-Categories

For a strict 2-category `K` and a fixed object `X : K`, this module constructs the lax slice strict
2-category `LaxSlice K X` and the pseudo-slice (triangles commuting up to invertible 2-cell)
strict 2-category `PseudoSlice K X`, establishes local smallness and local essential smallness of
their hom-categories, proves strict commutative-square lifting and representably fully faithful
(`ff`) 1-morphism lifting, and provides concrete non-`(2,1)` witnesses in `Cat`.

## Main declarations

* `CategoryTheory.Bicategory.LaxSlice`, `CategoryTheory.Bicategory.LaxSlice.Hom`,
  `CategoryTheory.Bicategory.LaxSlice.TwoHom`,
  `CategoryTheory.Bicategory.LaxSlice.instBicategory`,
  `CategoryTheory.Bicategory.LaxSlice.instStrict`:
  the lax slice strict 2-category over `X : K` with lax triangles `left ≫ Z₂.hom ⟶ Z₁.hom`.
* `CategoryTheory.Bicategory.PseudoSlice`, `CategoryTheory.Bicategory.PseudoSlice.Hom`,
  `CategoryTheory.Bicategory.PseudoSlice.TwoHom`,
  `CategoryTheory.Bicategory.PseudoSlice.instBicategory`,
  `CategoryTheory.Bicategory.PseudoSlice.instStrict`:
  the pseudo-slice strict 2-category over `X : K` with 2-isomorphism triangles
  `left ≫ Z₂.hom ≅ Z₁.hom`.
* `CategoryTheory.Bicategory.small_hom_laxSlice`,
  `CategoryTheory.Bicategory.locallySmall_hom_laxSlice`,
  `CategoryTheory.Bicategory.essentiallySmall_hom_laxSlice`,
  `CategoryTheory.Bicategory.small_hom_pseudoSlice`,
  `CategoryTheory.Bicategory.locallySmall_hom_pseudoSlice`,
  `CategoryTheory.Bicategory.essentiallySmall_hom_pseudoSlice`:
  smallness, local smallness, and essential smallness of hom-categories in `LaxSlice K X` and
  `PseudoSlice K X`.
* `CategoryTheory.Bicategory.LaxSlice.liftPullbackObj`,
  `CategoryTheory.Bicategory.LaxSlice.liftPullbackSnd`,
  `CategoryTheory.Bicategory.LaxSlice.liftPullbackFst`,
  `CategoryTheory.Bicategory.LaxSlice.liftPullback_condition`,
  `CategoryTheory.Bicategory.LaxSlice.postcomp_fullyFaithful`:
  strict commutative-square lifting and postcomposition fully-faithfulness lifting in
  `LaxSlice K X`.
* `CategoryTheory.Bicategory.PseudoSlice.liftPullbackObj`,
  `CategoryTheory.Bicategory.PseudoSlice.liftPullbackSnd`,
  `CategoryTheory.Bicategory.PseudoSlice.liftPullbackFst`,
  `CategoryTheory.Bicategory.PseudoSlice.liftPullback_condition`,
  `CategoryTheory.Bicategory.PseudoSlice.postcomp_fullyFaithful`:
  strict commutative-square lifting and postcomposition fully-faithfulness lifting in
  `PseudoSlice K X`.
* `CategoryTheory.Bicategory.CatLaxSliceWitness`:
  concrete non-`(2,1)` witness on `Cat` separating `LaxSlice` from `PseudoSlice` and instantiating
  local essential smallness, strict commutative-square lifting, and `postcomp_fullyFaithful`.

## References

* David Michael Roberts, *On certain 2-categories admitting localisation by bicategories of
  fractions*, arXiv:1402.7108 (2014) (source licensed under CC-PDDC).
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open Category

universe w v u

/-! ### 1. Lax Slice 2-Category `LaxSlice K X` -/

/-- Objects of the lax slice 2-category over `X : K`, consisting of an object `left : K` and a
`1`-morphism `hom : left ⟶ X`. -/
structure LaxSlice (K : Type u) [Bicategory.{w, v} K] [Bicategory.Strict K] (X : K) where
  /-- The domain object in `K`. -/
  left : K
  /-- The structural `1`-morphism `left ⟶ X`. -/
  hom : left ⟶ X

namespace LaxSlice

section

variable {K : Type u} [Bicategory.{w, v} K] [Bicategory.Strict K] {X : K}

/-- Extensionality for objects of `LaxSlice K X` via `eqToHom` along `Z₁.left = Z₂.left`. -/
@[ext (iff := false)]
theorem ext {Z₁ Z₂ : LaxSlice K X} (h : Z₁.left = Z₂.left)
    (hh : eqToHom h ≫ Z₂.hom = Z₁.hom) : Z₁ = Z₂ := by
  rcases Z₁ with ⟨l₁, h₁⟩; rcases Z₂ with ⟨l₂, h₂⟩
  dsimp at h hh; subst h
  simp only [eqToHom_refl, Category.id_comp] at hh; subst hh; rfl

/-- `1`-morphisms `Z₁ ⟶ Z₂` in `LaxSlice K X`: a `1`-morphism `left : Z₁.left ⟶ Z₂.left` in `K`
together with a lax triangle `2`-morphism `tri : left ≫ Z₂.hom ⟶ Z₁.hom`. -/
structure Hom (Z₁ Z₂ : LaxSlice K X) where
  /-- The underlying `1`-morphism `Z₁.left ⟶ Z₂.left` in `K`. -/
  left : Z₁.left ⟶ Z₂.left
  /-- The lax triangle `2`-morphism `left ≫ Z₂.hom ⟶ Z₁.hom` in `K`. -/
  tri : left ≫ Z₂.hom ⟶ Z₁.hom

/-- `CategoryStruct` on `LaxSlice K X` with lax triangles as `1`-morphisms. -/
instance instCategoryStruct : CategoryStruct (LaxSlice K X) where
  Hom Z₁ Z₂ := Hom Z₁ Z₂
  id Z := { left := 𝟙 Z.left, tri := (λ_ Z.hom).hom }
  comp f g :=
    { left := f.left ≫ g.left
      tri := (α_ f.left g.left _).hom ≫ (f.left ◁ g.tri) ≫ f.tri }

@[simp] theorem id_left (Z : LaxSlice K X) : (𝟙 Z : Z ⟶ Z).left = 𝟙 Z.left := rfl

@[simp] theorem id_tri (Z : LaxSlice K X) : (𝟙 Z : Z ⟶ Z).tri = (λ_ Z.hom).hom := rfl

@[simp] theorem comp_left {Z₁ Z₂ Z₃ : LaxSlice K X} (f : Z₁ ⟶ Z₂) (g : Z₂ ⟶ Z₃) :
    (f ≫ g).left = f.left ≫ g.left := rfl

@[simp] theorem comp_tri {Z₁ Z₂ Z₃ : LaxSlice K X} (f : Z₁ ⟶ Z₂) (g : Z₂ ⟶ Z₃) :
    (f ≫ g).tri = (α_ f.left g.left Z₃.hom).hom ≫ (f.left ◁ g.tri) ≫ f.tri := rfl

/-- Extensionality for `1`-morphisms `f₁ f₂ : Z₁ ⟶ Z₂` (`LaxSlice.Hom Z₁ Z₂`). -/
@[ext (iff := false)]
theorem Hom.ext {Z₁ Z₂ : LaxSlice K X} {f₁ f₂ : Z₁ ⟶ Z₂} (h : f₁.left = f₂.left)
    (ht : eqToHom (by rw [h]) ≫ f₂.tri = f₁.tri) : f₁ = f₂ := by
  rcases f₁ with ⟨l₁, t₁⟩; rcases f₂ with ⟨l₂, t₂⟩
  dsimp at h ht; subst h
  simp only [eqToHom_refl, Category.id_comp] at ht; subst ht; rfl

/-- Strict left unit law `𝟙 Z₁ ≫ f = f` for `1`-morphisms in `LaxSlice K X`. -/
theorem id_comp {Z₁ Z₂ : LaxSlice K X} (f : Z₁ ⟶ Z₂) : 𝟙 Z₁ ≫ f = f := by
  ext
  · exact Strict.id_comp f.left
  · simp only [comp_left, id_left, comp_tri, id_tri]
    rw [leftUnitor_naturality, ← leftUnitor_whiskerRight_assoc, Strict.leftUnitor_eqToIso,
      eqToIso.hom, eqToHom_whiskerRight]

/-- Strict right unit law `f ≫ 𝟙 Z₂ = f` for `1`-morphisms in `LaxSlice K X`. -/
theorem comp_id {Z₁ Z₂ : LaxSlice K X} (f : Z₁ ⟶ Z₂) : f ≫ 𝟙 Z₂ = f := by
  ext
  · exact Strict.comp_id f.left
  · simp only [comp_left, id_left, comp_tri, id_tri, triangle_assoc,
      Strict.rightUnitor_eqToIso, eqToIso.hom, eqToHom_whiskerRight]

/-- Strict associativity `(f ≫ g) ≫ h = f ≫ (g ≫ h)` for `1`-morphisms in `LaxSlice K X`. -/
theorem assoc {Z₁ Z₂ Z₃ Z₄ : LaxSlice K X} (f : Z₁ ⟶ Z₂) (g : Z₂ ⟶ Z₃) (h : Z₃ ⟶ Z₄) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h) := by
  ext
  · exact Strict.assoc f.left g.left h.left
  · simp only [comp_left, comp_tri, whiskerLeft_comp, Category.assoc]
    rw [comp_whiskerLeft_assoc, Iso.inv_hom_id_assoc, ← pentagon_assoc]
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToHom_whiskerRight, eqToHom_trans_assoc]

/-- `2`-morphisms `f₁ ⟶ f₂` in `LaxSlice K X`: a `2`-morphism `left : f₁.left ⟶ f₂.left` in `K`
commuting with the lax triangles via `(left ▷ Z₂.hom) ≫ f₂.tri = f₁.tri`. -/
structure TwoHom {Z₁ Z₂ : LaxSlice K X} (f₁ f₂ : Z₁ ⟶ Z₂) where
  /-- The underlying `2`-morphism `f₁.left ⟶ f₂.left` in `K`. -/
  left : f₁.left ⟶ f₂.left
  /-- Triangle compatibility `(left ▷ Z₂.hom) ≫ f₂.tri = f₁.tri`. -/
  w : (left ▷ Z₂.hom) ≫ f₂.tri = f₁.tri

attribute [reassoc (attr := simp)] TwoHom.w

/-- Category structure on `Z₁ ⟶ Z₂` in `LaxSlice K X`. -/
instance instCategoryHom (Z₁ Z₂ : LaxSlice K X) : Category.{w} (Z₁ ⟶ Z₂) where
  Hom f₁ f₂ := TwoHom f₁ f₂
  id f := { left := 𝟙 f.left, w := by simp }
  comp η θ := { left := η.left ≫ θ.left, w := by rw [comp_whiskerRight_assoc, θ.w, η.w] }
  id_comp η := by cases η; congr 1; exact Category.id_comp _
  comp_id η := by cases η; congr 1; exact Category.comp_id _
  assoc η θ ι := by cases η; cases θ; cases ι; congr 1; exact Category.assoc _ _ _

/-- Extensionality for `TwoHom` in `LaxSlice K X`. -/
@[ext]
theorem TwoHom.ext {Z₁ Z₂ : LaxSlice K X} {f₁ f₂ : Z₁ ⟶ Z₂} {η₁ η₂ : f₁ ⟶ f₂}
    (h : η₁.left = η₂.left) : η₁ = η₂ := by
  cases η₁; cases η₂; congr

@[simp] theorem twoHom_id_left {Z₁ Z₂ : LaxSlice K X} (f : Z₁ ⟶ Z₂) :
    (𝟙 f : f ⟶ f).left = 𝟙 f.left := rfl

@[simp, reassoc] theorem twoHom_comp_left {Z₁ Z₂ : LaxSlice K X} {f₁ f₂ f₃ : Z₁ ⟶ Z₂}
    (η : f₁ ⟶ f₂) (θ : f₂ ⟶ f₃) : (η ≫ θ).left = η.left ≫ θ.left := rfl

@[simp] theorem eqToHom_left {Z₁ Z₂ : LaxSlice K X} {f₁ f₂ : Z₁ ⟶ Z₂} (h : f₁ = f₂) :
    (eqToHom h).left = eqToHom (congrArg Hom.left h) := by
  subst h; rfl

/-- Construct a `2`-isomorphism `f₁ ≅ f₂` in `LaxSlice K X` from a compatible `2`-isomorphism
`e : f₁.left ≅ f₂.left` in `K`. -/
@[simps]
def isoMk {Z₁ Z₂ : LaxSlice K X} {f₁ f₂ : Z₁ ⟶ Z₂} (e : f₁.left ≅ f₂.left)
    (hw : (e.hom ▷ Z₂.hom) ≫ f₂.tri = f₁.tri) : f₁ ≅ f₂ where
  hom := { left := e.hom, w := hw }
  inv :=
    { left := e.inv
      w := by
        rw [← hw, ← comp_whiskerRight_assoc, e.inv_hom_id, id_whiskerRight, Category.id_comp] }

/-- Left whiskering in `LaxSlice K X`. -/
@[simps]
def whiskerLeft {Z₁ Z₂ Z₃ : LaxSlice K X} (f : Z₁ ⟶ Z₂) {g₁ g₂ : Z₂ ⟶ Z₃} (η : g₁ ⟶ g₂) :
    f ≫ g₁ ⟶ f ≫ g₂ where
  left := f.left ◁ η.left
  w := by
    dsimp only [comp_left, comp_tri]
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, η.w]

/-- Right whiskering in `LaxSlice K X`. -/
@[simps]
def whiskerRight {Z₁ Z₂ Z₃ : LaxSlice K X} {f₁ f₂ : Z₁ ⟶ Z₂} (η : f₁ ⟶ f₂) (g : Z₂ ⟶ Z₃) :
    f₁ ≫ g ⟶ f₂ ≫ g where
  left := η.left ▷ g.left
  w := by
    dsimp only [comp_left, comp_tri]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, η.w]

/-- Bicategory structure on `LaxSlice K X`. -/
instance instBicategory : Bicategory.{w, max v w} (LaxSlice K X) where
  toCategoryStruct := instCategoryStruct
  homCategory := instCategoryHom
  whiskerLeft f _ _ η := whiskerLeft f η
  whiskerRight η g := whiskerRight η g
  associator f g h := eqToIso (assoc f g h)
  leftUnitor f := eqToIso (id_comp f)
  rightUnitor f := eqToIso (comp_id f)
  whiskerLeft_id := by intros; ext; simp
  whiskerLeft_comp := by intros; ext; simp
  id_whiskerLeft := by intros; ext; simp [Strict.leftUnitor_eqToIso]
  comp_whiskerLeft := by intros; ext; simp [Strict.associator_eqToIso]
  id_whiskerRight := by intros; ext; simp
  comp_whiskerRight := by intros; ext; simp
  whiskerRight_id := by intros; ext; simp [Strict.rightUnitor_eqToIso]
  whiskerRight_comp := by intros; ext; simp [Strict.associator_eqToIso]
  whisker_assoc := by intros; ext; simp [Strict.associator_eqToIso]
  whisker_exchange η θ := by ext; exact Bicategory.whisker_exchange η.left θ.left
  pentagon := by intros; ext; simp
  triangle := by intros; ext; simp

@[simp] theorem bicategory_whiskerLeft_left {Z₁ Z₂ Z₃ : LaxSlice K X} (f : Z₁ ⟶ Z₂)
    {g₁ g₂ : Z₂ ⟶ Z₃} (η : g₁ ⟶ g₂) : (f ◁ η).left = f.left ◁ η.left := rfl

@[simp] theorem bicategory_whiskerRight_left {Z₁ Z₂ Z₃ : LaxSlice K X} {f₁ f₂ : Z₁ ⟶ Z₂}
    (η : f₁ ⟶ f₂) (g : Z₂ ⟶ Z₃) : (η ▷ g).left = η.left ▷ g.left := rfl

/-- `LaxSlice K X` is a strict 2-category. -/
instance instStrict : Bicategory.Strict (LaxSlice K X) where
  id_comp := id_comp; comp_id := comp_id; assoc := assoc
  leftUnitor_eqToIso _ := rfl; rightUnitor_eqToIso _ := rfl; associator_eqToIso _ _ _ := rfl

end

end LaxSlice

/-! ### 2. Pseudo-Slice 2-Category `PseudoSlice K X` -/

/-- Objects of the pseudo-slice 2-category over `X : K`, consisting of an object `left : K` and a
`1`-morphism `hom : left ⟶ X`. -/
structure PseudoSlice (K : Type u) [Bicategory.{w, v} K] [Bicategory.Strict K] (X : K) where
  /-- The domain object in `K`. -/
  left : K
  /-- The structural `1`-morphism `left ⟶ X`. -/
  hom : left ⟶ X

namespace PseudoSlice

section

variable {K : Type u} [Bicategory.{w, v} K] [Bicategory.Strict K] {X : K}

/-- Extensionality for objects of `PseudoSlice K X` via `eqToHom` along `Z₁.left = Z₂.left`. -/
@[ext (iff := false)]
theorem ext {Z₁ Z₂ : PseudoSlice K X} (h : Z₁.left = Z₂.left)
    (hh : eqToHom h ≫ Z₂.hom = Z₁.hom) : Z₁ = Z₂ := by
  rcases Z₁ with ⟨l₁, h₁⟩; rcases Z₂ with ⟨l₂, h₂⟩
  dsimp at h hh; subst h
  simp only [eqToHom_refl, Category.id_comp] at hh; subst hh; rfl

/-- `1`-morphisms `Z₁ ⟶ Z₂` in `PseudoSlice K X`: a `1`-morphism `left : Z₁.left ⟶ Z₂.left` in `K`
together with a `2`-isomorphism `tri : left ≫ Z₂.hom ≅ Z₁.hom`. -/
structure Hom (Z₁ Z₂ : PseudoSlice K X) where
  /-- The underlying `1`-morphism `Z₁.left ⟶ Z₂.left` in `K`. -/
  left : Z₁.left ⟶ Z₂.left
  /-- The invertible triangle `2`-isomorphism `left ≫ Z₂.hom ≅ Z₁.hom` in `K`. -/
  tri : left ≫ Z₂.hom ≅ Z₁.hom

/-- `CategoryStruct` on `PseudoSlice K X` with pseudo-commutative triangles as `1`-morphisms. -/
instance instCategoryStruct : CategoryStruct (PseudoSlice K X) where
  Hom Z₁ Z₂ := Hom Z₁ Z₂
  id Z := { left := 𝟙 Z.left, tri := λ_ Z.hom }
  comp f g :=
    { left := f.left ≫ g.left
      tri := α_ f.left g.left _ ≪≫ whiskerLeftIso f.left g.tri ≪≫ f.tri }

@[simp] theorem id_left (Z : PseudoSlice K X) : (𝟙 Z : Z ⟶ Z).left = 𝟙 Z.left := rfl

@[simp] theorem id_tri (Z : PseudoSlice K X) : (𝟙 Z : Z ⟶ Z).tri = λ_ Z.hom := rfl

@[simp] theorem comp_left {Z₁ Z₂ Z₃ : PseudoSlice K X} (f : Z₁ ⟶ Z₂) (g : Z₂ ⟶ Z₃) :
    (f ≫ g).left = f.left ≫ g.left := rfl

@[simp] theorem comp_tri {Z₁ Z₂ Z₃ : PseudoSlice K X} (f : Z₁ ⟶ Z₂) (g : Z₂ ⟶ Z₃) :
    (f ≫ g).tri = α_ f.left g.left Z₃.hom ≪≫ whiskerLeftIso f.left g.tri ≪≫ f.tri := rfl

/-- Extensionality for `1`-morphisms `f₁ f₂ : Z₁ ⟶ Z₂` (`PseudoSlice.Hom Z₁ Z₂`). -/
@[ext (iff := false)]
theorem Hom.ext {Z₁ Z₂ : PseudoSlice K X} {f₁ f₂ : Z₁ ⟶ Z₂} (h : f₁.left = f₂.left)
    (ht : eqToHom (by rw [h]) ≫ f₂.tri.hom = f₁.tri.hom) : f₁ = f₂ := by
  rcases f₁ with ⟨l₁, t₁⟩; rcases f₂ with ⟨l₂, t₂⟩
  dsimp at h ht; subst h
  simp only [eqToHom_refl, Category.id_comp] at ht
  congr; exact Iso.ext ht.symm

/-- Strict left unit law `𝟙 Z₁ ≫ f = f` for `1`-morphisms in `PseudoSlice K X`. -/
theorem id_comp {Z₁ Z₂ : PseudoSlice K X} (f : Z₁ ⟶ Z₂) : 𝟙 Z₁ ≫ f = f := by
  ext
  · exact Strict.id_comp f.left
  · simp only [comp_left, id_left, comp_tri, id_tri, Iso.trans_hom, whiskerLeftIso_hom]
    rw [leftUnitor_naturality, ← leftUnitor_whiskerRight_assoc, Strict.leftUnitor_eqToIso,
      eqToIso.hom, eqToHom_whiskerRight]

/-- Strict right unit law `f ≫ 𝟙 Z₂ = f` for `1`-morphisms in `PseudoSlice K X`. -/
theorem comp_id {Z₁ Z₂ : PseudoSlice K X} (f : Z₁ ⟶ Z₂) : f ≫ 𝟙 Z₂ = f := by
  ext
  · exact Strict.comp_id f.left
  · simp only [comp_left, id_left, comp_tri, id_tri, Iso.trans_hom, whiskerLeftIso_hom,
      triangle_assoc, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToHom_whiskerRight]

/-- Strict associativity `(f ≫ g) ≫ h = f ≫ (g ≫ h)` for `1`-morphisms in `PseudoSlice K X`. -/
theorem assoc {Z₁ Z₂ Z₃ Z₄ : PseudoSlice K X} (f : Z₁ ⟶ Z₂) (g : Z₂ ⟶ Z₃) (h : Z₃ ⟶ Z₄) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h) := by
  ext
  · exact Strict.assoc f.left g.left h.left
  · simp only [comp_left, comp_tri, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp,
      Category.assoc]
    rw [comp_whiskerLeft_assoc, Iso.inv_hom_id_assoc, ← pentagon_assoc]
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToHom_whiskerRight, eqToHom_trans_assoc]

/-- `2`-morphisms `f₁ ⟶ f₂` in `PseudoSlice K X`: a `2`-morphism `left : f₁.left ⟶ f₂.left` in `K`
commuting with the invertible triangles via `(left ▷ Z₂.hom) ≫ f₂.tri.hom = f₁.tri.hom`. -/
structure TwoHom {Z₁ Z₂ : PseudoSlice K X} (f₁ f₂ : Z₁ ⟶ Z₂) where
  /-- The underlying `2`-morphism `f₁.left ⟶ f₂.left` in `K`. -/
  left : f₁.left ⟶ f₂.left
  /-- Triangle compatibility `(left ▷ Z₂.hom) ≫ f₂.tri.hom = f₁.tri.hom`. -/
  w : (left ▷ Z₂.hom) ≫ f₂.tri.hom = f₁.tri.hom

attribute [reassoc (attr := simp)] TwoHom.w

/-- Category structure on `Z₁ ⟶ Z₂` in `PseudoSlice K X`. -/
instance instCategoryHom (Z₁ Z₂ : PseudoSlice K X) : Category.{w} (Z₁ ⟶ Z₂) where
  Hom f₁ f₂ := TwoHom f₁ f₂
  id f := { left := 𝟙 f.left, w := by simp }
  comp η θ := { left := η.left ≫ θ.left, w := by rw [comp_whiskerRight_assoc, θ.w, η.w] }
  id_comp η := by cases η; congr 1; exact Category.id_comp _
  comp_id η := by cases η; congr 1; exact Category.comp_id _
  assoc η θ ι := by cases η; cases θ; cases ι; congr 1; exact Category.assoc _ _ _

/-- Extensionality for `TwoHom` in `PseudoSlice K X`. -/
@[ext]
theorem TwoHom.ext {Z₁ Z₂ : PseudoSlice K X} {f₁ f₂ : Z₁ ⟶ Z₂} {η₁ η₂ : f₁ ⟶ f₂}
    (h : η₁.left = η₂.left) : η₁ = η₂ := by
  cases η₁; cases η₂; congr

@[simp] theorem twoHom_id_left {Z₁ Z₂ : PseudoSlice K X} (f : Z₁ ⟶ Z₂) :
    (𝟙 f : f ⟶ f).left = 𝟙 f.left := rfl

@[simp, reassoc] theorem twoHom_comp_left {Z₁ Z₂ : PseudoSlice K X} {f₁ f₂ f₃ : Z₁ ⟶ Z₂}
    (η : f₁ ⟶ f₂) (θ : f₂ ⟶ f₃) : (η ≫ θ).left = η.left ≫ θ.left := rfl

@[simp] theorem eqToHom_left {Z₁ Z₂ : PseudoSlice K X} {f₁ f₂ : Z₁ ⟶ Z₂} (h : f₁ = f₂) :
    (eqToHom h).left = eqToHom (congrArg Hom.left h) := by
  subst h; rfl

/-- Construct a `2`-isomorphism `f₁ ≅ f₂` in `PseudoSlice K X` from a compatible `2`-isomorphism
`e : f₁.left ≅ f₂.left` in `K`. -/
@[simps]
def isoMk {Z₁ Z₂ : PseudoSlice K X} {f₁ f₂ : Z₁ ⟶ Z₂} (e : f₁.left ≅ f₂.left)
    (hw : (e.hom ▷ Z₂.hom) ≫ f₂.tri.hom = f₁.tri.hom) : f₁ ≅ f₂ where
  hom := { left := e.hom, w := hw }
  inv :=
    { left := e.inv
      w := by
        rw [← hw, ← comp_whiskerRight_assoc, e.inv_hom_id, id_whiskerRight, Category.id_comp] }

/-- Left whiskering in `PseudoSlice K X`. -/
@[simps]
def whiskerLeft {Z₁ Z₂ Z₃ : PseudoSlice K X} (f : Z₁ ⟶ Z₂) {g₁ g₂ : Z₂ ⟶ Z₃} (η : g₁ ⟶ g₂) :
    f ≫ g₁ ⟶ f ≫ g₂ where
  left := f.left ◁ η.left
  w := by
    simp only [comp_left, comp_tri, Iso.trans_hom, whiskerLeftIso_hom]
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, η.w]

/-- Right whiskering in `PseudoSlice K X`. -/
@[simps]
def whiskerRight {Z₁ Z₂ Z₃ : PseudoSlice K X} {f₁ f₂ : Z₁ ⟶ Z₂} (η : f₁ ⟶ f₂) (g : Z₂ ⟶ Z₃) :
    f₁ ≫ g ⟶ f₂ ≫ g where
  left := η.left ▷ g.left
  w := by
    simp only [comp_left, comp_tri, Iso.trans_hom, whiskerLeftIso_hom]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, η.w]

/-- Bicategory structure on `PseudoSlice K X`. -/
instance instBicategory : Bicategory.{w, max v w} (PseudoSlice K X) where
  toCategoryStruct := instCategoryStruct
  homCategory := instCategoryHom
  whiskerLeft f _ _ η := whiskerLeft f η
  whiskerRight η g := whiskerRight η g
  associator f g h := eqToIso (assoc f g h)
  leftUnitor f := eqToIso (id_comp f)
  rightUnitor f := eqToIso (comp_id f)
  whiskerLeft_id := by intros; ext; simp
  whiskerLeft_comp := by intros; ext; simp
  id_whiskerLeft := by intros; ext; simp [Strict.leftUnitor_eqToIso]
  comp_whiskerLeft := by intros; ext; simp [Strict.associator_eqToIso]
  id_whiskerRight := by intros; ext; simp
  comp_whiskerRight := by intros; ext; simp
  whiskerRight_id := by intros; ext; simp [Strict.rightUnitor_eqToIso]
  whiskerRight_comp := by intros; ext; simp [Strict.associator_eqToIso]
  whisker_assoc := by intros; ext; simp [Strict.associator_eqToIso]
  whisker_exchange η θ := by ext; exact Bicategory.whisker_exchange η.left θ.left
  pentagon := by intros; ext; simp
  triangle := by intros; ext; simp

@[simp] theorem bicategory_whiskerLeft_left {Z₁ Z₂ Z₃ : PseudoSlice K X} (f : Z₁ ⟶ Z₂)
    {g₁ g₂ : Z₂ ⟶ Z₃} (η : g₁ ⟶ g₂) : (f ◁ η).left = f.left ◁ η.left := rfl

@[simp] theorem bicategory_whiskerRight_left {Z₁ Z₂ Z₃ : PseudoSlice K X} {f₁ f₂ : Z₁ ⟶ Z₂}
    (η : f₁ ⟶ f₂) (g : Z₂ ⟶ Z₃) : (η ▷ g).left = η.left ▷ g.left := rfl

/-- `PseudoSlice K X` is a strict 2-category. -/
instance instStrict : Bicategory.Strict (PseudoSlice K X) where
  id_comp := id_comp; comp_id := comp_id; assoc := assoc
  leftUnitor_eqToIso _ := rfl; rightUnitor_eqToIso _ := rfl; associator_eqToIso _ _ _ := rfl

end

end PseudoSlice

/-! ### 3. Smallness, Local Smallness, and Local Essential Smallness -/

section Smallness

universe w'

variable {K : Type u} [Bicategory.{w, v} K] [Bicategory.Strict K] {X : K}

/-- Equivalence between `1`-morphisms `Z₁ ⟶ Z₂` in `LaxSlice K X` and dependent pairs
`Σ f : Z₁.left ⟶ Z₂.left, (f ≫ Z₂.hom ⟶ Z₁.hom)`. -/
@[simps]
def LaxSlice.homEquivSigma (Z₁ Z₂ : LaxSlice K X) :
    (Z₁ ⟶ Z₂) ≃ Σ f : Z₁.left ⟶ Z₂.left, (f ≫ Z₂.hom ⟶ Z₁.hom) where
  toFun f := ⟨f.left, f.tri⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The type of `1`-morphisms `Z₁ ⟶ Z₂` in `LaxSlice K X` is `w'`-small whenever
`Z₁.left ⟶ Z₂.left` is `w'`-small and `Z₁.left ⟶ X` is `w'`-locally small. -/
theorem small_hom_laxSlice (Z₁ Z₂ : LaxSlice K X) [Small.{w'} (Z₁.left ⟶ Z₂.left)]
    [LocallySmall.{w'} (Z₁.left ⟶ X)] : Small.{w'} (Z₁ ⟶ Z₂) :=
  small_map (LaxSlice.homEquivSigma Z₁ Z₂)

/-- The hom-category `Z₁ ⟶ Z₂` in `LaxSlice K X` is `w'`-locally small whenever
`Z₁.left ⟶ Z₂.left` is `w'`-locally small. -/
theorem locallySmall_hom_laxSlice (Z₁ Z₂ : LaxSlice K X)
    [LocallySmall.{w'} (Z₁.left ⟶ Z₂.left)] : LocallySmall.{w'} (Z₁ ⟶ Z₂) where
  hom_small {_ _} := small_of_injective (f := LaxSlice.TwoHom.left)
    fun _ _ h ↦ LaxSlice.TwoHom.ext h

/-- The hom-category `Z₁ ⟶ Z₂` in `LaxSlice K X` is `w'`-essentially small whenever
`Z₁.left ⟶ Z₂.left` is `w'`-small and `w'`-locally small and `Z₁.left ⟶ X` is `w'`-locally
small. -/
theorem essentiallySmall_hom_laxSlice (Z₁ Z₂ : LaxSlice K X)
    [Small.{w'} (Z₁.left ⟶ Z₂.left)] [LocallySmall.{w'} (Z₁.left ⟶ X)]
    [LocallySmall.{w'} (Z₁.left ⟶ Z₂.left)] : EssentiallySmall.{w'} (Z₁ ⟶ Z₂) :=
  @essentiallySmall_of_small_of_locallySmall (Z₁ ⟶ Z₂) _
    (small_hom_laxSlice Z₁ Z₂) (locallySmall_hom_laxSlice Z₁ Z₂)

/-- Equivalence between `1`-morphisms `Z₁ ⟶ Z₂` in `PseudoSlice K X` and dependent pairs
`Σ f : Z₁.left ⟶ Z₂.left, (f ≫ Z₂.hom ≅ Z₁.hom)`. -/
@[simps]
def PseudoSlice.homEquivSigma (Z₁ Z₂ : PseudoSlice K X) :
    (Z₁ ⟶ Z₂) ≃ Σ f : Z₁.left ⟶ Z₂.left, (f ≫ Z₂.hom ≅ Z₁.hom) where
  toFun f := ⟨f.left, f.tri⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The type of `1`-morphisms `Z₁ ⟶ Z₂` in `PseudoSlice K X` is `w'`-small whenever
`Z₁.left ⟶ Z₂.left` is `w'`-small and `Z₁.left ⟶ X` is `w'`-locally small. -/
theorem small_hom_pseudoSlice (Z₁ Z₂ : PseudoSlice K X) [Small.{w'} (Z₁.left ⟶ Z₂.left)]
    [LocallySmall.{w'} (Z₁.left ⟶ X)] : Small.{w'} (Z₁ ⟶ Z₂) := by
  have hIso : ∀ f : Z₁.left ⟶ Z₂.left, Small.{w'} (f ≫ Z₂.hom ≅ Z₁.hom) := fun f ↦
    small_of_injective (f := Iso.hom) fun _ _ h ↦ Iso.ext h
  exact small_map (PseudoSlice.homEquivSigma Z₁ Z₂)

/-- The hom-category `Z₁ ⟶ Z₂` in `PseudoSlice K X` is `w'`-locally small whenever
`Z₁.left ⟶ Z₂.left` is `w'`-locally small. -/
theorem locallySmall_hom_pseudoSlice (Z₁ Z₂ : PseudoSlice K X)
    [LocallySmall.{w'} (Z₁.left ⟶ Z₂.left)] : LocallySmall.{w'} (Z₁ ⟶ Z₂) where
  hom_small {_ _} := small_of_injective (f := PseudoSlice.TwoHom.left)
    fun _ _ h ↦ PseudoSlice.TwoHom.ext h

/-- The hom-category `Z₁ ⟶ Z₂` in `PseudoSlice K X` is `w'`-essentially small whenever
`Z₁.left ⟶ Z₂.left` is `w'`-small and `w'`-locally small and `Z₁.left ⟶ X` is `w'`-locally
small. -/
theorem essentiallySmall_hom_pseudoSlice (Z₁ Z₂ : PseudoSlice K X)
    [Small.{w'} (Z₁.left ⟶ Z₂.left)] [LocallySmall.{w'} (Z₁.left ⟶ X)]
    [LocallySmall.{w'} (Z₁.left ⟶ Z₂.left)] : EssentiallySmall.{w'} (Z₁ ⟶ Z₂) :=
  @essentiallySmall_of_small_of_locallySmall (Z₁ ⟶ Z₂) _
    (small_hom_pseudoSlice Z₁ Z₂) (locallySmall_hom_pseudoSlice Z₁ Z₂)

end Smallness

/-! ### 4. Strict Commutative-Square Lifting and Representably Fully Faithful Lifting -/

namespace LaxSlice

section Lifting

variable {K : Type u} [Bicategory.{w, v} K] [Bicategory.Strict K] {X : K}

/-- Lifted square apex in `LaxSlice K X` over `Y` along `w' : P ⟶ Y.left`, with structural
`1`-morphism `w' ≫ Y.hom : P ⟶ X`. -/
abbrev liftPullbackObj {Y : LaxSlice K X} {P : K} (w' : P ⟶ Y.left) : LaxSlice K X where
  left := P
  hom := w' ≫ Y.hom

/-- Definitional unfolding of `LaxSlice.liftPullbackObj w'`. -/
theorem liftPullbackObj_def {Y : LaxSlice K X} {P : K} (w' : P ⟶ Y.left) :
    liftPullbackObj w' = ⟨P, w' ≫ Y.hom⟩ := rfl

/-- Second leg `liftPullbackObj w' ⟶ Y` in `LaxSlice K X` with `left = w'` and identity
triangle `2`-cell. -/
@[simps]
def liftPullbackSnd {Y : LaxSlice K X} {P : K} (w' : P ⟶ Y.left) :
    liftPullbackObj w' ⟶ Y where
  left := w'
  tri := 𝟙 (w' ≫ Y.hom)

/-- The triangle `2`-cell of `liftPullbackSnd w'` is an isomorphism. -/
instance isIso_liftPullbackSnd_tri {Y : LaxSlice K X} {P : K} (w' : P ⟶ Y.left) :
    IsIso (liftPullbackSnd w').tri :=
  inferInstanceAs (IsIso (𝟙 (w' ≫ Y.hom)))

/-- First leg `liftPullbackObj w' ⟶ U` in `LaxSlice K X` lifted from a strict commutative
square `f' ≫ w.left = w' ≫ f.left` in `K` when `w.tri` is an isomorphism. -/
@[simps]
noncomputable def liftPullbackFst {U Y Z : LaxSlice K X} (w : U ⟶ Z) [IsIso w.tri] (f : Y ⟶ Z)
    {P : K} (w' : P ⟶ Y.left) (f' : P ⟶ U.left) (sq : f' ≫ w.left = w' ≫ f.left) :
    liftPullbackObj w' ⟶ U where
  left := f'
  tri := f' ◁ inv w.tri ≫ eqToHom (by rw [← Strict.assoc, sq, Strict.assoc]) ≫ w' ◁ f.tri

/-- The lifted square in `LaxSlice K X` commutes strictly:
`liftPullbackFst w f w' f' sq ≫ w = liftPullbackSnd w' ≫ f`. -/
theorem liftPullback_condition {U Y Z : LaxSlice K X} (w : U ⟶ Z) [IsIso w.tri] (f : Y ⟶ Z)
    {P : K} (w' : P ⟶ Y.left) (f' : P ⟶ U.left) (sq : f' ≫ w.left = w' ≫ f.left) :
    liftPullbackFst w f w' f' sq ≫ w = liftPullbackSnd w' ≫ f := by
  dsimp only [liftPullbackFst, liftPullbackSnd]
  ext
  · exact sq
  · simp only [comp_tri, Strict.associator_eqToIso, eqToIso.hom, Category.comp_id]
    rw [← whiskerLeft_comp_assoc, IsIso.hom_inv_id, whiskerLeft_id, Category.id_comp,
      eqToHom_trans_assoc, eqToHom_trans_assoc]

/-- If `w : U ⟶ Z` in `LaxSlice K X` has invertible triangle `w.tri` and `postcomp A w.left` is
full for all `A : K`, then `postcomp A w` is full for all `A : LaxSlice K X`. -/
theorem postcomp_full {U Z : LaxSlice K X} (w : U ⟶ Z) [IsIso w.tri]
    (hw : ∀ A : K, (postcomp A w.left).Full) (A : LaxSlice K X) :
    (postcomp A w).Full where
  map_surjective {f g} α := by
    have : (postcomp A.left w.left).Full := hw A.left
    let αLeft : f.left ≫ w.left ⟶ g.left ≫ w.left := α.left
    let β₀ : f.left ⟶ g.left := (postcomp A.left w.left).preimage αLeft
    have hβ₀ : β₀ ▷ w.left = αLeft := (postcomp A.left w.left).map_preimage αLeft
    have hαw : (αLeft ▷ Z.hom) ≫ (g ≫ w).tri = (f ≫ w).tri := α.w
    have htri : (β₀ ▷ U.hom) ≫ g.tri = f.tri := by
      rw [← cancel_epi (f.left ◁ w.tri)]
      calc
        f.left ◁ w.tri ≫ (β₀ ▷ U.hom) ≫ g.tri
          = (β₀ ▷ (w.left ≫ Z.hom)) ≫ g.left ◁ w.tri ≫ g.tri := by
              rw [whisker_exchange_assoc]
        _ = (α_ f.left w.left Z.hom).inv ≫ (αLeft ▷ Z.hom) ≫
              (α_ g.left w.left Z.hom).hom ≫ g.left ◁ w.tri ≫ g.tri := by
              rw [whiskerRight_comp_assoc, hβ₀]
        _ = (α_ f.left w.left Z.hom).inv ≫ (αLeft ▷ Z.hom) ≫ (g ≫ w).tri := rfl
        _ = (α_ f.left w.left Z.hom).inv ≫ (f ≫ w).tri := by rw [hαw]
        _ = f.left ◁ w.tri ≫ f.tri := by simp [comp_tri]
    exact ⟨{ left := β₀, w := htri }, TwoHom.ext hβ₀⟩

/-- If `postcomp A w.left` is faithful for all `A : K`, then `postcomp A w` is faithful for all
`A : LaxSlice K X`. -/
theorem postcomp_faithful {U Z : LaxSlice K X} (w : U ⟶ Z)
    (hw : ∀ A : K, (postcomp A w.left).Faithful) (A : LaxSlice K X) :
    (postcomp A w).Faithful where
  map_injective {f g} β₁ β₂ h := by
    have : (postcomp A.left w.left).Faithful := hw A.left
    apply TwoHom.ext
    exact (postcomp A.left w.left).map_injective (congrArg TwoHom.left h)

/-- Representable fully faithfulness lifting in `LaxSlice K X`: if `w : U ⟶ Z` has `IsIso w.tri`
and `postcomp A w.left` is fully faithful for every `A : K`, then `postcomp A w` is fully faithful
for every `A : LaxSlice K X`. -/
theorem postcomp_fullyFaithful {U Z : LaxSlice K X} (w : U ⟶ Z) [IsIso w.tri]
    (hw : ∀ A : K, (postcomp A w.left).Full ∧ (postcomp A w.left).Faithful)
    (A : LaxSlice K X) :
    (postcomp A w).Full ∧ (postcomp A w).Faithful :=
  ⟨postcomp_full w (fun B ↦ (hw B).1) A, postcomp_faithful w (fun B ↦ (hw B).2) A⟩

end Lifting

end LaxSlice

namespace PseudoSlice

section Lifting

variable {K : Type u} [Bicategory.{w, v} K] [Bicategory.Strict K] {X : K}

/-- Lifted square apex in `PseudoSlice K X` over `Y` along `w' : P ⟶ Y.left`, with structural
`1`-morphism `w' ≫ Y.hom : P ⟶ X`. -/
abbrev liftPullbackObj {Y : PseudoSlice K X} {P : K} (w' : P ⟶ Y.left) : PseudoSlice K X where
  left := P
  hom := w' ≫ Y.hom

/-- Definitional unfolding of `PseudoSlice.liftPullbackObj w'`. -/
theorem liftPullbackObj_def {Y : PseudoSlice K X} {P : K} (w' : P ⟶ Y.left) :
    liftPullbackObj w' = ⟨P, w' ≫ Y.hom⟩ := rfl

/-- Second leg `liftPullbackObj w' ⟶ Y` in `PseudoSlice K X` with `left = w'` and
identity `2`-isomorphism triangle. -/
@[simps]
def liftPullbackSnd {Y : PseudoSlice K X} {P : K} (w' : P ⟶ Y.left) :
    liftPullbackObj w' ⟶ Y where
  left := w'
  tri := Iso.refl (w' ≫ Y.hom)

/-- First leg `liftPullbackObj w' ⟶ U` in `PseudoSlice K X` lifted from a strict commutative
square `f' ≫ w.left = w' ≫ f.left` in `K`. -/
@[simps]
def liftPullbackFst {U Y Z : PseudoSlice K X} (w : U ⟶ Z) (f : Y ⟶ Z)
    {P : K} (w' : P ⟶ Y.left) (f' : P ⟶ U.left) (sq : f' ≫ w.left = w' ≫ f.left) :
    liftPullbackObj w' ⟶ U where
  left := f'
  tri := whiskerLeftIso f' w.tri.symm ≪≫
    eqToIso (by rw [← Strict.assoc, sq, Strict.assoc]) ≪≫ whiskerLeftIso w' f.tri

/-- The lifted square in `PseudoSlice K X` commutes strictly:
`liftPullbackFst w f w' f' sq ≫ w = liftPullbackSnd w' ≫ f`. -/
theorem liftPullback_condition {U Y Z : PseudoSlice K X} (w : U ⟶ Z) (f : Y ⟶ Z)
    {P : K} (w' : P ⟶ Y.left) (f' : P ⟶ U.left) (sq : f' ≫ w.left = w' ≫ f.left) :
    liftPullbackFst w f w' f' sq ≫ w = liftPullbackSnd w' ≫ f := by
  dsimp only [liftPullbackFst, liftPullbackSnd]
  ext
  · exact sq
  · simp only [comp_tri, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom,
      Strict.associator_eqToIso, eqToIso.hom, Category.comp_id]
    rw [← whiskerLeft_comp_assoc, w.tri.hom_inv_id, whiskerLeft_id, Category.id_comp,
      eqToHom_trans_assoc, eqToHom_trans_assoc]

/-- If `postcomp A w.left` is full for all `A : K`, then `postcomp A w` is full for all
`A : PseudoSlice K X`. -/
theorem postcomp_full {U Z : PseudoSlice K X} (w : U ⟶ Z)
    (hw : ∀ A : K, (postcomp A w.left).Full) (A : PseudoSlice K X) :
    (postcomp A w).Full where
  map_surjective {f g} α := by
    have : (postcomp A.left w.left).Full := hw A.left
    let αLeft : f.left ≫ w.left ⟶ g.left ≫ w.left := α.left
    let β₀ : f.left ⟶ g.left := (postcomp A.left w.left).preimage αLeft
    have hβ₀ : β₀ ▷ w.left = αLeft := (postcomp A.left w.left).map_preimage αLeft
    have hαw : (αLeft ▷ Z.hom) ≫ (g ≫ w).tri.hom = (f ≫ w).tri.hom := α.w
    have : IsIso (f.left ◁ w.tri.hom) := inferInstance
    have htri : (β₀ ▷ U.hom) ≫ g.tri.hom = f.tri.hom := by
      rw [← cancel_epi (f.left ◁ w.tri.hom)]
      calc
        f.left ◁ w.tri.hom ≫ (β₀ ▷ U.hom) ≫ g.tri.hom
          = (β₀ ▷ (w.left ≫ Z.hom)) ≫ g.left ◁ w.tri.hom ≫ g.tri.hom := by
              rw [whisker_exchange_assoc]
        _ = (α_ f.left w.left Z.hom).inv ≫ (αLeft ▷ Z.hom) ≫
              (α_ g.left w.left Z.hom).hom ≫ g.left ◁ w.tri.hom ≫ g.tri.hom := by
              rw [whiskerRight_comp_assoc, hβ₀]
        _ = (α_ f.left w.left Z.hom).inv ≫ (αLeft ▷ Z.hom) ≫ (g ≫ w).tri.hom := rfl
        _ = (α_ f.left w.left Z.hom).inv ≫ (f ≫ w).tri.hom := by rw [hαw]
        _ = f.left ◁ w.tri.hom ≫ f.tri.hom := by simp [comp_tri]
    exact ⟨{ left := β₀, w := htri }, TwoHom.ext hβ₀⟩

/-- If `postcomp A w.left` is faithful for all `A : K`, then `postcomp A w` is faithful for all
`A : PseudoSlice K X`. -/
theorem postcomp_faithful {U Z : PseudoSlice K X} (w : U ⟶ Z)
    (hw : ∀ A : K, (postcomp A w.left).Faithful) (A : PseudoSlice K X) :
    (postcomp A w).Faithful where
  map_injective {f g} β₁ β₂ h := by
    have : (postcomp A.left w.left).Faithful := hw A.left
    apply TwoHom.ext
    exact (postcomp A.left w.left).map_injective (congrArg TwoHom.left h)

/-- Representable fully faithfulness lifting in `PseudoSlice K X`: if `postcomp A w.left` is
fully faithful for every `A : K`, then `postcomp A w` is fully faithful for every
`A : PseudoSlice K X`. -/
theorem postcomp_fullyFaithful {U Z : PseudoSlice K X} (w : U ⟶ Z)
    (hw : ∀ A : K, (postcomp A w.left).Full ∧ (postcomp A w.left).Faithful)
    (A : PseudoSlice K X) :
    (postcomp A w).Full ∧ (postcomp A w).Faithful :=
  ⟨postcomp_full w (fun B ↦ (hw B).1) A, postcomp_faithful w (fun B ↦ (hw B).2) A⟩

end Lifting

end PseudoSlice

/-! ### 5. Concrete Non-`(2,1)` Witness in `Cat` -/

namespace CatLaxSliceWitness

/-- The walking arrow category `Fin 2` (`0 → 1`) as an object of `Cat.{0, 0}`. -/
abbrev walkingArrow : Cat.{0, 0} :=
  Cat.of (Fin 2)

/-- The discrete two-object category `Discrete Bool` as an object of `Cat.{0, 0}`. -/
abbrev discreteBool : Cat.{0, 0} :=
  Cat.of (Discrete Bool)

/-- The single-object terminal category `Discrete PUnit` as an object of `Cat.{0, 0}`. -/
abbrev unitCat : Cat.{0, 0} :=
  Cat.of (Discrete PUnit.{1})

/-- Constant functor `C ⥤ walkingArrow` at `i : Fin 2`. -/
def constFin2 (C : Type) [Category.{0} C] (i : Fin 2) : Cat.of C ⟶ walkingArrow :=
  ((Functor.const C).obj i).toCatHom

/-- Inclusion `unitCat ⟶ discreteBool` picking `b : Bool`. -/
def ptBool (b : Bool) : unitCat ⟶ discreteBool :=
  ((Functor.const (Discrete PUnit.{1})).obj (Discrete.mk b)).toCatHom

/-- Involution `discreteBool ⟶ discreteBool` swapping `false` and `true`. -/
def swapBool : discreteBool ⟶ discreteBool :=
  (Discrete.functor (fun b ↦ Discrete.mk (!b))).toCatHom

/-- Base object `Z` over `walkingArrow` with underlying category `discreteBool` and constant
projection `0`. -/
def objZ : LaxSlice Cat.{0, 0} walkingArrow :=
  ⟨discreteBool, constFin2 (Discrete Bool) 0⟩

/-- Object `U` over `walkingArrow` with underlying category `unitCat` and constant
projection `0`. -/
def objU : LaxSlice Cat.{0, 0} walkingArrow :=
  ⟨unitCat, constFin2 (Discrete PUnit.{1}) 0⟩

/-- Object `Y` over `walkingArrow` with underlying category `discreteBool` and constant
projection `1`. -/
def objY : LaxSlice Cat.{0, 0} walkingArrow :=
  ⟨discreteBool, constFin2 (Discrete Bool) 1⟩

/-- The inclusion `w : objU ⟶ objZ` with identity triangle `2`-cell. -/
def morW : objU ⟶ objZ where
  left := ptBool false
  tri := 𝟙 (ptBool false ≫ objZ.hom)

/-- `morW.tri` is an isomorphism in `Cat`. -/
instance isIso_morW_tri : IsIso morW.tri :=
  inferInstanceAs (IsIso (𝟙 _))

/-- A lax morphism `f : objY ⟶ objZ` whose triangle `2`-cell is the non-invertible morphism
`0 ⟶ 1` in `Fin 2`. -/
def morF : objY ⟶ objZ where
  left := swapBool
  tri :=
    Cat.Hom₂.ofNatTrans
      { app := fun _ ↦ (homOfLE (by decide : (0 : Fin 2) ≤ 1) : (0 : Fin 2) ⟶ 1)
        naturality := fun _ _ _ ↦ rfl }

/-- The triangle `2`-cell `morF.tri` is not an isomorphism, witnessing that `LaxSlice` over
`walkingArrow` strictly extends `PseudoSlice`. -/
theorem not_isIso_morF_tri : ¬ IsIso morF.tri := by
  intro h
  have hle : (1 : Fin 2) ≤ 0 :=
    leOfHom ((inv morF.tri).toNatTrans.app (Discrete.mk false) : (1 : Fin 2) ⟶ 0)
  exact absurd hle (by decide)

/-- Strict equality `𝟙 unitCat ≫ morW.left = ptBool true ≫ morF.left`. -/
theorem pullbackSquare_eq : 𝟙 unitCat ≫ morW.left = ptBool true ≫ morF.left := by
  rw [show (𝟙 unitCat ≫ morW.left) = morW.left from Category.id_comp morW.left]
  apply Cat.Hom.ext
  refine Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
  exact (Discrete.instSubsingletonDiscreteHom _ _).allEq _ _

/-- The lifted commutative square in `LaxSlice Cat.{0, 0} walkingArrow` commutes strictly. -/
theorem witness_liftPullback_condition :
    LaxSlice.liftPullbackFst morW morF (ptBool true) (𝟙 unitCat) pullbackSquare_eq ≫ morW =
      LaxSlice.liftPullbackSnd (ptBool true) ≫ morF :=
  LaxSlice.liftPullback_condition morW morF (ptBool true) (𝟙 unitCat) pullbackSquare_eq

/-- Postcomposition with `ptBool b` is fully faithful for every `A : Cat.{0, 0}`. -/
theorem postcomp_ptBool_fullyFaithful (b : Bool) (A : Cat.{0, 0}) :
    (postcomp A (ptBool b)).Full ∧ (postcomp A (ptBool b)).Faithful := by
  refine ⟨⟨fun {F G} α ↦ ?_⟩, ⟨fun {F G} η₁ η₂ h ↦ ?_⟩⟩
  · refine ⟨Cat.Hom₂.ofNatTrans
      { app := fun x ↦ @eqToHom (Discrete PUnit.{1}) _ _ _ (Subsingleton.elim _ _)
        naturality := fun _ _ _ ↦
          (Discrete.instSubsingletonDiscreteHom _ _).allEq _ _ }, ?_⟩
    apply Cat.Hom₂.ext; ext x
    exact (Discrete.instSubsingletonDiscreteHom _ _).allEq _ _
  · apply Cat.Hom₂.ext; ext x
    exact (Discrete.instSubsingletonDiscreteHom _ _).allEq _ _

/-- `postcomp A morW` is fully faithful for every `A : LaxSlice Cat.{0, 0} walkingArrow`. -/
theorem witness_postcomp_fullyFaithful (A : LaxSlice Cat.{0, 0} walkingArrow) :
    (postcomp A morW).Full ∧ (postcomp A morW).Faithful :=
  LaxSlice.postcomp_fullyFaithful morW (postcomp_ptBool_fullyFaithful false) A

/-- The hom-category `objY ⟶ objZ` in `LaxSlice Cat.{0, 0} walkingArrow` is `0`-essentially
small. -/
theorem witness_essentiallySmall_laxSlice : EssentiallySmall.{0} (objY ⟶ objZ) := by
  have : Small.{0} (objY.left ⟶ objZ.left) := small_self _
  have : LocallySmall.{0} (objY.left ⟶ walkingArrow) := locallySmall_self _
  have : LocallySmall.{0} (objY.left ⟶ objZ.left) := locallySmall_self _
  exact essentiallySmall_hom_laxSlice.{0, 0, 1, 0} objY objZ

/-- Non-emptiness of `objY ⟶ objZ` in `LaxSlice`, contrasted with emptiness of the corresponding
hom-type in `PseudoSlice`. -/
theorem laxSlice_nonempty_and_pseudoSlice_isEmpty :
    Nonempty (objY ⟶ objZ) ∧
      IsEmpty
        ((⟨discreteBool, constFin2 (Discrete Bool) 1⟩ : PseudoSlice Cat.{0, 0} walkingArrow) ⟶
          ⟨discreteBool, constFin2 (Discrete Bool) 0⟩) := by
  refine ⟨⟨morF⟩, ⟨fun g ↦ ?_⟩⟩
  have hle : (1 : Fin 2) ≤ 0 :=
    leOfHom (g.tri.inv.toNatTrans.app (Discrete.mk false) : (1 : Fin 2) ⟶ 0)
  exact absurd hle (by decide)

/-- Base object `Z` in `PseudoSlice Cat.{0, 0} walkingArrow` over `0`. -/
def objZPseudo : PseudoSlice Cat.{0, 0} walkingArrow :=
  ⟨discreteBool, constFin2 (Discrete Bool) 0⟩

/-- Object `U` in `PseudoSlice Cat.{0, 0} walkingArrow` over `0`. -/
def objUPseudo : PseudoSlice Cat.{0, 0} walkingArrow :=
  ⟨unitCat, constFin2 (Discrete PUnit.{1}) 0⟩

/-- Concrete `1`-morphism `morWPseudo : objUPseudo ⟶ objZPseudo` with identity `2`-iso triangle. -/
def morWPseudo : objUPseudo ⟶ objZPseudo where
  left := ptBool false
  tri := Iso.refl _

/-- Concrete `1`-morphism `morFPseudo : objZPseudo ⟶ objZPseudo` along `swapBool`. -/
def morFPseudo : objZPseudo ⟶ objZPseudo where
  left := swapBool
  tri := Iso.refl _

/-- Witness of `PseudoSlice.liftPullback_condition` on `Cat.{0, 0}` over `walkingArrow`. -/
theorem witness_pseudoSlice_liftPullback_condition :
    PseudoSlice.liftPullbackFst morWPseudo morFPseudo (ptBool true) (𝟙 unitCat) pullbackSquare_eq ≫
        morWPseudo =
      PseudoSlice.liftPullbackSnd (ptBool true) ≫ morFPseudo :=
  PseudoSlice.liftPullback_condition morWPseudo morFPseudo (ptBool true) (𝟙 unitCat)
    pullbackSquare_eq

/-- Concrete witness of `PseudoSlice.postcomp_fullyFaithful` on `Cat.{0, 0}` for `morWPseudo`. -/
theorem witness_pseudoSlice_postcomp_fullyFaithful (A : PseudoSlice Cat.{0, 0} walkingArrow) :
    (postcomp A morWPseudo).Full ∧ (postcomp A morWPseudo).Faithful :=
  PseudoSlice.postcomp_fullyFaithful morWPseudo (postcomp_ptBool_fullyFaithful false) A

/-- The hom-category between pseudo-slice objects over `walkingArrow` is `0`-essentially small. -/
theorem witness_essentiallySmall_pseudoSlice
    (Z₁ Z₂ : PseudoSlice Cat.{0, 0} walkingArrow) : EssentiallySmall.{0} (Z₁ ⟶ Z₂) := by
  have : Small.{0} (Z₁.left ⟶ Z₂.left) := small_self _
  have : LocallySmall.{0} (Z₁.left ⟶ walkingArrow) := locallySmall_self _
  have : LocallySmall.{0} (Z₁.left ⟶ Z₂.left) := locallySmall_self _
  exact essentiallySmall_hom_pseudoSlice.{0, 0, 1, 0} Z₁ Z₂

end CatLaxSliceWitness

end CategoryTheory.Bicategory
