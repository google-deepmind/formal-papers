module

public import PaperLib.CategoryTheory.Extriangulated.Defs
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Triangulated

import Mathlib.Algebra.Homology.SingleHomology

/-!
# Canonical Extriangulated Structure on Triangulated Categories

Every triangulated category `C` (`[Pretriangulated C] [IsTriangulated C]`) carries a canonical
Nakaoka–Palu extriangulated structure `ExtriangulatedStructure.ofTriangulated C` in which:

- the biadditive extension bifunctor `triangulatedExt C : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{v}` has
  objects `E(Z, A) = (Z ⟶ A⟦(1 : ℤ)⟧)`, covariant pushforward `a_* δ = δ ≫ a⟦(1 : ℤ)⟧'`, and
  contravariant pullback `c^* δ = c ≫ δ`;
- a three-term sequence `A ⟶[x] B ⟶[y] Z` realizes `δ : Z ⟶ A⟦(1 : ℤ)⟧` if and only if
  `Triangle.mk x y δ ∈ distTriang C`;
- every morphism in `C` is both an inflation (`ofTriangulated_isInflation`) and a deflation
  (`ofTriangulated_isDeflation`), and `(ofTriangulated C).ETriangle` embeds fully and
  faithfully into `Triangle C` with essential image the distinguished triangles
  (`ETriangle.toTriangleFunctor`).

Instantiating `ofTriangulated` on the homotopy category
`HomotopyCategory C (ComplexShape.up ℤ)` yields `ofHomotopyCategory C`, witnessed to be non-split
on `HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)` via the degree-zero stalk complex
of `ℤ` and multiplication by `2`.

## Main declarations

- `CategoryTheory.ExtriangulatedStructure.biproduct_distTriang`:
  binary direct sums of distinguished triangles in a pretriangulated category are distinguished.
- `CategoryTheory.ExtriangulatedStructure.triangulatedExt`,
  `CategoryTheory.ExtriangulatedStructure.triangulatedRealization`:
  the extension bifunctor `Hom_C(-, (-)[1])` and its realization assignment on equivalence
  classes of three-term sequences.
- `CategoryTheory.ExtriangulatedStructure.ofTriangulated`:
  canonical `ExtriangulatedStructure.{v} C` on any triangulated category `C`.
- `CategoryTheory.ExtriangulatedStructure.ofTriangulated_E`,
  `CategoryTheory.ExtriangulatedStructure.ofTriangulated_E_obj_obj`,
  `CategoryTheory.ExtriangulatedStructure.ofTriangulated_pushforward_apply`,
  `CategoryTheory.ExtriangulatedStructure.ofTriangulated_pullback_apply`,
  `CategoryTheory.ExtriangulatedStructure.ofTriangulated_realizes_iff`,
  `CategoryTheory.ExtriangulatedStructure.ofTriangulated_isConflation_iff`,
  `CategoryTheory.ExtriangulatedStructure.ofTriangulated_isInflation`,
  `CategoryTheory.ExtriangulatedStructure.ofTriangulated_isDeflation`:
  characterizations of extensions, functorial actions, realizations, conflations, inflations, and
  deflations in `ofTriangulated C`.
- `CategoryTheory.ExtriangulatedStructure.ETriangle.toTriangle`,
  `CategoryTheory.ExtriangulatedStructure.ETriangle.toTriangle_distinguished`,
  `CategoryTheory.ExtriangulatedStructure.ETriangle.ofDistTriang`,
  `CategoryTheory.ExtriangulatedStructure.ETriangle.toTriangleFunctor`:
  fully faithful functorial embedding from `(ofTriangulated C).ETriangle` into `Triangle C`.
- `CategoryTheory.ExtriangulatedStructure.ofHomotopyCategory`:
  canonical extriangulated structure on `HomotopyCategory C (ComplexShape.up ℤ)`.
- `CategoryTheory.ExtriangulatedStructure.exists_nonSplit_isConflation_of_not_isZero`,
  `CategoryTheory.ExtriangulatedStructure.exists_nonSplit_etriangle_homotopyCategory`:
  non-degenerate non-split witnesses in general triangulated categories and in
  `HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)`.

## References

* Jing He, Chenbei Xie, Panyue Zhou, *Homotopy cartesian squares in extriangulated categories*,
  arXiv:2206.11429 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory.ExtriangulatedStructure

open CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated ZeroObject

universe v u

section Biproducts

private abbrev pairFam {D : Type*} (X Y : D) : WalkingPair → D
  | WalkingPair.left => X
  | WalkingPair.right => Y

private lemma isIso_piLift_biprod {C : Type u} [Category.{v} C] [Preadditive C]
    {X Y : C} [HasBinaryBiproduct X Y] {f : WalkingPair → C} [HasProduct f]
    (hL : f WalkingPair.left = X) (hR : f WalkingPair.right = Y)
    (π : ∀ j, X ⊞ Y ⟶ f j)
    (hπL : π WalkingPair.left = biprod.fst ≫ eqToHom hL.symm)
    (hπR : π WalkingPair.right = biprod.snd ≫ eqToHom hR.symm) :
    IsIso (Pi.lift π) := by
  subst hL hR
  refine ⟨⟨biprod.lift (Pi.π f WalkingPair.left) (Pi.π f WalkingPair.right), ?_, ?_⟩⟩
  · apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.id_comp, limit.lift_π]
      simp [hπL]
    · rw [Category.assoc, biprod.lift_snd, Category.id_comp, limit.lift_π]
      simp [hπR]
  · apply Pi.hom_ext
    rintro (_ | _)
    · rw [Category.assoc, limit.lift_π]
      simp [hπL]
    · rw [Category.assoc, limit.lift_π]
      simp [hπR]

/-- Binary direct sums of distinguished triangles in a pretriangulated category are
distinguished. -/
theorem biproduct_distTriang {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {A B Z A' B' Z' : C}
    {x : A ⟶ B} {y : B ⟶ Z} {δ : Z ⟶ A⟦(1 : ℤ)⟧}
    {x' : A' ⟶ B'} {y' : B' ⟶ Z'} {δ' : Z' ⟶ A'⟦(1 : ℤ)⟧}
    (h : Triangle.mk x y δ ∈ distTriang C) (h' : Triangle.mk x' y' δ' ∈ distTriang C) :
    Triangle.mk (biprod.map x x') (biprod.map y y')
      (biprod.fst ≫ δ ≫ (biprod.inl : A ⟶ A ⊞ A')⟦(1 : ℤ)⟧' +
        biprod.snd ≫ δ' ≫ (biprod.inr : A' ⟶ A ⊞ A')⟦(1 : ℤ)⟧') ∈ distTriang C := by
  let T₀ : Triangle C := Triangle.mk (biprod.map x x') (biprod.map y y')
    (biprod.fst ≫ δ ≫ (biprod.inl : A ⟶ A ⊞ A')⟦(1 : ℤ)⟧' +
      biprod.snd ≫ δ' ≫ (biprod.inr : A' ⟶ A ⊞ A')⟦(1 : ℤ)⟧')
  let fam : WalkingPair → Triangle C := pairFam (Triangle.mk x y δ) (Triangle.mk x' y' δ')
  have hfam : ∀ j, fam j ∈ distTriang C
    | WalkingPair.left => h
    | WalkingPair.right => h'
  have hprod := productTriangle_distinguished fam hfam
  let φleft : T₀ ⟶ Triangle.mk x y δ :=
    { hom₁ := biprod.fst
      hom₂ := biprod.fst
      hom₃ := biprod.fst
      comm₁ := by simp [T₀]
      comm₂ := by simp [T₀]
      comm₃ := by
        dsimp [T₀]
        simp only [Preadditive.add_comp, Category.assoc, ← Functor.map_comp,
          biprod.inl_fst, biprod.inr_fst, Functor.map_id, Functor.map_zero,
          Category.comp_id, Limits.comp_zero, add_zero] }
  let φright : T₀ ⟶ Triangle.mk x' y' δ' :=
    { hom₁ := biprod.snd
      hom₂ := biprod.snd
      hom₃ := biprod.snd
      comm₁ := by simp [T₀]
      comm₂ := by simp [T₀]
      comm₃ := by
        dsimp [T₀]
        simp only [Preadditive.add_comp, Category.assoc, ← Functor.map_comp,
          biprod.inl_snd, biprod.inr_snd, Functor.map_id, Functor.map_zero,
          Category.comp_id, Limits.comp_zero, zero_add] }
  let φ : ∀ j, T₀ ⟶ fam j
    | WalkingPair.left => φleft
    | WalkingPair.right => φright
  let Φ : T₀ ⟶ productTriangle fam := productTriangle.lift fam φ
  have hIso₁ : IsIso Φ.hom₁ :=
    isIso_piLift_biprod (f := fun j ↦ (fam j).obj₁) rfl rfl (fun j ↦ (φ j).hom₁)
      (by simp [φ, φleft]; rfl) (by simp [φ, φright]; rfl)
  have hIso₂ : IsIso Φ.hom₂ :=
    isIso_piLift_biprod (f := fun j ↦ (fam j).obj₂) rfl rfl (fun j ↦ (φ j).hom₂)
      (by simp [φ, φleft]; rfl) (by simp [φ, φright]; rfl)
  have hIso₃ : IsIso Φ.hom₃ :=
    isIso_piLift_biprod (f := fun j ↦ (fam j).obj₃) rfl rfl (fun j ↦ (φ j).hom₃)
      (by simp [φ, φleft]; rfl) (by simp [φ, φright]; rfl)
  have hIsoΦ : IsIso Φ := by
    apply Triangle.isIso_of_isIsos
    all_goals assumption
  exact isomorphic_distinguished _ hprod _ (asIso Φ)

end Biproducts

section TriangulatedExtension

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- The extension bifunctor `E(Z, A) = Hom_C(Z, A⟦1⟧)` of a preadditive category `C` equipped
with a shift `ℤ`-action. -/
noncomputable def triangulatedExt : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{v} where
  obj Z :=
    { obj := fun A ↦ AddCommGrpCat.of (Z.unop ⟶ A⟦(1 : ℤ)⟧)
      map := fun {A A'} a ↦ AddCommGrpCat.ofHom
        { toFun := fun δ ↦ δ ≫ a⟦(1 : ℤ)⟧'
          map_zero' := by simp
          map_add' := fun _ _ ↦ by simp }
      map_id := fun _ ↦ by ext δ; simp
      map_comp := fun _ _ ↦ by ext δ; simp }
  map {Z Z'} c :=
    { app := fun _ ↦ AddCommGrpCat.ofHom
        { toFun := fun δ ↦ c.unop ≫ δ
          map_zero' := by simp
          map_add' := fun _ _ ↦ by simp }
      naturality := fun _ _ _ ↦ by ext δ; simp }
  map_id _ := NatTrans.ext (funext fun _ ↦ by ext δ; simp)
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ by ext δ; simp)

/-- Contravariant additivity instance for `triangulatedExt C`. -/
instance instAdditiveTriangulatedExt : (triangulatedExt C).Additive where
  map_add {Z Z' c₁ c₂} := by
    ext A δ
    let δ' : Z.unop ⟶ A⟦(1 : ℤ)⟧ := δ
    exact show (c₁ + c₂).unop ≫ δ' = c₁.unop ≫ δ' + c₂.unop ≫ δ' by
      rw [unop_add, Preadditive.add_comp]

/-- Covariant additivity instance for `(triangulatedExt C).obj Z`. -/
instance instAdditiveTriangulatedExtObj [∀ n : ℤ, (shiftFunctor C n).Additive] (Z : Cᵒᵖ) :
    ((triangulatedExt C).obj Z).Additive where
  map_add {A A' a₁ a₂} := by
    ext δ
    let δ' : Z.unop ⟶ A⟦(1 : ℤ)⟧ := δ
    exact show δ' ≫ (a₁ + a₂)⟦(1 : ℤ)⟧' = δ' ≫ a₁⟦(1 : ℤ)⟧' + δ' ≫ a₂⟦(1 : ℤ)⟧' by
      rw [Functor.map_add, Preadditive.comp_add]

/-- Object evaluation of `triangulatedExt C` at `(Z, A)`. -/
lemma triangulatedExt_obj_obj (Z : Cᵒᵖ) (A : C) :
    ((triangulatedExt C).obj Z).obj A = AddCommGrpCat.of (Z.unop ⟶ A⟦(1 : ℤ)⟧) := rfl

/-- Covariant pushforward under `triangulatedExt C` is postcomposition with `a⟦1⟧'`. -/
@[simp]
lemma triangulatedExt_pushforward {C₀ A A' : C} (a : A ⟶ A') (δ : C₀ ⟶ A⟦(1 : ℤ)⟧) :
    extPushforward (triangulatedExt C) a δ = δ ≫ a⟦(1 : ℤ)⟧' := rfl

/-- Contravariant pullback under `triangulatedExt C` is precomposition with `c`. -/
@[simp]
lemma triangulatedExt_pullback {C₀ C' A : C} (c : C' ⟶ C₀) (δ : C₀ ⟶ A⟦(1 : ℤ)⟧) :
    extPullback (triangulatedExt C) c δ = c ≫ δ := rfl

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- Canonical realization on a pretriangulated category: sends `δ : Z ⟶ A⟦1⟧` to the
equivalence class of a distinguished triangle `A ⟶ B ⟶ Z ⟶[δ] A⟦1⟧`. -/
@[no_expose] noncomputable def triangulatedRealization {Z A : C}
    (δ : Z ⟶ A⟦(1 : ℤ)⟧) : ThreeTermSeqClass C A Z :=
  ThreeTermSeqClass.mk
    ⟨(distinguished_cocone_triangle₂ (C := C) δ).choose,
      (distinguished_cocone_triangle₂ (C := C) δ).choose_spec.choose,
      (distinguished_cocone_triangle₂ (C := C) δ).choose_spec.choose_spec.choose⟩

variable {C}

/-- A three-term sequence `T` lies in `triangulatedRealization C δ` if and only if
`Triangle.mk T.hom₁ T.hom₂ δ` is distinguished in `C`. -/
theorem triangulatedRealization_eq_mk_iff {Z A : C}
    (δ : Z ⟶ A⟦(1 : ℤ)⟧) (T : ThreeTermSeq C A Z) :
    triangulatedRealization C δ = ThreeTermSeqClass.mk T ↔
      Triangle.mk T.hom₁ T.hom₂ δ ∈ distTriang C := by
  let h := distinguished_cocone_triangle₂ (C := C) δ
  let T₀ : ThreeTermSeq C A Z := ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose⟩
  have h₀ : Triangle.mk T₀.hom₁ T₀.hom₂ δ ∈ distTriang C := h.choose_spec.choose_spec.choose_spec
  change ThreeTermSeqClass.mk T₀ = ThreeTermSeqClass.mk T ↔ _
  rw [ThreeTermSeqClass.mk_eq_mk_iff]
  constructor
  · rintro ⟨b, hb₁, hb₂⟩
    refine isomorphic_distinguished _ h₀ _ ?_
    exact Triangle.isoMk _ _ (Iso.refl A) b.symm (Iso.refl Z)
      (by dsimp; rw [Category.id_comp, ← hb₁, Category.assoc, b.hom_inv_id, Category.comp_id])
      (by dsimp; rw [Category.comp_id, ← hb₂, b.inv_hom_id_assoc])
      (by dsimp; rw [Functor.map_id, Category.comp_id, Category.id_comp])
  · intro hT
    let iso := isoTriangleOfIso₁₃ _ _ h₀ hT (Iso.refl A) (Iso.refl Z) (by simp)
    refine ⟨Triangle.π₂.mapIso iso, ?_, ?_⟩
    · have hid : iso.hom.hom₁ = 𝟙 A := by simp [iso]
      have h₁ := iso.hom.comm₁
      dsimp at h₁ ⊢
      rw [hid, Category.id_comp] at h₁
      exact h₁
    · have hid : iso.hom.hom₃ = 𝟙 Z := by simp [iso]
      have h₂ := iso.hom.comm₂
      dsimp at h₂ ⊢
      rw [hid, Category.comp_id] at h₂
      exact h₂.symm

end TriangulatedExtension

section Triangulated

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- Canonical extriangulated structure on any triangulated category `C`, with extension bifunctor
`E(Z, A) = (Z ⟶ A⟦(1 : ℤ)⟧)` and realizations given by distinguished triangles in `C`. -/
noncomputable def ofTriangulated : ExtriangulatedStructure.{v} C where
  E := triangulatedExt C
  additive_E := inferInstance
  additive_obj := inferInstance
  realization := triangulatedRealization C
  isAdditiveRealization :=
    { isRealization := by
        intro Z A Z' A' δ δ' a c hac T T' hT hT'
        have hac' : (δ : Z ⟶ A⟦(1 : ℤ)⟧) ≫ a⟦(1 : ℤ)⟧' = c ≫ (δ' : Z' ⟶ A'⟦(1 : ℤ)⟧) := hac
        have h₁ : Triangle.mk T.hom₁ T.hom₂ (δ : Z ⟶ A⟦(1 : ℤ)⟧) ∈ distTriang C :=
          (triangulatedRealization_eq_mk_iff (δ : Z ⟶ A⟦(1 : ℤ)⟧) T).mp hT
        have h₂ : Triangle.mk T'.hom₁ T'.hom₂ (δ' : Z' ⟶ A'⟦(1 : ℤ)⟧) ∈ distTriang C :=
          (triangulatedRealization_eq_mk_iff (δ' : Z' ⟶ A'⟦(1 : ℤ)⟧) T').mp hT'
        obtain ⟨b, hb₁, hb₂⟩ := complete_distinguished_triangle_morphism₂ _ _ h₁ h₂ a c hac'
        exact ⟨b, hb₁, hb₂.symm⟩
      map_zero := fun Z A ↦ by
        rw [ThreeTermSeqClass.split_def]
        exact (triangulatedRealization_eq_mk_iff (0 : Z ⟶ A⟦(1 : ℤ)⟧)
          (ThreeTermSeq.split A Z)).mpr (binaryBiproductTriangle_distinguished A Z)
      map_biprod := fun {C₁ A₁ C₂ A₂} δ₁ δ₂ ↦ by
        obtain ⟨T₁, hT₁⟩ := Quotient.exists_rep (triangulatedRealization C δ₁)
        obtain ⟨T₂, hT₂⟩ := Quotient.exists_rep (triangulatedRealization C δ₂)
        change ThreeTermSeqClass.mk T₁ = triangulatedRealization C δ₁ at hT₁
        change ThreeTermSeqClass.mk T₂ = triangulatedRealization C δ₂ at hT₂
        have hd₁ : Triangle.mk T₁.hom₁ T₁.hom₂ (δ₁ : C₁ ⟶ A₁⟦(1 : ℤ)⟧) ∈ distTriang C :=
          (triangulatedRealization_eq_mk_iff (δ₁ : C₁ ⟶ A₁⟦(1 : ℤ)⟧) T₁).mp hT₁.symm
        have hd₂ : Triangle.mk T₂.hom₁ T₂.hom₂ (δ₂ : C₂ ⟶ A₂⟦(1 : ℤ)⟧) ∈ distTriang C :=
          (triangulatedRealization_eq_mk_iff (δ₂ : C₂ ⟶ A₂⟦(1 : ℤ)⟧) T₂).mp hT₂.symm
        rw [← hT₁, ← hT₂, ThreeTermSeqClass.biprod_mk]
        refine (triangulatedRealization_eq_mk_iff _ (T₁.biprod T₂)).mpr ?_
        have hbip := biproduct_distTriang hd₁ hd₂
        have heq : (CategoryTheory.biprodExt (triangulatedExt C) δ₁ δ₂ :
              C₁ ⊞ C₂ ⟶ (A₁ ⊞ A₂)⟦(1 : ℤ)⟧) =
            biprod.fst ≫ (δ₁ : C₁ ⟶ A₁⟦(1 : ℤ)⟧) ≫ (biprod.inl : A₁ ⟶ A₁ ⊞ A₂)⟦(1 : ℤ)⟧' +
              biprod.snd ≫ (δ₂ : C₂ ⟶ A₂⟦(1 : ℤ)⟧) ≫ (biprod.inr : A₂ ⟶ A₁ ⊞ A₂)⟦(1 : ℤ)⟧' :=
          congrArg₂ (· + ·)
            (Category.assoc biprod.fst (δ₁ : C₁ ⟶ A₁⟦(1 : ℤ)⟧)
              ((biprod.inl : A₁ ⟶ A₁ ⊞ A₂)⟦(1 : ℤ)⟧'))
            (Category.assoc biprod.snd (δ₂ : C₂ ⟶ A₂⟦(1 : ℤ)⟧)
              ((biprod.inr : A₂ ⟶ A₁ ⊞ A₂)⟦(1 : ℤ)⟧'))
        rw [heq]
        exact hbip }
  et3 {C₀ A C' A' δ δ' T T'} hT hT' {a b} hab := by
    have h₁ : Triangle.mk T.hom₁ T.hom₂ (δ : C₀ ⟶ A⟦(1 : ℤ)⟧) ∈ distTriang C :=
      (triangulatedRealization_eq_mk_iff (δ : C₀ ⟶ A⟦(1 : ℤ)⟧) T).mp hT
    have h₂ : Triangle.mk T'.hom₁ T'.hom₂ (δ' : C' ⟶ A'⟦(1 : ℤ)⟧) ∈ distTriang C :=
      (triangulatedRealization_eq_mk_iff (δ' : C' ⟶ A'⟦(1 : ℤ)⟧) T').mp hT'
    obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism _ _ h₁ h₂ a b hab
    exact ⟨c, hc₂, hc₁⟩
  et3Op {C₀ A C' A' δ δ' T T'} hT hT' {b c} hbc := by
    have h₁ : Triangle.mk T.hom₁ T.hom₂ (δ : C₀ ⟶ A⟦(1 : ℤ)⟧) ∈ distTriang C :=
      (triangulatedRealization_eq_mk_iff (δ : C₀ ⟶ A⟦(1 : ℤ)⟧) T).mp hT
    have h₂ : Triangle.mk T'.hom₁ T'.hom₂ (δ' : C' ⟶ A'⟦(1 : ℤ)⟧) ∈ distTriang C :=
      (triangulatedRealization_eq_mk_iff (δ' : C' ⟶ A'⟦(1 : ℤ)⟧) T').mp hT'
    obtain ⟨a, ha₁, ha₂⟩ := complete_distinguished_triangle_morphism₁ _ _ h₁ h₂ b c hbc.symm
    exact ⟨a, ha₂, ha₁⟩
  et4 {A B C₀ D F f f' g g' δ δ'} hf hg := by
    have h₁ : Triangle.mk f f' (δ : D ⟶ A⟦(1 : ℤ)⟧) ∈ distTriang C :=
      (triangulatedRealization_eq_mk_iff (δ : D ⟶ A⟦(1 : ℤ)⟧) ⟨B, f, f'⟩).mp hf
    have h₂ : Triangle.mk g g' (δ' : F ⟶ B⟦(1 : ℤ)⟧) ∈ distTriang C :=
      (triangulatedRealization_eq_mk_iff (δ' : F ⟶ B⟦(1 : ℤ)⟧) ⟨C₀, g, g'⟩).mp hg
    obtain ⟨E₀, h', δ'', hfg⟩ := distinguished_cocone_triangle (f ≫ g)
    let o := Triangulated.someOctahedron rfl h₁ h₂ hfg
    refine ⟨E₀, h', o.m₁, o.m₃, δ'', ?_, o.comm₁, o.comm₃, ?_, o.comm₂, o.comm₄⟩
    · exact (triangulatedRealization_eq_mk_iff δ'' ⟨C₀, f ≫ g, h'⟩).mpr hfg
    · exact (triangulatedRealization_eq_mk_iff _ ⟨E₀, o.m₁, o.m₃⟩).mpr o.mem
  et4Op {A B C₀ D F f f' g g' δ δ'} hf hg := by
    have h₁ : Triangle.mk f f' (δ : A ⟶ D⟦(1 : ℤ)⟧) ∈ distTriang C :=
      (triangulatedRealization_eq_mk_iff (δ : A ⟶ D⟦(1 : ℤ)⟧) ⟨B, f, f'⟩).mp hf
    have h₂ : Triangle.mk g g' (δ' : B ⟶ F⟦(1 : ℤ)⟧) ∈ distTriang C :=
      (triangulatedRealization_eq_mk_iff (δ' : B ⟶ F⟦(1 : ℤ)⟧) ⟨C₀, g, g'⟩).mp hg
    obtain ⟨E₀, h, δ'', hgf⟩ := distinguished_cocone_triangle₁ (g' ≫ f')
    let o := Triangulated.someOctahedron' rfl h₂ h₁ hgf
    refine ⟨E₀, h, o.m₁, o.m₃, δ'', ?_, o.comm₄, o.comm₁, ?_, o.comm₃, o.comm₂.symm⟩
    · exact (triangulatedRealization_eq_mk_iff δ'' ⟨C₀, h, g' ≫ f'⟩).mpr hgf
    · exact (triangulatedRealization_eq_mk_iff _ ⟨E₀, o.m₁, o.m₃⟩).mpr o.mem

section API

/-- The extension bifunctor of `ofTriangulated C` is `triangulatedExt C`. -/
lemma ofTriangulated_E : (ofTriangulated C).E = triangulatedExt C := rfl

/-- Object evaluation of `(ofTriangulated C).E` at `(Z, A)` is `Z ⟶ A⟦1⟧`. -/
lemma ofTriangulated_E_obj_obj (Z A : C) :
    ((ofTriangulated C).E.obj (Opposite.op Z)).obj A = (Z ⟶ A⟦(1 : ℤ)⟧) := rfl

variable {C}

/-- Covariant pushforward in `ofTriangulated C` is postcomposition with `a⟦1⟧'`. -/
@[simp, grind =]
lemma ofTriangulated_pushforward_apply {A A' Z : C} (a : A ⟶ A') (δ : Z ⟶ A⟦(1 : ℤ)⟧) :
    (ofTriangulated C).pushforward a δ = δ ≫ a⟦(1 : ℤ)⟧' := rfl

/-- Contravariant pullback in `ofTriangulated C` is precomposition with `c`. -/
@[simp, grind =]
lemma ofTriangulated_pullback_apply {Z' Z A : C} (c : Z' ⟶ Z) (δ : Z ⟶ A⟦(1 : ℤ)⟧) :
    (ofTriangulated C).pullback c δ = c ≫ δ := rfl

/-- A three-term sequence realizes `δ` in `ofTriangulated C` iff its triangle is distinguished. -/
@[simp, grind =]
lemma ofTriangulated_realizes_iff {A Z : C} (δ : Z ⟶ A⟦(1 : ℤ)⟧) (T : ThreeTermSeq C A Z) :
    (ofTriangulated C).Realizes δ T ↔ Triangle.mk T.hom₁ T.hom₂ δ ∈ distTriang C :=
  triangulatedRealization_eq_mk_iff δ T

/-- Conflations of `ofTriangulated C` are sequences completing to a distinguished triangle. -/
@[simp]
lemma ofTriangulated_isConflation_iff {A B Z : C} (x : A ⟶ B) (y : B ⟶ Z) :
    (ofTriangulated C).IsConflation x y ↔
      ∃ δ : Z ⟶ A⟦(1 : ℤ)⟧, Triangle.mk x y δ ∈ distTriang C :=
  ⟨fun ⟨δ, hδ⟩ ↦ ⟨δ, (ofTriangulated_realizes_iff (δ : Z ⟶ A⟦(1 : ℤ)⟧) ⟨B, x, y⟩).mp hδ⟩,
   fun ⟨δ, hδ⟩ ↦ ⟨δ, (ofTriangulated_realizes_iff δ ⟨B, x, y⟩).mpr hδ⟩⟩

/-- Every morphism in a triangulated category `C` is an inflation in `ofTriangulated C`. -/
theorem ofTriangulated_isInflation {A B : C} (f : A ⟶ B) : (ofTriangulated C).IsInflation f := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  exact ⟨Z, g, (ofTriangulated_isConflation_iff f g).mpr ⟨δ, hT⟩⟩

/-- Every morphism in a triangulated category `C` is a deflation in `ofTriangulated C`. -/
theorem ofTriangulated_isDeflation {B Z : C} (g : B ⟶ Z) : (ofTriangulated C).IsDeflation g := by
  obtain ⟨A, f, δ, hT⟩ := distinguished_cocone_triangle₁ g
  exact ⟨A, f, (ofTriangulated_isConflation_iff f g).mpr ⟨δ, hT⟩⟩

/-- Underlying `Triangle C` of an $\mathbb{E}$-triangle in `ofTriangulated C`. -/
@[simps!]
noncomputable def ETriangle.toTriangle (T : (ofTriangulated C).ETriangle) : Triangle C :=
  Triangle.mk T.hom₁ T.hom₂ T.ext

/-- The underlying `Triangle C` of any `T : (ofTriangulated C).ETriangle` is distinguished. -/
theorem ETriangle.toTriangle_distinguished (T : (ofTriangulated C).ETriangle) :
    T.toTriangle ∈ distTriang C :=
  (ofTriangulated_realizes_iff T.ext ⟨T.obj₂, T.hom₁, T.hom₂⟩).mp T.realizes

/-- Package any distinguished triangle `T ∈ distTriang C` as an $\mathbb{E}$-triangle in
`ofTriangulated C`. -/
@[simps]
noncomputable def ETriangle.ofDistTriang (T : Triangle C) (hT : T ∈ distTriang C) :
    (ofTriangulated C).ETriangle where
  obj₁ := T.obj₁
  obj₂ := T.obj₂
  obj₃ := T.obj₃
  hom₁ := T.mor₁
  hom₂ := T.mor₂
  ext := T.mor₃
  realizes := (ofTriangulated_realizes_iff T.mor₃ ⟨T.obj₂, T.mor₁, T.mor₂⟩).mpr hT

variable (C) in
/-- Fully faithful functor `(ofTriangulated C).ETriangle ⥤ Triangle C` sending an
$\mathbb{E}$-triangle to its underlying distinguished triangle. -/
@[simps]
noncomputable def ETriangle.toTriangleFunctor : (ofTriangulated C).ETriangle ⥤ Triangle C where
  obj T := T.toTriangle
  map f :=
    { hom₁ := f.hom₁
      hom₂ := f.hom₂
      hom₃ := f.hom₃
      comm₁ := f.comm₁₂
      comm₂ := f.comm₂₃.symm
      comm₃ := f.isExtMorphism }

/-- `ETriangle.toTriangleFunctor C` is full. -/
noncomputable instance ETriangle.instFullToTriangleFunctor :
    (ETriangle.toTriangleFunctor C).Full where
  map_surjective f :=
    ⟨⟨f.hom₁, f.hom₂, f.hom₃, f.comm₁, f.comm₂.symm, f.comm₃⟩, by ext <;> rfl⟩

/-- `ETriangle.toTriangleFunctor C` is faithful. -/
instance ETriangle.instFaithfulToTriangleFunctor :
    (ETriangle.toTriangleFunctor C).Faithful where
  map_injective {T T'} f g hfg := by
    ext
    · exact congrArg TriangleMorphism.hom₁ hfg
    · exact congrArg TriangleMorphism.hom₂ hfg
    · exact congrArg TriangleMorphism.hom₃ hfg

end API

end Triangulated

section HomotopyCategory

/-- Canonical extriangulated structure on the homotopy category
`HomotopyCategory C (ComplexShape.up ℤ)` of cochain complexes over an additive category `C`. -/
noncomputable def ofHomotopyCategory (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] :
    ExtriangulatedStructure.{v} (HomotopyCategory C (ComplexShape.up ℤ)) :=
  ofTriangulated (HomotopyCategory C (ComplexShape.up ℤ))

/-- Definitional unfolding of `ofHomotopyCategory C`. -/
lemma ofHomotopyCategory_def (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] :
    ofHomotopyCategory C = ofTriangulated (HomotopyCategory C (ComplexShape.up ℤ)) := rfl

end HomotopyCategory

section Witnesses

/-- In any triangulated category `C` with a non-zero object `A`, there exists a non-split
$\mathbb{E}$-triangle `A⟦(-1 : ℤ)⟧ ⟶ 0 ⟶ A` whose extension class `δ` is an isomorphism
and non-zero. -/
theorem exists_nonSplit_isConflation_of_not_isZero {C : Type u} [Category.{v} C]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    {A : C} (hA : ¬ IsZero A) :
    ∃ (X : C) (δ : ((ofTriangulated C).E.obj (Opposite.op A)).obj X),
      (ofTriangulated C).Realizes δ ⟨(0 : C), 0, 0⟩ ∧ δ ≠ 0 ∧ ¬ IsZero X := by
  let X : C := A⟦(-1 : ℤ)⟧
  let e : A ≅ X⟦(1 : ℤ)⟧ := (shiftFunctorCompIsoId C (-1 : ℤ) (1 : ℤ) (by omega)).symm.app A
  have hT : Triangle.mk (0 : X ⟶ 0) (0 : (0 : C) ⟶ A) e.hom ∈ distTriang C := by
    refine isomorphic_distinguished _ (contractible_distinguished₂ X) _ ?_
    refine Triangle.isoMk _ _ (Iso.refl X) (Iso.refl 0) e (by simp) (by simp) ?_
    dsimp; simp
  refine ⟨X, e.hom, (ofTriangulated_realizes_iff e.hom ⟨0, 0, 0⟩).mpr hT, ?_, ?_⟩
  · intro hz
    have hz' : e.hom = (0 : A ⟶ X⟦(1 : ℤ)⟧) := hz
    have hZ : IsZero A := by
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 A = e.hom ≫ e.inv := e.hom_inv_id.symm
        _ = 0 := by rw [hz', zero_comp]
    exact hA hZ
  · intro hX
    have hX1 : IsZero (X⟦(1 : ℤ)⟧) := (shiftFunctor C 1).map_isZero hX
    exact hA (hX1.of_iso e)

/-- Non-degenerate non-split witness in `HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)`:
there exists an $\mathbb{E}$-triangle `X ⟶[f] X ⟶[g] Z ⟶[δ]` whose three objects are non-zero
and whose three morphisms are all non-zero. -/
theorem exists_nonSplit_etriangle_homotopyCategory :
    ∃ (X Z : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))
      (f : X ⟶ X) (g : X ⟶ Z)
      (δ : ((ofHomotopyCategory (ModuleCat.{0} ℤ)).E.obj (Opposite.op Z)).obj X),
      (ofHomotopyCategory (ModuleCat.{0} ℤ)).Realizes δ ⟨X, f, g⟩ ∧
        f ≠ 0 ∧ g ≠ 0 ∧ δ ≠ 0 ∧ ¬ IsZero X ∧ ¬ IsZero Z := by
  let K := (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
    (ModuleCat.of ℤ ℤ)
  let X : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) :=
    (HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).obj K
  let f : X ⟶ X := (2 : ℤ) • 𝟙 X
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  let H0 := HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0
  let isoZ : H0.obj X ≅ ModuleCat.of ℤ ℤ :=
    ((HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).app K).trans
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ))
  have hnot_factor : ∀ r : X ⟶ X, f ≫ r ≠ 𝟙 X := by
    intro r hr
    have hmap := congrArg (fun φ : X ⟶ X ↦ isoZ.inv ≫ H0.map φ ≫ isoZ.hom) hr
    dsimp only [f] at hmap
    simp only [Functor.map_zsmul, Functor.map_id, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.id_comp, isoZ.inv_hom_id] at hmap
    have h1 := congrArg (fun ψ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ ψ (1 : ℤ)) hmap
    change ((2 : ℤ) • (isoZ.inv ≫ H0.map r ≫ isoZ.hom)) (1 : ℤ) = (1 : ℤ) at h1
    change (2 : ℤ) * ((isoZ.inv ≫ H0.map r ≫ isoZ.hom) (1 : ℤ)) = (1 : ℤ) at h1
    lia
  have hnot_sec : ∀ s : X ⟶ X, s ≫ f ≠ 𝟙 X := by
    intro s hs
    have hmap := congrArg (fun φ : X ⟶ X ↦ isoZ.inv ≫ H0.map φ ≫ isoZ.hom) hs
    dsimp only [f] at hmap
    simp only [Functor.map_zsmul, Functor.map_id, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.comp_id, Category.id_comp, isoZ.inv_hom_id] at hmap
    have h1 := congrArg (fun ψ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ ψ (1 : ℤ)) hmap
    change (2 : ℤ) * ((isoZ.inv ≫ H0.map s ≫ isoZ.hom) (1 : ℤ)) = (1 : ℤ) at h1
    lia
  have hf : f ≠ 0 := by
    intro h0
    have hmap := congrArg (fun φ : X ⟶ X ↦ isoZ.inv ≫ H0.map φ ≫ isoZ.hom) h0
    dsimp only [f] at hmap
    simp only [Functor.map_zsmul, Functor.map_id, Functor.map_zero, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.id_comp, isoZ.inv_hom_id, comp_zero, zero_comp] at hmap
    have h1 := congrArg (fun ψ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ ψ (1 : ℤ)) hmap
    change (2 : ℤ) * (1 : ℤ) = 0 at h1
    lia
  have hg : g ≠ 0 := by
    intro h0
    have : Epi f := Triangle.epi₁ (Triangle.mk f g δ) hT h0
    have : IsSplitEpi f := isSplitEpi_of_epi f
    exact hnot_sec (section_ f) (IsSplitEpi.id f)
  have hδ : δ ≠ 0 := by
    intro h0
    have : Mono f := Triangle.mono₁ (Triangle.mk f g δ) hT h0
    have : IsSplitMono f := isSplitMono_of_mono f
    exact hnot_factor (retraction f) (IsSplitMono.id f)
  have hX : ¬ IsZero X := fun h0 ↦ hf (h0.eq_of_src _ _)
  have hZ : ¬ IsZero Z := by
    intro h0
    have : IsIso f := (Triangle.isZero₃_iff_isIso₁ (Triangle.mk f g δ) hT).mp h0
    exact hnot_factor (inv f) (IsIso.hom_inv_id f)
  exact ⟨X, Z, f, g, δ, (ofTriangulated_realizes_iff δ ⟨X, f, g⟩).mpr hT, hf, hg, hδ, hX, hZ⟩

end Witnesses

end CategoryTheory.ExtriangulatedStructure
