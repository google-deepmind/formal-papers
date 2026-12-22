module

public import PaperLib.CategoryTheory.Dagger.InnerAdjoint

/-!
# Isometries and Special Maps in Inner Product Categories

This module formalizes special classes of morphisms in inner product categories — isometries,
unitary isomorphisms, Hermitian endomorphisms, positive morphisms, and normal endomorphisms — along
with their characterizations in terms of the unitary structure maps `φ_X` and inner adjoints `f*`
and the containment relations `Hermitian ⊆ Normal` and `Unitary ⊆ Normal`.

## Main declarations

- `CategoryTheory.IsInnerIsometry`, `CategoryTheory.IsInnerUnitary`,
  `CategoryTheory.IsInnerHermitian`, `CategoryTheory.IsInnerPositive`,
  `CategoryTheory.IsInnerNormal`: special classes of morphisms in an `InnerProductCategory`.
- `CategoryTheory.isInnerIsometry_iff_conj_unitaryIso`,
  `CategoryTheory.isInnerIsometry_iff_comp_innerAdjoint`,
  `CategoryTheory.isInnerIsometry_iso_tfae`: characterizations of isometries and unitary
  isomorphisms.
- `CategoryTheory.isInnerUnitary_daggerMap_iff`, `CategoryTheory.isInnerUnitary_ipUnitaryIso`,
  `CategoryTheory.isInnerUnitary_involutorIso`: unitarity of `f†`, `φ_A`, and `ι_A`.
- `CategoryTheory.isInnerHermitian_iff_comm_unitaryIso`,
  `CategoryTheory.isInnerHermitian_iff_eq_innerAdjoint`,
  `CategoryTheory.isInnerPositive_dagger_iff`,
  `CategoryTheory.isInnerNormal_iff_comm_innerAdjoint`,
  `CategoryTheory.IsInnerHermitian.isInnerNormal`,
  `CategoryTheory.IsInnerUnitary.isInnerNormal`: characterizations and containments.

## References

* Robin Cockett, Durgesh Kumar, Priyaa Varshinee Srinivasan, *Unitary, Inner product, and Dagger
  categories*, arXiv:2603.27614 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open scoped DaggerCategory

universe v u

/-! ### Definitions of special classes of maps in an `InnerProductCategory` -/

/-- A morphism `h : X ⟶ Y` in an `InnerProductCategory` is an isometry if
`⟨f | g⟩ = ⟨f ≫ h | g ≫ h⟩` for all parallel pairs `f, g : A ⟶ X`. -/
def IsInnerIsometry {C : Type u} [Category.{v} C] [InvolutiveCategory C] [InnerProductCategory C]
    {X Y : C} (h : X ⟶ Y) : Prop :=
  ∀ {A : C} (f g : A ⟶ X), innerProd f g = innerProd (f ≫ h) (g ≫ h)

/-- A morphism `h : X ⟶ Y` in an `InnerProductCategory` is unitary if it is an isomorphism and an
isometry. -/
def IsInnerUnitary {C : Type u} [Category.{v} C] [InvolutiveCategory C] [InnerProductCategory C]
    {X Y : C} (h : X ⟶ Y) : Prop :=
  IsIso h ∧ IsInnerIsometry h

/-- An endomorphism `a : X ⟶ X` in an `InnerProductCategory` is Hermitian if
`⟨f ≫ a | g⟩ = ⟨f | g ≫ a⟩` for all parallel pairs `f, g : A ⟶ X`. -/
def IsInnerHermitian {C : Type u} [Category.{v} C] [InvolutiveCategory C] [InnerProductCategory C]
    {X : C} (a : X ⟶ X) : Prop :=
  ∀ {A : C} (f g : A ⟶ X), innerProd (f ≫ a) g = innerProd f (g ≫ a)

/-- A morphism `f : X ⟶ daggerObj X` in an `InnerProductCategory` is positive if `f = ⟨q | q⟩` for
some object `Y` and morphism `q : X ⟶ Y`. -/
def IsInnerPositive {C : Type u} [Category.{v} C] [InvolutiveCategory C] [InnerProductCategory C]
    {X : C} (f : X ⟶ daggerObj X) : Prop :=
  ∃ (Y : C) (q : X ⟶ Y), f = innerProd q q

/-- An endomorphism `f : X ⟶ X` in an `InnerProductCategory` is normal if
`⟨f | f⟩ ≫ φ_{X†} = φ_X ≫ ⟨f† | f†⟩`. -/
def IsInnerNormal {C : Type u} [Category.{v} C] [InvolutiveCategory C] [InnerProductCategory C]
    {X : C} (f : X ⟶ X) : Prop :=
  innerProd f f ≫ (InnerProductCategory.ipUnitaryIso (daggerObj X)).hom =
    (InnerProductCategory.ipUnitaryIso X).hom ≫ innerProd (daggerMap f) (daggerMap f)

/-! ### Characterizations of isometries and unitary isomorphisms -/

namespace IsInnerIsometry

/-- Composition of isometries in an `InnerProductCategory` is an isometry. -/
theorem comp {C : Type u} [Category.{v} C] [InvolutiveCategory C] [InnerProductCategory C]
    {X Y Z : C} {h₁ : X ⟶ Y} {h₂ : Y ⟶ Z} (hh₁ : IsInnerIsometry h₁) (hh₂ : IsInnerIsometry h₂) :
    IsInnerIsometry (h₁ ≫ h₂) := by
  intro A f g
  rw [← Category.assoc f, ← Category.assoc g, ← hh₂ (f ≫ h₁) (g ≫ h₁), ← hh₁ f g]

end IsInnerIsometry

/-- `h : X ⟶ Y` is an isometry if and only if `h ≫ φ_Y ≫ h† = φ_X`. -/
theorem isInnerIsometry_iff_conj_unitaryIso {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {X Y : C} (h : X ⟶ Y) :
    IsInnerIsometry h ↔
      h ≫ (InnerProductCategory.ipUnitaryIso Y).hom ≫ daggerMap h =
        (InnerProductCategory.ipUnitaryIso X).hom := by
  constructor
  · intro hh
    have h1 := hh (𝟙 X) (𝟙 X)
    rw [Category.id_comp, InnerProductCategory.innerProd_eq_comp_ipUnitaryIso h h] at h1
    exact h1.symm
  · intro hconj A f g
    rw [InnerProductCategory.innerProd_eq_comp_ipUnitaryIso f g,
      InnerProductCategory.innerProd_eq_comp_ipUnitaryIso (f ≫ h) (g ≫ h)]
    simp only [daggerMap_comp, Category.assoc]
    rw [reassoc_of% hconj]

/-- `h : X ⟶ Y` is an isometry if and only if `h ≫ innerAdjoint h = 𝟙 X`. -/
theorem isInnerIsometry_iff_comp_innerAdjoint {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {X Y : C} (h : X ⟶ Y) :
    IsInnerIsometry h ↔ h ≫ innerAdjoint h = 𝟙 X := by
  rw [isInnerIsometry_iff_conj_unitaryIso]
  constructor
  · intro hconj
    rw [innerAdjoint_def, reassoc_of% hconj, Iso.hom_inv_id]
  · intro hadj
    apply (cancel_mono (InnerProductCategory.ipUnitaryIso X).inv).mp
    rw [Iso.hom_inv_id, Category.assoc, Category.assoc, ← innerAdjoint_def, hadj]

/-- Equivalent characterizations of unitarity for an isomorphism `h : X ≅ Y`:
(1) `h.hom` and `innerAdjoint h.hom` are both isometries;
(2) either `h.hom` or `h.inv` is an isometry;
(3) `h.hom† = φ_Y⁻¹ ≫ h.inv ≫ φ_X`;
(4) `h.hom = φ_X ≫ h.inv† ≫ φ_Y⁻¹`;
(5) `h.inv = innerAdjoint h.hom`. -/
theorem isInnerIsometry_iso_tfae {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {X Y : C} (h : X ≅ Y) :
    List.TFAE
      [IsInnerIsometry h.hom ∧ IsInnerIsometry (innerAdjoint h.hom),
       IsInnerIsometry h.hom ∨ IsInnerIsometry h.inv,
       daggerMap h.hom =
         (InnerProductCategory.ipUnitaryIso Y).inv ≫ h.inv ≫
           (InnerProductCategory.ipUnitaryIso X).hom,
       h.hom =
         (InnerProductCategory.ipUnitaryIso X).hom ≫ daggerMap h.inv ≫
           (InnerProductCategory.ipUnitaryIso Y).inv,
       h.inv = innerAdjoint h.hom] := by
  tfae_have 1 → 2
  | h1 => Or.inl h1.1
  tfae_have 2 → 5
  | Or.inl hh => by
      have hadj := (isInnerIsometry_iff_comp_innerAdjoint h.hom).mp hh
      apply (cancel_epi h.hom).mp
      rw [h.hom_inv_id, hadj]
  | Or.inr hinv => by
      have hadj := (isInnerIsometry_iff_comp_innerAdjoint h.inv).mp hinv
      have hhom : innerAdjoint h.inv = h.hom := by
        apply (cancel_epi h.inv).mp
        rw [hadj, h.inv_hom_id]
      rw [← hhom, innerAdjoint_innerAdjoint]
  tfae_have 5 → 3
  | h5 => by
      rw [h5, innerAdjoint_def]
      simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
  tfae_have 3 → 4
  | h3 => by
      have hinv : innerAdjoint h.hom = h.inv := by
        rw [innerAdjoint_def, h3]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
      conv_lhs => rw [← innerAdjoint_innerAdjoint h.hom]
      rw [hinv, innerAdjoint_def]
  tfae_have 4 → 5
  | h4 => by
      have hhom : innerAdjoint h.inv = h.hom := by
        rw [innerAdjoint_def, h4]
      rw [← hhom, innerAdjoint_innerAdjoint]
  tfae_have 5 → 1
  | h5 => by
      refine ⟨(isInnerIsometry_iff_comp_innerAdjoint h.hom).mpr ?_,
        (isInnerIsometry_iff_comp_innerAdjoint (innerAdjoint h.hom)).mpr ?_⟩
      · rw [← h5, h.hom_inv_id]
      · rw [innerAdjoint_innerAdjoint, ← h5, h.inv_hom_id]
  tfae_finish

/-- A morphism `f : A ⟶ X` is unitary if and only if `f† : X† ⟶ A†` is unitary. -/
theorem isInnerUnitary_daggerMap_iff {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A X : C} (f : A ⟶ X) :
    IsInnerUnitary f ↔ IsInnerUnitary (daggerMap f) := by
  let _ : UnitaryCategory C := InnerProductCategory.toUnitaryCategory C
  constructor
  · rintro ⟨hiso, hisom⟩
    let _ : IsIso f := hiso
    have hiso_dag : IsIso (daggerMap f) :=
      inferInstanceAs (IsIso ((InvolutiveCategory.dagger (C := C)).map f.op))
    refine ⟨hiso_dag, (isInnerIsometry_iff_conj_unitaryIso (daggerMap f)).mpr ?_⟩
    have hconj : f ≫ (unitaryIso X).hom ≫ daggerMap f = (unitaryIso A).hom :=
      (isInnerIsometry_iff_conj_unitaryIso f).mp hisom
    have hinv : (unitaryIso X).inv = daggerMap f ≫ (unitaryIso A).inv ≫ f := by
      apply (cancel_epi (unitaryIso X).hom).mp
      rw [Iso.hom_inv_id]
      apply (cancel_epi f).mp
      rw [reassoc_of% hconj, Iso.hom_inv_id_assoc, Category.comp_id]
    change daggerMap f ≫ (unitaryIso (daggerObj A)).hom ≫ daggerMap (daggerMap f) =
      (unitaryIso (daggerObj X)).hom
    rw [UnitaryCategory.unitaryIso_daggerObj_hom X, hinv, daggerMap_comp, daggerMap_comp,
      ← UnitaryCategory.unitaryIso_daggerObj_hom A, Category.assoc]
  · rintro ⟨hiso_dag, hisom_dag⟩
    have hiso_dd : IsIso (daggerMap (daggerMap f)) :=
      inferInstanceAs (IsIso ((InvolutiveCategory.dagger (C := C)).map (daggerMap f).op))
    have hf_eq : f = (involutorIso A).hom ≫ daggerMap (daggerMap f) ≫ (involutorIso X).inv := by
      rw [← involutorIso_hom_naturality_assoc f, Iso.hom_inv_id, Category.comp_id]
    have hiso : IsIso f := by
      rw [hf_eq]
      infer_instance
    refine ⟨hiso, (isInnerIsometry_iff_conj_unitaryIso f).mpr ?_⟩
    have hconj_dag : daggerMap f ≫ (unitaryIso (daggerObj A)).hom ≫ daggerMap (daggerMap f) =
        (unitaryIso (daggerObj X)).hom :=
      (isInnerIsometry_iff_conj_unitaryIso (daggerMap f)).mp hisom_dag
    let _ : IsIso (daggerMap f) := hiso_dag
    let _ : IsIso f := hiso
    have hinvA : daggerMap (unitaryIso A).inv =
        inv (daggerMap f) ≫ daggerMap (unitaryIso X).inv ≫ inv (daggerMap (daggerMap f)) := by
      rw [← UnitaryCategory.unitaryIso_daggerObj_hom A,
        ← UnitaryCategory.unitaryIso_daggerObj_hom X, ← hconj_dag]
      simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id, IsIso.inv_hom_id_assoc]
    have hd_inv : ∀ {U V : C} (g : U ⟶ V) [IsIso g], inv (daggerMap g) = daggerMap (inv g) := by
      intro U V g _
      have hg : daggerMap g ≫ daggerMap (inv g) = 𝟙 (daggerObj V) := by
        rw [← daggerMap_comp, IsIso.inv_hom_id, daggerMap_id]
      have _ : IsIso (daggerMap g) :=
        inferInstanceAs (IsIso ((InvolutiveCategory.dagger (C := C)).map g.op))
      apply (cancel_epi (daggerMap g)).mp
      rw [IsIso.hom_inv_id, hg]
    rw [hd_inv (daggerMap f), ← daggerMap_comp, hd_inv f, ← daggerMap_comp] at hinvA
    have hA_inv : (unitaryIso A).inv =
        (daggerMap (inv f) ≫ (unitaryIso X).inv) ≫ inv f :=
      daggerMap_injective hinvA
    rw [Category.assoc] at hA_inv
    change f ≫ (unitaryIso X).hom ≫ daggerMap f = (unitaryIso A).hom
    apply (cancel_mono (unitaryIso A).inv).mp
    rw [Iso.hom_inv_id, hA_inv]
    have hdf : daggerMap f ≫ daggerMap (inv f) = 𝟙 (daggerObj X) := by
      rw [← daggerMap_comp, IsIso.inv_hom_id, daggerMap_id]
    simp only [Category.assoc]
    rw [reassoc_of% hdf, Iso.hom_inv_id_assoc, IsIso.hom_inv_id]

/-- The unitary structure map `φ_A : A ⟶ A†` is an isometry in any `InnerProductCategory`. -/
@[simp]
theorem isInnerIsometry_ipUnitaryIso {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] (A : C) :
    IsInnerIsometry (InnerProductCategory.ipUnitaryIso A).hom := by
  let _ : UnitaryCategory C := InnerProductCategory.toUnitaryCategory C
  rw [isInnerIsometry_iff_conj_unitaryIso]
  change (unitaryIso A).hom ≫ (unitaryIso (daggerObj A)).hom ≫ daggerMap (unitaryIso A).hom =
    (unitaryIso A).hom
  rw [UnitaryCategory.unitaryIso_daggerObj_hom A, ← daggerMap_comp,
    Iso.hom_inv_id, daggerMap_id, Category.comp_id]

/-- The involutor `(involutorIso A).hom : A ⟶ A††` is an isometry in any `InnerProductCategory`. -/
@[simp]
theorem isInnerIsometry_involutorIso {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] (A : C) :
    IsInnerIsometry (involutorIso A).hom := by
  let _ : UnitaryCategory C := InnerProductCategory.toUnitaryCategory C
  rw [isInnerIsometry_iff_conj_unitaryIso]
  change (involutorIso A).hom ≫ (unitaryIso (daggerObj (daggerObj A))).hom ≫
    daggerMap (involutorIso A).hom = (unitaryIso A).hom
  rw [UnitaryCategory.unitaryIso_daggerObj_hom (daggerObj A)]
  have hinv : (unitaryIso (daggerObj A)).inv =
      (involutorIso A).inv ≫ (unitaryIso A).hom := by
    apply (cancel_epi (unitaryIso (daggerObj A)).hom).mp
    rw [Iso.hom_inv_id]
    apply (cancel_epi (unitaryIso A).hom).mp
    rw [Category.comp_id, ← Category.assoc, UnitaryCategory.unitaryIso_hom_comp_daggerObj_hom,
      Iso.hom_inv_id_assoc]
  rw [hinv, daggerMap_comp]
  have hd : daggerMap (involutorIso A).inv ≫ daggerMap (involutorIso A).hom =
      𝟙 (daggerObj A) := by
    rw [← daggerMap_comp, Iso.hom_inv_id, daggerMap_id]
  simp only [Category.assoc]
  rw [hd, Category.comp_id, ← UnitaryCategory.unitaryIso_hom_eq_involutor_comp_daggerMap]

/-- The unitary structure map `φ_A : A ≅ A†` is a unitary isomorphism (`IsInnerUnitary`). -/
theorem isInnerUnitary_ipUnitaryIso {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] (A : C) :
    IsInnerUnitary (InnerProductCategory.ipUnitaryIso A).hom :=
  ⟨inferInstance, isInnerIsometry_ipUnitaryIso A⟩

/-- The involutor `(involutorIso A).hom : A ≅ A††` is a unitary isomorphism (`IsInnerUnitary`). -/
theorem isInnerUnitary_involutorIso {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] (A : C) :
    IsInnerUnitary (involutorIso A).hom :=
  ⟨inferInstance, isInnerIsometry_involutorIso A⟩

/-! ### Characterizations of Hermitian, positive, and normal morphisms -/

/-- `a : X ⟶ X` is Hermitian if and only if `a ≫ φ_X = φ_X ≫ a†`. -/
theorem isInnerHermitian_iff_comm_unitaryIso {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {X : C} (a : X ⟶ X) :
    IsInnerHermitian a ↔
      a ≫ (InnerProductCategory.ipUnitaryIso X).hom =
        (InnerProductCategory.ipUnitaryIso X).hom ≫ daggerMap a := by
  constructor
  · intro ha
    have h1 := ha (𝟙 X) (𝟙 X)
    rw [Category.id_comp,
      InnerProductCategory.innerProd_eq_comp_ipUnitaryIso a (𝟙 X),
      InnerProductCategory.innerProd_eq_comp_ipUnitaryIso (𝟙 X) a,
      daggerMap_id, Category.comp_id, Category.id_comp] at h1
    exact h1
  · intro hcomm A f g
    rw [InnerProductCategory.innerProd_eq_comp_ipUnitaryIso (f ≫ a) g,
      InnerProductCategory.innerProd_eq_comp_ipUnitaryIso f (g ≫ a)]
    simp only [daggerMap_comp, Category.assoc]
    rw [reassoc_of% hcomm]

/-- `a : X ⟶ X` is Hermitian if and only if `a = innerAdjoint a`. -/
theorem isInnerHermitian_iff_eq_innerAdjoint {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {X : C} (a : X ⟶ X) :
    IsInnerHermitian a ↔ a = innerAdjoint a := by
  rw [isInnerHermitian_iff_comm_unitaryIso]
  constructor
  · intro hcomm
    rw [innerAdjoint_def, ← reassoc_of% hcomm, Iso.hom_inv_id, Category.comp_id]
  · intro ha
    conv_lhs => rw [ha]
    rw [innerAdjoint_def, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- On a strict `DaggerCategory`, `IsInnerPositive f` coincides with the standard dagger positivity
condition `∃ Y (q : X ⟶ Y), f = q ≫ q†`. -/
theorem isInnerPositive_dagger_iff {C : Type u} [DaggerCategory.{v} C] {X : C} (f : X ⟶ X) :
    IsInnerPositive f ↔ ∃ (Y : C) (q : X ⟶ Y), f = q ≫ q† :=
  Iff.rfl

/-- `f : X ⟶ X` is normal if and only if `f ≫ innerAdjoint f = innerAdjoint f ≫ f`. -/
theorem isInnerNormal_iff_comm_innerAdjoint {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {X : C} (f : X ⟶ X) :
    IsInnerNormal f ↔ f ≫ innerAdjoint f = innerAdjoint f ≫ f := by
  let _ : UnitaryCategory C := InnerProductCategory.toUnitaryCategory C
  have hφinv : (unitaryIso (daggerObj X)).hom ≫ (involutorIso X).inv = (unitaryIso X).inv := by
    apply (cancel_epi (unitaryIso X).hom).mp
    rw [Iso.hom_inv_id, ← Category.assoc, UnitaryCategory.unitaryIso_hom_comp_daggerObj_hom,
      Iso.hom_inv_id]
  have hlhs : innerProd f f ≫ (InnerProductCategory.ipUnitaryIso (daggerObj X)).hom ≫
      (involutorIso X).inv = f ≫ innerAdjoint f := by
    rw [InnerProductCategory.innerProd_eq_comp_ipUnitaryIso f f, innerAdjoint_def]
    change (f ≫ (unitaryIso X).hom ≫ daggerMap f) ≫ (unitaryIso (daggerObj X)).hom ≫
      (involutorIso X).inv =
      f ≫ (unitaryIso X).hom ≫ daggerMap f ≫ (unitaryIso X).inv
    simp only [Category.assoc]
    rw [hφinv]
  have hrhs : ((InnerProductCategory.ipUnitaryIso X).hom ≫
      innerProd (daggerMap f) (daggerMap f)) ≫ (involutorIso X).inv = innerAdjoint f ≫ f := by
    rw [InnerProductCategory.innerProd_eq_comp_ipUnitaryIso (daggerMap f) (daggerMap f),
      innerAdjoint_def]
    change ((unitaryIso X).hom ≫ daggerMap f ≫ (unitaryIso (daggerObj X)).hom ≫
      daggerMap (daggerMap f)) ≫ (involutorIso X).inv =
      ((unitaryIso X).hom ≫ daggerMap f ≫ (unitaryIso X).inv) ≫ f
    simp only [Category.assoc]
    rw [involutorIso_inv_naturality f, reassoc_of% hφinv]
  constructor
  · intro hnorm
    have hc :
        (innerProd f f ≫ (InnerProductCategory.ipUnitaryIso (daggerObj X)).hom) ≫
          (involutorIso X).inv =
        ((InnerProductCategory.ipUnitaryIso X).hom ≫ innerProd (daggerMap f) (daggerMap f)) ≫
          (involutorIso X).inv :=
      congrArg (fun m ↦ m ≫ (involutorIso X).inv) hnorm
    rw [Category.assoc] at hc
    exact hlhs.symm.trans (hc.trans hrhs)
  · intro hcomm
    apply (cancel_mono (involutorIso X).inv).mp
    rw [Category.assoc, hlhs, hrhs]
    exact hcomm

namespace IsInnerHermitian

/-- Every Hermitian endomorphism in an `InnerProductCategory` is normal. -/
theorem isInnerNormal {C : Type u} [Category.{v} C] [InvolutiveCategory C] [InnerProductCategory C]
    {X : C} {a : X ⟶ X} (ha : IsInnerHermitian a) : IsInnerNormal a := by
  rw [isInnerNormal_iff_comm_innerAdjoint, ← (isInnerHermitian_iff_eq_innerAdjoint a).mp ha]

end IsInnerHermitian

namespace IsInnerUnitary

/-- Every unitary endomorphism in an `InnerProductCategory` is normal. -/
theorem isInnerNormal {C : Type u} [Category.{v} C] [InvolutiveCategory C] [InnerProductCategory C]
    {X : C} {u : X ⟶ X} (hu : IsInnerUnitary u) : IsInnerNormal u := by
  rcases hu with ⟨hiso, hisom⟩
  let _ : IsIso u := hiso
  have hadj := (isInnerIsometry_iff_comp_innerAdjoint u).mp hisom
  have hinv : innerAdjoint u = inv u := by
    apply (cancel_epi u).mp
    rw [hadj, IsIso.hom_inv_id]
  rw [isInnerNormal_iff_comm_innerAdjoint, hadj, hinv, IsIso.inv_hom_id]

end IsInnerUnitary

end CategoryTheory
