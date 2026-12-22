module

public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Linear.Basic

import Mathlib.Data.ZMod.Basic

/-!
# Extriangulated Categories: Extension Bifunctors, Additive Realizations, and Axioms

This module formalizes Nakaoka–Palu extriangulated categories on an additive category `C`:
covariant/contravariant extension actions (`extPushforward`, `extPullback`), extension morphisms
and direct sums (`IsExtMorphism`, `biprodExt`, `eq_biprodExt_iff`), three-term sequences and
equivalence classes (`ThreeTermSeq`, `ThreeTermSeqClass`), additive realizations (`IsRealization`,
`IsAdditiveRealization`), external triangulations `ExtriangulatedStructure` with `(ET1)`–`(ET4)^op`,
$\mathbb{E}$-triangles `ETriangle`, isomorphism invariance, $R$-linearity (`IsLinear`,
`moduleOfIsLinear`), split $\mathbb{E}$-triangles, opposite duality `ExtriangulatedStructure.op`,
`ExtriangulatedStructure.split`, and `[Nontrivial]` witnesses on `AddCommGrpCat.{0}`.

## Main declarations

- `extPushforward`, `extPullback`, `extPushforward_extPullback`, `IsExtMorphism`, `biprodExt`,
  `eq_biprodExt_iff`.
- `ThreeTermSeq`, `ThreeTermSeq.Rel`, `ThreeTermSeq.setoid`, `ThreeTermSeqClass`,
  `ThreeTermSeqClass.equiv_iff`, `ThreeTermSeq.split`, `ThreeTermSeqClass.split`,
  `ThreeTermSeq.biprod`, `ThreeTermSeqClass.biprod`, `ThreeTermSeq.op`, `ThreeTermSeqClass.op`,
  `IsRealization`, `IsAdditiveRealization`.
- `ExtriangulatedStructure`, `ExtriangulatedStructure.pushforward`,
  `ExtriangulatedStructure.pullback`, `ExtriangulatedStructure.biprodExt`,
  `ExtriangulatedStructure.IsExtMorphism`, `ExtriangulatedStructure.Realizes`,
  `ExtriangulatedStructure.IsConflation`, `ExtriangulatedStructure.IsInflation`,
  `ExtriangulatedStructure.IsDeflation`, `ExtriangulatedStructure.ETriangle`,
  `ExtriangulatedStructure.ETriangle.Hom`, `ExtriangulatedStructure.realizes_of_iso`,
  `ExtriangulatedStructure.isConflation_of_iso`, `ExtriangulatedStructure.isInflation_comp_iso`,
  `ExtriangulatedStructure.isInflation_iso_comp`, `ExtriangulatedStructure.isDeflation_comp_iso`,
  `ExtriangulatedStructure.isDeflation_iso_comp`, `ExtriangulatedStructure.IsLinear`,
  `ExtriangulatedStructure.moduleOfIsLinear`.
- `ExtriangulatedStructure.split_realizes`, `ExtriangulatedStructure.split_swap_realizes`,
  `ExtriangulatedStructure.id_zero_realizes`, `ExtriangulatedStructure.zero_id_realizes`,
  `ShortComplex.Splitting.realizes_zero`, `ExtriangulatedStructure.op`,
  `ExtriangulatedStructure.op_op_realizes_iff`, `ExtriangulatedStructure.split`,
  `ExtriangulatedStructure.exists_split_isInflation_nontrivial`,
  `ExtriangulatedStructure.exists_mono_not_split_isInflation_nontrivial`,
  `ExtriangulatedStructure.exists_split_isDeflation_nontrivial`,
  `ExtriangulatedStructure.exists_epi_not_split_isDeflation_nontrivial`.

## References

* Panyue Zhou, Bin Zhu, *Triangulated quotient categories revisited*, arXiv:1608.00297 (2016)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open CategoryTheory.Limits ZeroObject

universe w v u

section ExtBifunctor
variable {C : Type u} [Category.{v} C]

/-- Covariant pushforward `a_* : E(C₀, A) →+ E(C₀, A')` along `a : A ⟶ A'`. -/
def extPushforward (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) {C₀ A A' : C} (a : A ⟶ A') :
    (E.obj (Opposite.op C₀)).obj A →+ (E.obj (Opposite.op C₀)).obj A' :=
  ((E.obj (Opposite.op C₀)).map a).hom
lemma extPushforward_def (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) {C₀ A A' : C} (a : A ⟶ A') :
    extPushforward E a (C₀ := C₀) = ((E.obj (Opposite.op C₀)).map a).hom := rfl

/-- Contravariant pullback `c^* : E(C₀, A) →+ E(C', A)` along `c : C' ⟶ C₀`. -/
def extPullback (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) {C₀ C' A : C} (c : C' ⟶ C₀) :
    (E.obj (Opposite.op C₀)).obj A →+ (E.obj (Opposite.op C')).obj A :=
  ((E.map c.op).app A).hom
lemma extPullback_def (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) {C₀ C' A : C} (c : C' ⟶ C₀) :
    extPullback E c (A := A) = ((E.map c.op).app A).hom := rfl

section Functoriality
variable (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w})
@[simp] lemma extPushforward_id {C₀ A : C} (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPushforward E (𝟙 A) δ = δ := by simp [extPushforward_def]
@[simp] lemma extPushforward_comp {C₀ A A' A'' : C} (a : A ⟶ A') (a' : A' ⟶ A'')
    (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPushforward E (a ≫ a') δ = extPushforward E a' (extPushforward E a δ) := by
  simp [extPushforward_def]
lemma extPushforward_map_zero {C₀ A A' : C} (a : A ⟶ A') :
    extPushforward E a (0 : (E.obj (Opposite.op C₀)).obj A) = 0 := map_zero _
lemma extPushforward_map_add {C₀ A A' : C} (a : A ⟶ A') (δ₁ δ₂ : (E.obj (Opposite.op C₀)).obj A) :
    extPushforward E a (δ₁ + δ₂) = extPushforward E a δ₁ + extPushforward E a δ₂ := map_add _ _ _
lemma extPushforward_map_neg {C₀ A A' : C} (a : A ⟶ A') (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPushforward E a (-δ) = -extPushforward E a δ := map_neg _ _
lemma extPushforward_map_sub {C₀ A A' : C} (a : A ⟶ A') (δ₁ δ₂ : (E.obj (Opposite.op C₀)).obj A) :
    extPushforward E a (δ₁ - δ₂) = extPushforward E a δ₁ - extPushforward E a δ₂ := map_sub _ _ _
@[simp] lemma extPullback_id {C₀ A : C} (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPullback E (𝟙 C₀) δ = δ := by simp [extPullback_def]
@[simp] lemma extPullback_comp {C'' C' C₀ A : C} (c' : C'' ⟶ C') (c : C' ⟶ C₀)
    (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPullback E (c' ≫ c) δ = extPullback E c' (extPullback E c δ) := by
  simp [extPullback_def]
lemma extPullback_map_zero {C₀ C' A : C} (c : C' ⟶ C₀) :
    extPullback E c (0 : (E.obj (Opposite.op C₀)).obj A) = 0 := map_zero _
lemma extPullback_map_add {C₀ C' A : C} (c : C' ⟶ C₀) (δ₁ δ₂ : (E.obj (Opposite.op C₀)).obj A) :
    extPullback E c (δ₁ + δ₂) = extPullback E c δ₁ + extPullback E c δ₂ := map_add _ _ _
lemma extPullback_map_neg {C₀ C' A : C} (c : C' ⟶ C₀) (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPullback E c (-δ) = -extPullback E c δ := map_neg _ _
lemma extPullback_map_sub {C₀ C' A : C} (c : C' ⟶ C₀) (δ₁ δ₂ : (E.obj (Opposite.op C₀)).obj A) :
    extPullback E c (δ₁ - δ₂) = extPullback E c δ₁ - extPullback E c δ₂ := map_sub _ _ _
/-- Naturality between covariant pushforward `a_*` and contravariant pullback `c^*`. -/
theorem extPushforward_extPullback {C₀ C' A A' : C} (a : A ⟶ A') (c : C' ⟶ C₀)
    (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPushforward E a (extPullback E c δ) = extPullback E c (extPushforward E a δ) :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom ((E.map c.op).naturality a).symm) δ
/-- Symmetric form of `extPushforward_extPullback`. -/
theorem extPullback_extPushforward {C₀ C' A A' : C} (c : C' ⟶ C₀) (a : A ⟶ A')
    (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPullback E c (extPushforward E a δ) = extPushforward E a (extPullback E c δ) :=
  (extPushforward_extPullback E a c δ).symm
end Functoriality

section Additivity
variable [Preadditive C] (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w})
section Covariant
variable [∀ X : Cᵒᵖ, (E.obj X).Additive]
@[simp] lemma extPushforward_zero {C₀ A A' : C} (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPushforward E (0 : A ⟶ A') δ = 0 := by simp [extPushforward_def]
@[simp] lemma extPushforward_add {C₀ A A' : C} (a₁ a₂ : A ⟶ A')
    (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPushforward E (a₁ + a₂) δ = extPushforward E a₁ δ + extPushforward E a₂ δ := by
  simp [extPushforward_def]
@[simp] lemma extPushforward_neg {C₀ A A' : C} (a : A ⟶ A') (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPushforward E (-a) δ = -extPushforward E a δ := by simp [extPushforward_def]
@[simp] lemma extPushforward_sub {C₀ A A' : C} (a₁ a₂ : A ⟶ A')
    (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPushforward E (a₁ - a₂) δ = extPushforward E a₁ δ - extPushforward E a₂ δ := by
  simp [extPushforward_def]
@[simp] lemma extPushforward_zsmul {C₀ A A' : C} (n : ℤ) (a : A ⟶ A')
    (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPushforward E (n • a) δ = n • extPushforward E a δ := by
  simp [extPushforward_def, Functor.map_zsmul]
end Covariant
section Contravariant
variable [E.Additive]
@[simp] lemma extPullback_zero {C₀ C' A : C} (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPullback E (0 : C' ⟶ C₀) δ = 0 := by simp [extPullback_def]
@[simp] lemma extPullback_add {C₀ C' A : C} (c₁ c₂ : C' ⟶ C₀) (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPullback E (c₁ + c₂) δ = extPullback E c₁ δ + extPullback E c₂ δ := by
  simp [extPullback_def, op_add]
@[simp] lemma extPullback_neg {C₀ C' A : C} (c : C' ⟶ C₀) (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPullback E (-c) δ = -extPullback E c δ := by simp [extPullback_def, op_neg]
@[simp] lemma extPullback_sub {C₀ C' A : C} (c₁ c₂ : C' ⟶ C₀) (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPullback E (c₁ - c₂) δ = extPullback E c₁ δ - extPullback E c₂ δ := by
  simp [extPullback_def, op_sub]
@[simp] lemma extPullback_zsmul {C₀ C' A : C} (n : ℤ) (c : C' ⟶ C₀)
    (δ : (E.obj (Opposite.op C₀)).obj A) :
    extPullback E (n • c) δ = n • extPullback E c δ := by
  simp [extPullback_def, Functor.map_zsmul, NatTrans.app_zsmul]
end Contravariant
end Additivity

/-- A morphism of $\mathbb{E}$-extensions `(a, c) : δ → δ'` (`a_* δ = c^* δ'`). -/
def IsExtMorphism (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) {C₀ A C' A' : C}
    (δ : (E.obj (Opposite.op C₀)).obj A) (δ' : (E.obj (Opposite.op C')).obj A')
    (a : A ⟶ A') (c : C₀ ⟶ C') : Prop := extPushforward E a δ = extPullback E c δ'
lemma isExtMorphism_def (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) {C₀ A C' A' : C}
    (δ : (E.obj (Opposite.op C₀)).obj A) (δ' : (E.obj (Opposite.op C')).obj A')
    (a : A ⟶ A') (c : C₀ ⟶ C') :
    IsExtMorphism E δ δ' a c ↔ extPushforward E a δ = extPullback E c δ' := Iff.rfl
@[simp] lemma isExtMorphism_iff (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) {C₀ A C' A' : C}
    (δ : (E.obj (Opposite.op C₀)).obj A) (δ' : (E.obj (Opposite.op C')).obj A')
    (a : A ⟶ A') (c : C₀ ⟶ C') :
    IsExtMorphism E δ δ' a c ↔ extPushforward E a δ = extPullback E c δ' := Iff.rfl

namespace IsExtMorphism
variable {E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}}
lemma id {C₀ A : C} (δ : (E.obj (Opposite.op C₀)).obj A) :
    IsExtMorphism E δ δ (𝟙 A) (𝟙 C₀) := by simp
lemma comp {C₀ A C₁ A₁ C₂ A₂ : C} {δ : (E.obj (Opposite.op C₀)).obj A}
    {δ₁ : (E.obj (Opposite.op C₁)).obj A₁} {δ₂ : (E.obj (Opposite.op C₂)).obj A₂}
    {a₁ : A ⟶ A₁} {c₁ : C₀ ⟶ C₁} {a₂ : A₁ ⟶ A₂} {c₂ : C₁ ⟶ C₂}
    (h₁ : IsExtMorphism E δ δ₁ a₁ c₁) (h₂ : IsExtMorphism E δ₁ δ₂ a₂ c₂) :
    IsExtMorphism E δ δ₂ (a₁ ≫ a₂) (c₁ ≫ c₂) := by
  rw [isExtMorphism_iff] at h₁ h₂ ⊢
  rw [extPushforward_comp, h₁, extPushforward_extPullback, h₂, ← extPullback_comp]
lemma zero {C₀ A C' A' : C} (a : A ⟶ A') (c : C₀ ⟶ C') :
    IsExtMorphism E (0 : (E.obj (Opposite.op C₀)).obj A)
      (0 : (E.obj (Opposite.op C')).obj A') a c := by simp
lemma add {C₀ A C' A' : C} {δ₁ δ₂ : (E.obj (Opposite.op C₀)).obj A}
    {δ₁' δ₂' : (E.obj (Opposite.op C')).obj A'} {a : A ⟶ A'} {c : C₀ ⟶ C'}
    (h₁ : IsExtMorphism E δ₁ δ₁' a c) (h₂ : IsExtMorphism E δ₂ δ₂' a c) :
    IsExtMorphism E (δ₁ + δ₂) (δ₁' + δ₂') a c := by
  rw [isExtMorphism_iff] at h₁ h₂ ⊢; simp [h₁, h₂]
lemma neg {C₀ A C' A' : C} {δ : (E.obj (Opposite.op C₀)).obj A}
    {δ' : (E.obj (Opposite.op C')).obj A'} {a : A ⟶ A'} {c : C₀ ⟶ C'}
    (h : IsExtMorphism E δ δ' a c) : IsExtMorphism E (-δ) (-δ') a c := by
  rw [isExtMorphism_iff] at h ⊢; simp [h]
end IsExtMorphism

section BiprodExt
variable [Preadditive C]

/-- Direct sum `δ₁ ⊕ δ₂ := (ι₁)_* (π₁)^* δ₁ + (ι₂)_* (π₂)^* δ₂` in `E(C₁ ⊞ C₂, A₁ ⊞ A₂)`. -/
noncomputable def biprodExt (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) {C₁ A₁ C₂ A₂ : C}
    [HasBinaryBiproduct A₁ A₂] [HasBinaryBiproduct C₁ C₂]
    (δ₁ : (E.obj (Opposite.op C₁)).obj A₁) (δ₂ : (E.obj (Opposite.op C₂)).obj A₂) :
    (E.obj (Opposite.op (C₁ ⊞ C₂))).obj (A₁ ⊞ A₂) :=
  extPushforward E (biprod.inl : A₁ ⟶ A₁ ⊞ A₂) (extPullback E (biprod.fst : C₁ ⊞ C₂ ⟶ C₁) δ₁) +
    extPushforward E (biprod.inr : A₂ ⟶ A₁ ⊞ A₂) (extPullback E (biprod.snd : C₁ ⊞ C₂ ⟶ C₂) δ₂)
lemma biprodExt_def (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) {C₁ A₁ C₂ A₂ : C}
    [HasBinaryBiproduct A₁ A₂] [HasBinaryBiproduct C₁ C₂]
    (δ₁ : (E.obj (Opposite.op C₁)).obj A₁) (δ₂ : (E.obj (Opposite.op C₂)).obj A₂) :
    biprodExt E δ₁ δ₂ =
      extPushforward E (biprod.inl : A₁ ⟶ A₁ ⊞ A₂)
          (extPullback E (biprod.fst : C₁ ⊞ C₂ ⟶ C₁) δ₁) +
        extPushforward E (biprod.inr : A₂ ⟶ A₁ ⊞ A₂)
          (extPullback E (biprod.snd : C₁ ⊞ C₂ ⟶ C₂) δ₂) := rfl
@[simp] lemma biprodExt_zero_zero (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) {C₁ A₁ C₂ A₂ : C}
    [HasBinaryBiproduct A₁ A₂] [HasBinaryBiproduct C₁ C₂] :
    biprodExt E (0 : (E.obj (Opposite.op C₁)).obj A₁)
      (0 : (E.obj (Opposite.op C₂)).obj A₂) = 0 := by simp [biprodExt_def]
lemma biprodExt_add (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) {C₁ A₁ C₂ A₂ : C}
    [HasBinaryBiproduct A₁ A₂] [HasBinaryBiproduct C₁ C₂]
    (δ₁ δ₁' : (E.obj (Opposite.op C₁)).obj A₁) (δ₂ δ₂' : (E.obj (Opposite.op C₂)).obj A₂) :
    biprodExt E (δ₁ + δ₁') (δ₂ + δ₂') = biprodExt E δ₁ δ₂ + biprodExt E δ₁' δ₂' := by
  simp only [biprodExt_def, map_add]; abel
lemma biprodExt_neg (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) {C₁ A₁ C₂ A₂ : C}
    [HasBinaryBiproduct A₁ A₂] [HasBinaryBiproduct C₁ C₂]
    (δ₁ : (E.obj (Opposite.op C₁)).obj A₁) (δ₂ : (E.obj (Opposite.op C₂)).obj A₂) :
    biprodExt E (-δ₁) (-δ₂) = -biprodExt E δ₁ δ₂ := by
  simp only [biprodExt_def, map_neg]; abel

section Projections
variable (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) [E.Additive]
  {C₁ A₁ C₂ A₂ : C} [HasBinaryBiproduct A₁ A₂] [HasBinaryBiproduct C₁ C₂]

@[simp] lemma extPushforward_fst_extPullback_inl_biprodExt
    (δ₁ : (E.obj (Opposite.op C₁)).obj A₁) (δ₂ : (E.obj (Opposite.op C₂)).obj A₂) :
    extPushforward E (biprod.fst : A₁ ⊞ A₂ ⟶ A₁)
      (extPullback E (biprod.inl : C₁ ⟶ C₁ ⊞ C₂) (biprodExt E δ₁ δ₂)) = δ₁ := by
  simp [biprodExt_def, extPullback_extPushforward, ← extPushforward_comp, ← extPullback_comp]
@[simp] lemma extPushforward_snd_extPullback_inr_biprodExt
    (δ₁ : (E.obj (Opposite.op C₁)).obj A₁) (δ₂ : (E.obj (Opposite.op C₂)).obj A₂) :
    extPushforward E (biprod.snd : A₁ ⊞ A₂ ⟶ A₂)
      (extPullback E (biprod.inr : C₂ ⟶ C₁ ⊞ C₂) (biprodExt E δ₁ δ₂)) = δ₂ := by
  simp [biprodExt_def, extPullback_extPushforward, ← extPushforward_comp, ← extPullback_comp]
@[simp] lemma extPullback_inl_extPushforward_fst_biprodExt
    (δ₁ : (E.obj (Opposite.op C₁)).obj A₁) (δ₂ : (E.obj (Opposite.op C₂)).obj A₂) :
    extPullback E (biprod.inl : C₁ ⟶ C₁ ⊞ C₂)
      (extPushforward E (biprod.fst : A₁ ⊞ A₂ ⟶ A₁) (biprodExt E δ₁ δ₂)) = δ₁ := by
  rw [extPullback_extPushforward]; exact extPushforward_fst_extPullback_inl_biprodExt E δ₁ δ₂
@[simp] lemma extPullback_inr_extPushforward_snd_biprodExt
    (δ₁ : (E.obj (Opposite.op C₁)).obj A₁) (δ₂ : (E.obj (Opposite.op C₂)).obj A₂) :
    extPullback E (biprod.inr : C₂ ⟶ C₁ ⊞ C₂)
      (extPushforward E (biprod.snd : A₁ ⊞ A₂ ⟶ A₂) (biprodExt E δ₁ δ₂)) = δ₂ := by
  rw [extPullback_extPushforward]; exact extPushforward_snd_extPullback_inr_biprodExt E δ₁ δ₂

variable [∀ X : Cᵒᵖ, (E.obj X).Additive]
@[simp] lemma extPushforward_fst_extPullback_inr_biprodExt
    (δ₁ : (E.obj (Opposite.op C₁)).obj A₁) (δ₂ : (E.obj (Opposite.op C₂)).obj A₂) :
    extPushforward E (biprod.fst : A₁ ⊞ A₂ ⟶ A₁)
      (extPullback E (biprod.inr : C₂ ⟶ C₁ ⊞ C₂) (biprodExt E δ₁ δ₂)) = 0 := by
  simp [biprodExt_def, extPullback_extPushforward, ← extPushforward_comp, ← extPullback_comp]
@[simp] lemma extPushforward_snd_extPullback_inl_biprodExt
    (δ₁ : (E.obj (Opposite.op C₁)).obj A₁) (δ₂ : (E.obj (Opposite.op C₂)).obj A₂) :
    extPushforward E (biprod.snd : A₁ ⊞ A₂ ⟶ A₂)
      (extPullback E (biprod.inl : C₁ ⟶ C₁ ⊞ C₂) (biprodExt E δ₁ δ₂)) = 0 := by
  simp [biprodExt_def, extPullback_extPushforward, ← extPushforward_comp, ← extPullback_comp]
@[simp] lemma extPullback_inr_extPushforward_fst_biprodExt
    (δ₁ : (E.obj (Opposite.op C₁)).obj A₁) (δ₂ : (E.obj (Opposite.op C₂)).obj A₂) :
    extPullback E (biprod.inr : C₂ ⟶ C₁ ⊞ C₂)
      (extPushforward E (biprod.fst : A₁ ⊞ A₂ ⟶ A₁) (biprodExt E δ₁ δ₂)) = 0 := by
  rw [extPullback_extPushforward]; exact extPushforward_fst_extPullback_inr_biprodExt E δ₁ δ₂
@[simp] lemma extPullback_inl_extPushforward_snd_biprodExt
    (δ₁ : (E.obj (Opposite.op C₁)).obj A₁) (δ₂ : (E.obj (Opposite.op C₂)).obj A₂) :
    extPullback E (biprod.inl : C₁ ⟶ C₁ ⊞ C₂)
      (extPushforward E (biprod.snd : A₁ ⊞ A₂ ⟶ A₂) (biprodExt E δ₁ δ₂)) = 0 := by
  rw [extPullback_extPushforward]; exact extPushforward_snd_extPullback_inl_biprodExt E δ₁ δ₂

/-- Uniqueness of `biprodExt E δ₁ δ₂` by its four `(π_k, ι_ℓ)`-components. -/
theorem eq_biprodExt_iff (η : (E.obj (Opposite.op (C₁ ⊞ C₂))).obj (A₁ ⊞ A₂))
    (δ₁ : (E.obj (Opposite.op C₁)).obj A₁) (δ₂ : (E.obj (Opposite.op C₂)).obj A₂) :
    η = biprodExt E δ₁ δ₂ ↔
      extPushforward E (biprod.fst : A₁ ⊞ A₂ ⟶ A₁)
          (extPullback E (biprod.inl : C₁ ⟶ C₁ ⊞ C₂) η) = δ₁ ∧
        extPushforward E (biprod.fst : A₁ ⊞ A₂ ⟶ A₁)
          (extPullback E (biprod.inr : C₂ ⟶ C₁ ⊞ C₂) η) = 0 ∧
        extPushforward E (biprod.snd : A₁ ⊞ A₂ ⟶ A₂)
          (extPullback E (biprod.inl : C₁ ⟶ C₁ ⊞ C₂) η) = 0 ∧
        extPushforward E (biprod.snd : A₁ ⊞ A₂ ⟶ A₂)
          (extPullback E (biprod.inr : C₂ ⟶ C₁ ⊞ C₂) η) = δ₂ := by
  refine ⟨by rintro rfl; simp, fun ⟨h11, h12, h21, h22⟩ ↦ ?_⟩
  have hη : η = extPushforward E (𝟙 (A₁ ⊞ A₂)) (extPullback E (𝟙 (C₁ ⊞ C₂)) η) := by simp
  rw [hη, ← biprod.total (X := A₁) (Y := A₂), ← biprod.total (X := C₁) (Y := C₂)]
  simp only [extPullback_add, extPullback_comp, extPushforward_add, extPushforward_comp, map_add]
  rw [extPushforward_extPullback E biprod.fst biprod.fst,
    extPushforward_extPullback E biprod.fst biprod.snd,
    extPushforward_extPullback E biprod.snd biprod.fst,
    extPushforward_extPullback E biprod.snd biprod.snd, h11, h12, h21, h22]
  simp [biprodExt_def]
end Projections

/-- Biproducts preserve morphisms of $\mathbb{E}$-extensions. -/
theorem IsExtMorphism.biprod {E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}} [HasBinaryBiproducts C]
    {C₁ A₁ C₁' A₁' C₂ A₂ C₂' A₂' : C}
    {δ₁ : (E.obj (Opposite.op C₁)).obj A₁} {δ₁' : (E.obj (Opposite.op C₁')).obj A₁'}
    {δ₂ : (E.obj (Opposite.op C₂)).obj A₂} {δ₂' : (E.obj (Opposite.op C₂')).obj A₂'}
    {a₁ : A₁ ⟶ A₁'} {c₁ : C₁ ⟶ C₁'} {a₂ : A₂ ⟶ A₂'} {c₂ : C₂ ⟶ C₂'}
    (h₁ : IsExtMorphism E δ₁ δ₁' a₁ c₁) (h₂ : IsExtMorphism E δ₂ δ₂' a₂ c₂) :
    IsExtMorphism E (biprodExt E δ₁ δ₂) (biprodExt E δ₁' δ₂')
      (biprod.map a₁ a₂) (biprod.map c₁ c₂) := by
  rw [isExtMorphism_iff] at h₁ h₂ ⊢
  rw [biprodExt_def, biprodExt_def, map_add, map_add, ← extPushforward_comp, ← extPushforward_comp,
    biprod.inl_map, biprod.inr_map, extPushforward_comp, extPushforward_comp,
    extPushforward_extPullback E a₁ biprod.fst, extPushforward_extPullback E a₂ biprod.snd,
    h₁, h₂, extPullback_extPushforward, extPullback_extPushforward, ← extPullback_comp,
    ← extPullback_comp, ← biprod.map_fst, ← biprod.map_snd, extPullback_comp, extPullback_comp]
end BiprodExt
end ExtBifunctor

section ThreeTermSequences
variable {C : Type u} [Category.{v} C]

/-- A three-term sequence `A ⟶ mid ⟶ C₀` in `C`, with no zero-composition assumption. -/
@[ext]
structure ThreeTermSeq (C : Type u) [Category.{v} C] (A C₀ : C) : Type (max u v) where
  /-- The middle object. -/
  mid : C
  /-- The first morphism `A ⟶ mid`. -/
  hom₁ : A ⟶ mid
  /-- The second morphism `mid ⟶ C₀`. -/
  hom₂ : mid ⟶ C₀

namespace ThreeTermSeq
@[simp] lemma mk_mid {A C₀ : C} (m : C) (x : A ⟶ m) (y : m ⟶ C₀) :
    (ThreeTermSeq.mk m x y).mid = m := rfl
@[simp] lemma mk_hom₁ {A C₀ : C} (m : C) (x : A ⟶ m) (y : m ⟶ C₀) :
    (ThreeTermSeq.mk m x y).hom₁ = x := rfl
@[simp] lemma mk_hom₂ {A C₀ : C} (m : C) (x : A ⟶ m) (y : m ⟶ C₀) :
    (ThreeTermSeq.mk m x y).hom₂ = y := rfl
/-- Middle-term isomorphism equivalence on `ThreeTermSeq C A C₀`. -/
def Rel {A C₀ : C} (S T : ThreeTermSeq C A C₀) : Prop :=
  ∃ b : S.mid ≅ T.mid, S.hom₁ ≫ b.hom = T.hom₁ ∧ b.hom ≫ T.hom₂ = S.hom₂
lemma Rel.refl {A C₀ : C} (S : ThreeTermSeq C A C₀) : S.Rel S := ⟨Iso.refl S.mid, by simp, by simp⟩
lemma Rel.symm {A C₀ : C} {S T : ThreeTermSeq C A C₀} (h : S.Rel T) : T.Rel S := by
  obtain ⟨b, h₁, h₂⟩ := h; exact ⟨b.symm, by simp [← h₁], by simp [← h₂]⟩
lemma Rel.trans {A C₀ : C} {S T U : ThreeTermSeq C A C₀} (h₁ : S.Rel T) (h₂ : T.Rel U) :
    S.Rel U := by
  obtain ⟨b₁, h₁₁, h₁₂⟩ := h₁; obtain ⟨b₂, h₂₁, h₂₂⟩ := h₂
  exact ⟨b₁.trans b₂, by simp [reassoc_of% h₁₁, h₂₁], by simp [h₂₂, h₁₂]⟩
/-- Setoid of middle-term equivalence on `ThreeTermSeq C A C₀`. -/
instance setoid (C : Type u) [Category.{v} C] (A C₀ : C) : Setoid (ThreeTermSeq C A C₀) where
  r := Rel; iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩
lemma equiv_iff {A C₀ : C} (S T : ThreeTermSeq C A C₀) : S ≈ T ↔ S.Rel T := Iff.rfl
/-- The split three-term sequence `A ⟶ A ⊞ C₀ ⟶ C₀`. -/
noncomputable def split (A C₀ : C) [HasZeroMorphisms C] [HasBinaryBiproduct A C₀] :
    ThreeTermSeq C A C₀ := ⟨Limits.biprod A C₀, Limits.biprod.inl, Limits.biprod.snd⟩
lemma split_def (A C₀ : C) [HasZeroMorphisms C] [HasBinaryBiproduct A C₀] :
    split A C₀ = ⟨Limits.biprod A C₀, Limits.biprod.inl, Limits.biprod.snd⟩ := rfl
@[simp] lemma split_mid (A C₀ : C) [HasZeroMorphisms C] [HasBinaryBiproduct A C₀] :
    (split A C₀).mid = Limits.biprod A C₀ := rfl
@[simp] lemma split_hom₁ (A C₀ : C) [HasZeroMorphisms C] [HasBinaryBiproduct A C₀] :
    (split A C₀).hom₁ = Limits.biprod.inl := rfl
@[simp] lemma split_hom₂ (A C₀ : C) [HasZeroMorphisms C] [HasBinaryBiproduct A C₀] :
    (split A C₀).hom₂ = Limits.biprod.snd := rfl
/-- The opposite three-term sequence `C₀^op ⟶ mid^op ⟶ A^op` in `Cᵒᵖ`. -/
def op {A C₀ : C} (S : ThreeTermSeq C A C₀) :
    ThreeTermSeq Cᵒᵖ (Opposite.op C₀) (Opposite.op A) := ⟨Opposite.op S.mid, S.hom₂.op, S.hom₁.op⟩
@[simp] lemma op_mid {A C₀ : C} (S : ThreeTermSeq C A C₀) : S.op.mid = Opposite.op S.mid := rfl
@[simp] lemma op_hom₁ {A C₀ : C} (S : ThreeTermSeq C A C₀) : S.op.hom₁ = S.hom₂.op := rfl
@[simp] lemma op_hom₂ {A C₀ : C} (S : ThreeTermSeq C A C₀) : S.op.hom₂ = S.hom₁.op := rfl
/-- The unopposite three-term sequence `C₀.unop ⟶ mid.unop ⟶ A.unop` in `C`. -/
def unop {A C₀ : Cᵒᵖ} (S : ThreeTermSeq Cᵒᵖ A C₀) :
    ThreeTermSeq C (Opposite.unop C₀) (Opposite.unop A) :=
  ⟨Opposite.unop S.mid, S.hom₂.unop, S.hom₁.unop⟩
@[simp] lemma unop_mid {A C₀ : Cᵒᵖ} (S : ThreeTermSeq Cᵒᵖ A C₀) :
    S.unop.mid = Opposite.unop S.mid := rfl
@[simp] lemma unop_hom₁ {A C₀ : Cᵒᵖ} (S : ThreeTermSeq Cᵒᵖ A C₀) : S.unop.hom₁ = S.hom₂.unop := rfl
@[simp] lemma unop_hom₂ {A C₀ : Cᵒᵖ} (S : ThreeTermSeq Cᵒᵖ A C₀) : S.unop.hom₂ = S.hom₁.unop := rfl
@[simp] lemma op_unop {A C₀ : Cᵒᵖ} (S : ThreeTermSeq Cᵒᵖ A C₀) : S.unop.op = S := by cases S; rfl
@[simp] lemma unop_op {A C₀ : C} (S : ThreeTermSeq C A C₀) : S.op.unop = S := by cases S; rfl
lemma op_rel_op_iff {A C₀ : C} (S T : ThreeTermSeq C A C₀) : S.op.Rel T.op ↔ S.Rel T := by
  constructor
  · rintro ⟨b, h₁, h₂⟩; dsimp [op] at b h₁ h₂
    refine ⟨b.unop.symm, ?_, ?_⟩ <;> dsimp
    · have h := congrArg Quiver.Hom.unop h₂; dsimp at h
      rw [← h, Category.assoc]; change T.hom₁ ≫ (b.unop.hom ≫ b.unop.inv) = T.hom₁
      rw [b.unop.hom_inv_id, Category.comp_id]
    · have h := congrArg Quiver.Hom.unop h₁; dsimp at h
      rw [← h, ← Category.assoc]; change (b.unop.inv ≫ b.unop.hom) ≫ S.hom₂ = S.hom₂
      rw [b.unop.inv_hom_id, Category.id_comp]
  · rintro ⟨b, h₁, h₂⟩
    refine ⟨b.op.symm, ?_, ?_⟩ <;> apply Quiver.Hom.unop_inj <;> dsimp [op]
    · change b.inv ≫ S.hom₂ = T.hom₂; rw [← h₂, ← Category.assoc, b.inv_hom_id, Category.id_comp]
    · change T.hom₁ ≫ b.inv = S.hom₁; rw [← h₁, Category.assoc, b.hom_inv_id, Category.comp_id]
lemma unop_rel_unop_iff {A C₀ : Cᵒᵖ} (S T : ThreeTermSeq Cᵒᵖ A C₀) :
    S.unop.Rel T.unop ↔ S.Rel T := by simpa using (op_rel_op_iff S.unop T.unop).symm
end ThreeTermSeq

/-- Direct sum of two three-term sequences. -/
noncomputable def ThreeTermSeq.biprod [HasZeroMorphisms C] [HasBinaryBiproducts C]
    {A₁ C₁ A₂ C₂ : C} (S : ThreeTermSeq C A₁ C₁) (T : ThreeTermSeq C A₂ C₂) :
    ThreeTermSeq C (A₁ ⊞ A₂) (C₁ ⊞ C₂) :=
  ⟨S.mid ⊞ T.mid, biprod.map S.hom₁ T.hom₁, biprod.map S.hom₂ T.hom₂⟩
@[simp] lemma ThreeTermSeq.biprod_mid [HasZeroMorphisms C] [HasBinaryBiproducts C]
    {A₁ C₁ A₂ C₂ : C} (S : ThreeTermSeq C A₁ C₁) (T : ThreeTermSeq C A₂ C₂) :
    (S.biprod T).mid = (S.mid ⊞ T.mid) := rfl
@[simp] lemma ThreeTermSeq.biprod_hom₁ [HasZeroMorphisms C] [HasBinaryBiproducts C]
    {A₁ C₁ A₂ C₂ : C} (S : ThreeTermSeq C A₁ C₁) (T : ThreeTermSeq C A₂ C₂) :
    (S.biprod T).hom₁ = biprod.map S.hom₁ T.hom₁ := rfl
@[simp] lemma ThreeTermSeq.biprod_hom₂ [HasZeroMorphisms C] [HasBinaryBiproducts C]
    {A₁ C₁ A₂ C₂ : C} (S : ThreeTermSeq C A₁ C₁) (T : ThreeTermSeq C A₂ C₂) :
    (S.biprod T).hom₂ = biprod.map S.hom₂ T.hom₂ := rfl

lemma ThreeTermSeq.Rel.biprod [HasZeroMorphisms C] [HasBinaryBiproducts C] {A₁ C₁ A₂ C₂ : C}
    {S S' : ThreeTermSeq C A₁ C₁} {T T' : ThreeTermSeq C A₂ C₂}
    (hS : S.Rel S') (hT : T.Rel T') : (S.biprod T).Rel (S'.biprod T') := by
  obtain ⟨b₁, h₁₁, h₁₂⟩ := hS; obtain ⟨b₂, h₂₁, h₂₂⟩ := hT
  refine ⟨biprod.mapIso b₁ b₂, ?_, ?_⟩
  · dsimp [ThreeTermSeq.biprod]; apply biprod.hom_ext <;>
      simp [Category.assoc, biprod.mapIso_hom, h₁₁, h₂₁]
  · dsimp [ThreeTermSeq.biprod]; apply biprod.hom_ext' <;>
      simp [biprod.mapIso_hom, reassoc_of% h₁₂, reassoc_of% h₂₂]

/-- Equivalence classes of three-term sequences `A ⟶ B ⟶ C₀` up to middle-term isomorphism. -/
def ThreeTermSeqClass (C : Type u) [Category.{v} C] (A C₀ : C) : Type (max u v) :=
  Quotient (ThreeTermSeq.setoid C A C₀)

namespace ThreeTermSeqClass
/-- The equivalence class of a three-term sequence `S`. -/
def mk {A C₀ : C} (S : ThreeTermSeq C A C₀) : ThreeTermSeqClass C A C₀ :=
  Quotient.mk (ThreeTermSeq.setoid C A C₀) S
@[simp] theorem equiv_iff {A C₀ : C} (S T : ThreeTermSeq C A C₀) :
    (⟦S⟧ : ThreeTermSeqClass C A C₀) = ⟦T⟧ ↔ S.Rel T := Quotient.eq
@[simp] theorem mk_eq_mk_iff {A C₀ : C} (S T : ThreeTermSeq C A C₀) :
    mk S = mk T ↔ S.Rel T := Quotient.eq
@[elab_as_elim] lemma ind {A C₀ : C} {motive : ThreeTermSeqClass C A C₀ → Prop}
    (h : ∀ S : ThreeTermSeq C A C₀, motive (mk S)) (s : ThreeTermSeqClass C A C₀) :
    motive s := Quotient.ind h s
/-- The split equivalence class `0_{A, C₀} := [A ⟶ A ⊞ C₀ ⟶ C₀]`. -/
noncomputable def split (A C₀ : C) [HasZeroMorphisms C] [HasBinaryBiproduct A C₀] :
    ThreeTermSeqClass C A C₀ := mk (ThreeTermSeq.split A C₀)
lemma split_def (A C₀ : C) [HasZeroMorphisms C] [HasBinaryBiproduct A C₀] :
    split A C₀ = mk (ThreeTermSeq.split A C₀) := rfl
/-- Opposite of an equivalence class of three-term sequences. -/
def op {A C₀ : C} (s : ThreeTermSeqClass C A C₀) :
    ThreeTermSeqClass Cᵒᵖ (Opposite.op C₀) (Opposite.op A) :=
  Quotient.liftOn s (fun S ↦ mk S.op) fun _ _ h ↦
    Quotient.sound ((ThreeTermSeq.op_rel_op_iff _ _).mpr h)
@[simp] lemma op_mk {A C₀ : C} (S : ThreeTermSeq C A C₀) : (mk S).op = mk S.op := rfl
/-- Unopposite of an equivalence class of three-term sequences in `Cᵒᵖ`. -/
def unop {A C₀ : Cᵒᵖ} (s : ThreeTermSeqClass Cᵒᵖ A C₀) :
    ThreeTermSeqClass C (Opposite.unop C₀) (Opposite.unop A) :=
  Quotient.liftOn s (fun S ↦ mk S.unop) fun _ _ h ↦
    Quotient.sound ((ThreeTermSeq.unop_rel_unop_iff _ _).mpr h)
@[simp] lemma unop_mk {A C₀ : Cᵒᵖ} (S : ThreeTermSeq Cᵒᵖ A C₀) : (mk S).unop = mk S.unop := rfl
@[simp] lemma op_unop {A C₀ : Cᵒᵖ} (s : ThreeTermSeqClass Cᵒᵖ A C₀) : s.unop.op = s := by
  induction s using ind with | h S => simp
@[simp] lemma unop_op {A C₀ : C} (s : ThreeTermSeqClass C A C₀) : s.op.unop = s := by
  induction s using ind with | h S => simp
end ThreeTermSeqClass

/-- Direct sum of equivalence classes of three-term sequences. -/
noncomputable def ThreeTermSeqClass.biprod [HasZeroMorphisms C] [HasBinaryBiproducts C]
    {A₁ C₁ A₂ C₂ : C} (s₁ : ThreeTermSeqClass C A₁ C₁) (s₂ : ThreeTermSeqClass C A₂ C₂) :
    ThreeTermSeqClass C (A₁ ⊞ A₂) (C₁ ⊞ C₂) :=
  Quotient.liftOn₂ s₁ s₂ (fun S₁ S₂ ↦ ThreeTermSeqClass.mk (S₁.biprod S₂)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (h₁.biprod h₂)
@[simp] lemma ThreeTermSeqClass.biprod_mk [HasZeroMorphisms C] [HasBinaryBiproducts C]
    {A₁ C₁ A₂ C₂ : C} (S₁ : ThreeTermSeq C A₁ C₁) (S₂ : ThreeTermSeq C A₂ C₂) :
    (ThreeTermSeqClass.mk S₁).biprod (ThreeTermSeqClass.mk S₂) =
      ThreeTermSeqClass.mk (S₁.biprod S₂) := rfl

@[simp] lemma ThreeTermSeqClass.op_split [HasZeroMorphisms C] [HasBinaryBiproducts C] (A C₀ : C) :
    (ThreeTermSeqClass.split A C₀).op =
      ThreeTermSeqClass.split (Opposite.op C₀) (Opposite.op A) := by
  rw [split_def, op_mk, split_def, mk_eq_mk_iff]
  refine ⟨(biprod.opIso A C₀).trans (biprod.braiding (Opposite.op A) (Opposite.op C₀)), ?_, ?_⟩
  · dsimp [ThreeTermSeq.split]; rw [← Category.assoc, biprod.snd_op_opIso_hom]; ext <;> simp
  · dsimp [ThreeTermSeq.split]; rw [Category.assoc]; apply Quiver.Hom.unop_inj; simp

@[simp] lemma ThreeTermSeqClass.unop_split [HasZeroMorphisms C] [HasBinaryBiproducts C]
    (A C₀ : Cᵒᵖ) : (ThreeTermSeqClass.split A C₀).unop =
      ThreeTermSeqClass.split (Opposite.unop C₀) (Opposite.unop A) := by
  have h := congrArg ThreeTermSeqClass.unop (op_split (Opposite.unop C₀) (Opposite.unop A))
  rw [unop_op] at h; exact h.symm

lemma ThreeTermSeqClass.split_biprod [Preadditive C] [HasBinaryBiproducts C] (A₁ C₁ A₂ C₂ : C) :
    (ThreeTermSeqClass.split A₁ C₁).biprod (ThreeTermSeqClass.split A₂ C₂) =
      ThreeTermSeqClass.split (A₁ ⊞ A₂) (C₁ ⊞ C₂) := by
  rw [split_def, split_def, biprod_mk, split_def, mk_eq_mk_iff]
  let m : ((A₁ ⊞ C₁) ⊞ (A₂ ⊞ C₂)) ⟶ ((A₁ ⊞ A₂) ⊞ (C₁ ⊞ C₂)) :=
    biprod.lift (biprod.lift (biprod.fst ≫ biprod.fst) (biprod.snd ≫ biprod.fst))
      (biprod.lift (biprod.fst ≫ biprod.snd) (biprod.snd ≫ biprod.snd))
  let m' : ((A₁ ⊞ A₂) ⊞ (C₁ ⊞ C₂)) ⟶ ((A₁ ⊞ C₁) ⊞ (A₂ ⊞ C₂)) :=
    biprod.lift (biprod.lift (biprod.fst ≫ biprod.fst) (biprod.snd ≫ biprod.fst))
      (biprod.lift (biprod.fst ≫ biprod.snd) (biprod.snd ≫ biprod.snd))
  refine ⟨⟨m, m', ?_, ?_⟩, ?_, ?_⟩ <;> dsimp only [ThreeTermSeq.biprod, ThreeTermSeq.split]
  · apply biprod.hom_ext <;> apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
      apply biprod.hom_ext' <;> simp [m, m']
  · apply biprod.hom_ext <;> apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
      apply biprod.hom_ext' <;> simp [m, m']
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;> apply biprod.hom_ext <;> simp [m]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [m]
end ThreeTermSequences

section Realizations
variable {C : Type u} [Category.{v} C]

/-- The opposite extension bifunctor `E^op : (Cᵒᵖ)ᵒᵖ ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{w}` (`E(C, A)`). -/
@[reducible] def opExt (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) :
    (Cᵒᵖ)ᵒᵖ ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj X :=
    { obj := fun Y ↦ (E.obj Y).obj X.unop.unop
      map := fun f ↦ (E.map f).app X.unop.unop
      map_id := fun _ ↦ by simp
      map_comp := fun _ _ ↦ by simp }
  map g :=
    { app := fun Y ↦ (E.obj Y).map g.unop.unop
      naturality := fun {_ _} f ↦ ((E.map f).naturality g.unop.unop).symm }
  map_id _ := by ext Y; simp
  map_comp _ _ := by ext Y; simp

/-- Contravariant additivity of the opposite extension bifunctor `opExt E`. -/
instance instAdditiveOpExt [Preadditive C] (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w})
    [∀ X : Cᵒᵖ, (E.obj X).Additive] : (opExt E).Additive where
  map_add {_ _ _ _} := NatTrans.ext (funext fun _ ↦ by dsimp [opExt]; rw [Functor.map_add])
/-- Covariant additivity of `(opExt E).obj X`. -/
instance instAdditiveOpExtObj [Preadditive C] (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) [E.Additive]
    (X : (Cᵒᵖ)ᵒᵖ) : ((opExt E).obj X).Additive where
  map_add {_ _ _ _} := by dsimp [opExt]; rw [E.map_add, NatTrans.app_add]

/-- A realization of `E` lifts every morphism of $\mathbb{E}$-extensions `(a, c) : δ → δ'` to a
middle-term morphism between representatives. -/
def IsRealization (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w})
    (s : ∀ {C₀ A : C}, (E.obj (Opposite.op C₀)).obj A → ThreeTermSeqClass C A C₀) : Prop :=
  ∀ {C₀ A C' A' : C} {δ : (E.obj (Opposite.op C₀)).obj A}
    {δ' : (E.obj (Opposite.op C')).obj A'} {a : A ⟶ A'} {c : C₀ ⟶ C'},
    IsExtMorphism E δ δ' a c →
    ∀ {T : ThreeTermSeq C A C₀} {T' : ThreeTermSeq C A' C'},
      s δ = ThreeTermSeqClass.mk T → s δ' = ThreeTermSeqClass.mk T' →
      ∃ b : T.mid ⟶ T'.mid, T.hom₁ ≫ b = a ≫ T'.hom₁ ∧ b ≫ T'.hom₂ = T.hom₂ ≫ c

lemma IsRealization.op {E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}}
    {s : ∀ {C₀ A : C}, (E.obj (Opposite.op C₀)).obj A → ThreeTermSeqClass C A C₀}
    (hs : IsRealization E s) :
    IsRealization (opExt E)
      (fun {A C₀ : Cᵒᵖ} (δ : ((opExt E).obj (Opposite.op A)).obj C₀) ↦
        (s (C₀ := C₀.unop) (A := A.unop) δ).op) := by
  intro A₀ C₀ A' C' δ δ' a c hac T T' hT hT'
  have hac' : IsExtMorphism E (C₀ := C'.unop) (A := A'.unop) (C' := C₀.unop) (A' := A₀.unop)
      δ' δ c.unop a.unop := by rw [isExtMorphism_iff] at hac ⊢; exact hac.symm
  have hTu : s (C₀ := C₀.unop) (A := A₀.unop) δ = ThreeTermSeqClass.mk T.unop := by
    simpa using congrArg ThreeTermSeqClass.unop hT
  have hT'u : s (C₀ := C'.unop) (A := A'.unop) δ' = ThreeTermSeqClass.mk T'.unop := by
    simpa using congrArg ThreeTermSeqClass.unop hT'
  obtain ⟨b, hb₁, hb₂⟩ := hs hac' hT'u hTu
  exact ⟨b.op, Quiver.Hom.unop_inj (by simpa [← hb₂]), Quiver.Hom.unop_inj (by simpa [← hb₁])⟩

/-- An additive realization is a realization `s` preserving zero extensions and direct sums. -/
structure IsAdditiveRealization [Preadditive C] [HasBinaryBiproducts C]
    (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w})
    (s : ∀ {C₀ A : C}, (E.obj (Opposite.op C₀)).obj A → ThreeTermSeqClass C A C₀) : Prop where
  /-- `s` lifts every morphism of $\mathbb{E}$-extensions. -/
  isRealization : IsRealization E s
  /-- `s` sends `0 ∈ E(C₀, A)` to `ThreeTermSeqClass.split A C₀`. -/
  map_zero : ∀ C₀ A : C, s (0 : (E.obj (Opposite.op C₀)).obj A) = ThreeTermSeqClass.split A C₀
  /-- `s` sends direct sums of extensions to direct sums of sequence classes. -/
  map_biprod : ∀ {C₁ A₁ C₂ A₂ : C}
    (δ₁ : (E.obj (Opposite.op C₁)).obj A₁) (δ₂ : (E.obj (Opposite.op C₂)).obj A₂),
    s (biprodExt E δ₁ δ₂) = (s δ₁).biprod (s δ₂)
end Realizations

/-- A Nakaoka–Palu external triangulation on an additive category `C` (`(ET1)`–`(ET4)^op`). -/
structure ExtriangulatedStructure (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] : Type (max u v (w + 1)) where
  /-- The extension bifunctor `E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}`. -/
  E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}
  /-- `(ET1)` contravariant additivity of `E`. -/
  additive_E : E.Additive
  /-- `(ET1)` covariant additivity of `E`. -/
  additive_obj : ∀ X : Cᵒᵖ, (E.obj X).Additive
  /-- Assignment of three-term sequence classes to $\mathbb{E}$-extensions. -/
  realization : ∀ {C₀ A : C}, (E.obj (Opposite.op C₀)).obj A → ThreeTermSeqClass C A C₀
  /-- `(ET2)`: `realization` is an additive realization of `E`. -/
  isAdditiveRealization : IsAdditiveRealization E realization
  /-- `(ET3)`: extending a left commutative square between realized extensions. -/
  et3 : ∀ {C₀ A C' A' : C} {δ : (E.obj (Opposite.op C₀)).obj A}
      {δ' : (E.obj (Opposite.op C')).obj A'}
      {T : ThreeTermSeq C A C₀} {T' : ThreeTermSeq C A' C'},
      realization δ = ThreeTermSeqClass.mk T → realization δ' = ThreeTermSeqClass.mk T' →
      ∀ {a : A ⟶ A'} {b : T.mid ⟶ T'.mid}, T.hom₁ ≫ b = a ≫ T'.hom₁ →
      ∃ c : C₀ ⟶ C', IsExtMorphism E δ δ' a c ∧ T.hom₂ ≫ c = b ≫ T'.hom₂
  /-- `(ET3)^op`: extending a right commutative square between realized extensions. -/
  et3Op : ∀ {C₀ A C' A' : C} {δ : (E.obj (Opposite.op C₀)).obj A}
      {δ' : (E.obj (Opposite.op C')).obj A'}
      {T : ThreeTermSeq C A C₀} {T' : ThreeTermSeq C A' C'},
      realization δ = ThreeTermSeqClass.mk T → realization δ' = ThreeTermSeqClass.mk T' →
      ∀ {b : T.mid ⟶ T'.mid} {c : C₀ ⟶ C'}, b ≫ T'.hom₂ = T.hom₂ ≫ c →
      ∃ a : A ⟶ A', IsExtMorphism E δ δ' a c ∧ T.hom₁ ≫ b = a ≫ T'.hom₁
  /-- `(ET4)`: octahedral axiom for composing inflations. -/
  et4 : ∀ {A B C₀ D F : C} {f : A ⟶ B} {f' : B ⟶ D} {g : B ⟶ C₀} {g' : C₀ ⟶ F}
      {δ : (E.obj (Opposite.op D)).obj A} {δ' : (E.obj (Opposite.op F)).obj B},
      realization δ = ThreeTermSeqClass.mk ⟨B, f, f'⟩ →
      realization δ' = ThreeTermSeqClass.mk ⟨C₀, g, g'⟩ →
      ∃ (E₀ : C) (h' : C₀ ⟶ E₀) (d : D ⟶ E₀) (e : E₀ ⟶ F)
        (δ'' : (E.obj (Opposite.op E₀)).obj A),
        realization δ'' = ThreeTermSeqClass.mk ⟨C₀, f ≫ g, h'⟩ ∧
        f' ≫ d = g ≫ h' ∧ h' ≫ e = g' ∧
        realization (extPushforward E f' δ') = ThreeTermSeqClass.mk ⟨E₀, d, e⟩ ∧
        extPullback E d δ'' = δ ∧ extPushforward E f δ'' = extPullback E e δ'
  /-- `(ET4)^op`: dual octahedral axiom for composing deflations. -/
  et4Op : ∀ {A B C₀ D F : C} {f : D ⟶ B} {f' : B ⟶ A} {g : F ⟶ C₀} {g' : C₀ ⟶ B}
      {δ : (E.obj (Opposite.op A)).obj D} {δ' : (E.obj (Opposite.op B)).obj F},
      realization δ = ThreeTermSeqClass.mk ⟨B, f, f'⟩ →
      realization δ' = ThreeTermSeqClass.mk ⟨C₀, g, g'⟩ →
      ∃ (E₀ : C) (h : E₀ ⟶ C₀) (d : F ⟶ E₀) (e : E₀ ⟶ D)
        (δ'' : (E.obj (Opposite.op A)).obj E₀),
        realization δ'' = ThreeTermSeqClass.mk ⟨C₀, h, g' ≫ f'⟩ ∧
        e ≫ f = h ≫ g' ∧ d ≫ h = g ∧
        realization (extPullback E f δ') = ThreeTermSeqClass.mk ⟨E₀, d, e⟩ ∧
        extPushforward E e δ'' = δ ∧ extPullback E f' δ'' = extPushforward E d δ'

namespace ExtriangulatedStructure

section CoreAPI
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Contravariant additivity instance for `S.E`. -/
instance instAdditiveE (S : ExtriangulatedStructure.{w} C) : S.E.Additive := S.additive_E
/-- Covariant additivity instance for `S.E.obj X`. -/
instance instAdditiveEObj (S : ExtriangulatedStructure.{w} C) (X : Cᵒᵖ) :
    (S.E.obj X).Additive := S.additive_obj X

variable (S : ExtriangulatedStructure.{w} C)
/-- Covariant pushforward along `a : A ⟶ A'` for `S.E`. -/
abbrev pushforward {C₀ A A' : C} (a : A ⟶ A') :
    (S.E.obj (Opposite.op C₀)).obj A →+ (S.E.obj (Opposite.op C₀)).obj A' := extPushforward S.E a
/-- Contravariant pullback along `c : C' ⟶ C₀` for `S.E`. -/
abbrev pullback {C₀ C' A : C} (c : C' ⟶ C₀) :
    (S.E.obj (Opposite.op C₀)).obj A →+ (S.E.obj (Opposite.op C')).obj A := extPullback S.E c
/-- Direct sum `δ₁ ⊕ δ₂` of $\mathbb{E}$-extensions in `S`. -/
noncomputable abbrev biprodExt {C₁ A₁ C₂ A₂ : C}
    (δ₁ : (S.E.obj (Opposite.op C₁)).obj A₁) (δ₂ : (S.E.obj (Opposite.op C₂)).obj A₂) :
    (S.E.obj (Opposite.op (C₁ ⊞ C₂))).obj (A₁ ⊞ A₂) := CategoryTheory.biprodExt S.E δ₁ δ₂
/-- Morphism of $\mathbb{E}$-extensions `(a, c) : δ → δ'` relative to `S`. -/
abbrev IsExtMorphism {C₀ A C' A' : C}
    (δ : (S.E.obj (Opposite.op C₀)).obj A) (δ' : (S.E.obj (Opposite.op C')).obj A')
    (a : A ⟶ A') (c : C₀ ⟶ C') : Prop := CategoryTheory.IsExtMorphism S.E δ δ' a c

/-- Predicate asserting that `T` belongs to `S.realization δ`. -/
def Realizes {C₀ A : C} (δ : (S.E.obj (Opposite.op C₀)).obj A) (T : ThreeTermSeq C A C₀) : Prop :=
  S.realization δ = ThreeTermSeqClass.mk T
lemma realizes_iff {C₀ A : C} (δ : (S.E.obj (Opposite.op C₀)).obj A) (T : ThreeTermSeq C A C₀) :
    S.Realizes δ T ↔ S.realization δ = ThreeTermSeqClass.mk T := Iff.rfl
lemma exists_realizes {C₀ A : C} (δ : (S.E.obj (Opposite.op C₀)).obj A) :
    ∃ T : ThreeTermSeq C A C₀, S.Realizes δ T := by
  obtain ⟨T, hT⟩ := Quotient.exists_rep (S.realization δ); exact ⟨T, hT.symm⟩
lemma realizes_of_rel {C₀ A : C} {δ : (S.E.obj (Opposite.op C₀)).obj A}
    {T₁ T₂ : ThreeTermSeq C A C₀} (h : S.Realizes δ T₁) (hrel : T₁.Rel T₂) :
    S.Realizes δ T₂ := h.trans (Quotient.sound hrel)
lemma realizes_lift {C₀ A C' A' : C} {δ : (S.E.obj (Opposite.op C₀)).obj A}
    {δ' : (S.E.obj (Opposite.op C')).obj A'} {a : A ⟶ A'} {c : C₀ ⟶ C'}
    (hac : S.IsExtMorphism δ δ' a c) {T : ThreeTermSeq C A C₀} {T' : ThreeTermSeq C A' C'}
    (hT : S.Realizes δ T) (hT' : S.Realizes δ' T') :
    ∃ b : T.mid ⟶ T'.mid, T.hom₁ ≫ b = a ≫ T'.hom₁ ∧ b ≫ T'.hom₂ = T.hom₂ ≫ c :=
  S.isAdditiveRealization.isRealization hac hT hT'
lemma realizes_biprod {C₁ A₁ C₂ A₂ : C}
    {δ₁ : (S.E.obj (Opposite.op C₁)).obj A₁} {δ₂ : (S.E.obj (Opposite.op C₂)).obj A₂}
    {T₁ : ThreeTermSeq C A₁ C₁} {T₂ : ThreeTermSeq C A₂ C₂}
    (h₁ : S.Realizes δ₁ T₁) (h₂ : S.Realizes δ₂ T₂) :
    S.Realizes (S.biprodExt δ₁ δ₂) (T₁.biprod T₂) := by
  rw [realizes_iff, S.isAdditiveRealization.map_biprod, h₁, h₂, ThreeTermSeqClass.biprod_mk]
lemma realizes_et3 {C₀ A C' A' : C} {δ : (S.E.obj (Opposite.op C₀)).obj A}
    {δ' : (S.E.obj (Opposite.op C')).obj A'} {T : ThreeTermSeq C A C₀} {T' : ThreeTermSeq C A' C'}
    (hT : S.Realizes δ T) (hT' : S.Realizes δ' T')
    {a : A ⟶ A'} {b : T.mid ⟶ T'.mid} (hab : T.hom₁ ≫ b = a ≫ T'.hom₁) :
    ∃ c : C₀ ⟶ C', S.IsExtMorphism δ δ' a c ∧ T.hom₂ ≫ c = b ≫ T'.hom₂ := S.et3 hT hT' hab
lemma realizes_et3Op {C₀ A C' A' : C} {δ : (S.E.obj (Opposite.op C₀)).obj A}
    {δ' : (S.E.obj (Opposite.op C')).obj A'} {T : ThreeTermSeq C A C₀} {T' : ThreeTermSeq C A' C'}
    (hT : S.Realizes δ T) (hT' : S.Realizes δ' T')
    {b : T.mid ⟶ T'.mid} {c : C₀ ⟶ C'} (hbc : b ≫ T'.hom₂ = T.hom₂ ≫ c) :
    ∃ a : A ⟶ A', S.IsExtMorphism δ δ' a c ∧ T.hom₁ ≫ b = a ≫ T'.hom₁ := S.et3Op hT hT' hbc

/-- Predicate asserting that `A ⟶ B ⟶ C₀` is an $\mathbb{E}$-conflation for `S`. -/
def IsConflation {A B C₀ : C} (f : A ⟶ B) (g : B ⟶ C₀) : Prop :=
  ∃ δ : (S.E.obj (Opposite.op C₀)).obj A, S.Realizes δ ⟨B, f, g⟩
lemma isConflation_iff {A B C₀ : C} (f : A ⟶ B) (g : B ⟶ C₀) :
    S.IsConflation f g ↔ ∃ δ : (S.E.obj (Opposite.op C₀)).obj A, S.Realizes δ ⟨B, f, g⟩ := Iff.rfl
lemma Realizes.isConflation {A B C₀ : C} {δ : (S.E.obj (Opposite.op C₀)).obj A}
    {f : A ⟶ B} {g : B ⟶ C₀} (h : S.Realizes δ ⟨B, f, g⟩) : S.IsConflation f g := ⟨δ, h⟩

/-- Predicate asserting that `f : A ⟶ B` is an $\mathbb{E}$-inflation for `S`. -/
def IsInflation {A B : C} (f : A ⟶ B) : Prop := ∃ (C₀ : C) (g : B ⟶ C₀), S.IsConflation f g
lemma isInflation_iff {A B : C} (f : A ⟶ B) :
    S.IsInflation f ↔ ∃ (C₀ : C) (g : B ⟶ C₀), S.IsConflation f g := Iff.rfl
lemma IsConflation.isInflation {A B C₀ : C} {f : A ⟶ B} {g : B ⟶ C₀} (h : S.IsConflation f g) :
    S.IsInflation f := ⟨C₀, g, h⟩

/-- Predicate asserting that `g : B ⟶ C₀` is an $\mathbb{E}$-deflation for `S`. -/
def IsDeflation {B C₀ : C} (g : B ⟶ C₀) : Prop := ∃ (A : C) (f : A ⟶ B), S.IsConflation f g
lemma isDeflation_iff {B C₀ : C} (g : B ⟶ C₀) :
    S.IsDeflation g ↔ ∃ (A : C) (f : A ⟶ B), S.IsConflation f g := Iff.rfl
lemma IsConflation.isDeflation {A B C₀ : C} {f : A ⟶ B} {g : B ⟶ C₀} (h : S.IsConflation f g) :
    S.IsDeflation g := ⟨A, f, h⟩
end CoreAPI

section ETriangles
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- An $\mathbb{E}$-triangle `obj₁ ⟶ obj₂ ⟶ obj₃` with extension `ext` realized by it. -/
structure ETriangle (S : ExtriangulatedStructure.{w} C) : Type (max u v w) where
  /-- First object. -/
  obj₁ : C
  /-- Middle object. -/
  obj₂ : C
  /-- Third object. -/
  obj₃ : C
  /-- First morphism `obj₁ ⟶ obj₂`. -/
  hom₁ : obj₁ ⟶ obj₂
  /-- Second morphism `obj₂ ⟶ obj₃`. -/
  hom₂ : obj₂ ⟶ obj₃
  /-- Extension class `δ ∈ E(obj₃, obj₁)`. -/
  ext : (S.E.obj (Opposite.op obj₃)).obj obj₁
  /-- Realization proof. -/
  realizes : S.Realizes ext ⟨obj₂, hom₁, hom₂⟩

namespace ETriangle
lemma isConflation {S : ExtriangulatedStructure.{w} C} (T : S.ETriangle) :
    S.IsConflation T.hom₁ T.hom₂ := ⟨T.ext, T.realizes⟩
lemma isInflation {S : ExtriangulatedStructure.{w} C} (T : S.ETriangle) :
    S.IsInflation T.hom₁ := T.isConflation.isInflation
lemma isDeflation {S : ExtriangulatedStructure.{w} C} (T : S.ETriangle) :
    S.IsDeflation T.hom₂ := T.isConflation.isDeflation
/-- A morphism of $\mathbb{E}$-triangles `(hom₁, hom₂, hom₃) : T ⟶ T'`. -/
@[ext]
structure Hom {S : ExtriangulatedStructure.{w} C} (T T' : S.ETriangle) : Type v where
  /-- First component. -/
  hom₁ : T.obj₁ ⟶ T'.obj₁
  /-- Second component. -/
  hom₂ : T.obj₂ ⟶ T'.obj₂
  /-- Third component. -/
  hom₃ : T.obj₃ ⟶ T'.obj₃
  /-- Left square commutativity. -/
  comm₁₂ : T.hom₁ ≫ hom₂ = hom₁ ≫ T'.hom₁ := by cat_disch
  /-- Right square commutativity. -/
  comm₂₃ : hom₂ ≫ T'.hom₂ = T.hom₂ ≫ hom₃ := by cat_disch
  /-- Extension compatibility. -/
  isExtMorphism : S.IsExtMorphism T.ext T'.ext hom₁ hom₃ := by cat_disch
attribute [reassoc (attr := simp)] Hom.comm₁₂ Hom.comm₂₃
/-- The identity morphism of an $\mathbb{E}$-triangle `T`. -/
def Hom.id {S : ExtriangulatedStructure.{w} C} (T : S.ETriangle) : Hom T T :=
  ⟨𝟙 T.obj₁, 𝟙 T.obj₂, 𝟙 T.obj₃, by simp, by simp, CategoryTheory.IsExtMorphism.id T.ext⟩
/-- Composition of morphisms of $\mathbb{E}$-triangles. -/
def Hom.comp {S : ExtriangulatedStructure.{w} C} {T₁ T₂ T₃ : S.ETriangle}
    (φ : Hom T₁ T₂) (ψ : Hom T₂ T₃) : Hom T₁ T₃ :=
  ⟨φ.hom₁ ≫ ψ.hom₁, φ.hom₂ ≫ ψ.hom₂, φ.hom₃ ≫ ψ.hom₃,
    by simp [reassoc_of% φ.comm₁₂], by simp [φ.comm₂₃_assoc],
    φ.isExtMorphism.comp ψ.isExtMorphism⟩
/-- Category structure on `S.ETriangle`. -/
instance instCategory (S : ExtriangulatedStructure.{w} C) : Category S.ETriangle where
  Hom := Hom; id := Hom.id; comp := Hom.comp
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)
@[ext] lemma hom_ext {S : ExtriangulatedStructure.{w} C} {T T' : S.ETriangle}
    {φ ψ : T ⟶ T'} (h₁ : φ.hom₁ = ψ.hom₁) (h₂ : φ.hom₂ = ψ.hom₂) (h₃ : φ.hom₃ = ψ.hom₃) :
    φ = ψ := Hom.ext h₁ h₂ h₃
@[simp] lemma id_hom₁ {S : ExtriangulatedStructure.{w} C} (T : S.ETriangle) :
    (𝟙 T : T ⟶ T).hom₁ = 𝟙 T.obj₁ := rfl
@[simp] lemma id_hom₂ {S : ExtriangulatedStructure.{w} C} (T : S.ETriangle) :
    (𝟙 T : T ⟶ T).hom₂ = 𝟙 T.obj₂ := rfl
@[simp] lemma id_hom₃ {S : ExtriangulatedStructure.{w} C} (T : S.ETriangle) :
    (𝟙 T : T ⟶ T).hom₃ = 𝟙 T.obj₃ := rfl
@[simp] lemma comp_hom₁ {S : ExtriangulatedStructure.{w} C} {T₁ T₂ T₃ : S.ETriangle}
    (φ : T₁ ⟶ T₂) (ψ : T₂ ⟶ T₃) : (φ ≫ ψ).hom₁ = φ.hom₁ ≫ ψ.hom₁ := rfl
@[simp] lemma comp_hom₂ {S : ExtriangulatedStructure.{w} C} {T₁ T₂ T₃ : S.ETriangle}
    (φ : T₁ ⟶ T₂) (ψ : T₂ ⟶ T₃) : (φ ≫ ψ).hom₂ = φ.hom₂ ≫ ψ.hom₂ := rfl
@[simp] lemma comp_hom₃ {S : ExtriangulatedStructure.{w} C} {T₁ T₂ T₃ : S.ETriangle}
    (φ : T₁ ⟶ T₂) (ψ : T₂ ⟶ T₃) : (φ ≫ ψ).hom₃ = φ.hom₃ ≫ ψ.hom₃ := rfl
private lemma inv_isExtMorphism {S : ExtriangulatedStructure.{w} C}
    {C₀ A C' A' : C} {δ : (S.E.obj (Opposite.op C₀)).obj A}
    {δ' : (S.E.obj (Opposite.op C')).obj A'} {a : A ⟶ A'} {c : C₀ ⟶ C'}
    [IsIso a] [IsIso c] (hac : S.IsExtMorphism δ δ' a c) :
    S.IsExtMorphism δ' δ (inv a) (inv c) := by
  simp only [isExtMorphism_iff] at hac ⊢
  have h1 := congrArg (S.pullback (inv c)) hac
  rw [← extPullback_comp, IsIso.inv_hom_id, extPullback_id, extPullback_extPushforward] at h1
  have h2 := congrArg (S.pushforward (inv a)) h1
  rw [← extPushforward_comp, IsIso.hom_inv_id, extPushforward_id] at h2; exact h2.symm
/-- Construct an isomorphism `T ≅ T'` in `S.ETriangle` from component isomorphisms. -/
def isoMk {S : ExtriangulatedStructure.{w} C} {T T' : S.ETriangle}
    (e₁ : T.obj₁ ≅ T'.obj₁) (e₂ : T.obj₂ ≅ T'.obj₂) (e₃ : T.obj₃ ≅ T'.obj₃)
    (h₁₂ : T.hom₁ ≫ e₂.hom = e₁.hom ≫ T'.hom₁) (h₂₃ : e₂.hom ≫ T'.hom₂ = T.hom₂ ≫ e₃.hom)
    (hδ : S.IsExtMorphism T.ext T'.ext e₁.hom e₃.hom) : T ≅ T' where
  hom := ⟨e₁.hom, e₂.hom, e₃.hom, h₁₂, h₂₃, hδ⟩
  inv := ⟨e₁.inv, e₂.inv, e₃.inv, by rw [← cancel_mono e₂.hom]; simp [h₁₂],
    by rw [← cancel_mono e₃.hom]; simp [← h₂₃], by simpa using inv_isExtMorphism hδ⟩
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp
/-- An $\mathbb{E}$-triangle morphism is an isomorphism iff its three components are isos. -/
theorem isIso_iff {S : ExtriangulatedStructure.{w} C} {T T' : S.ETriangle} (φ : T ⟶ T') :
    IsIso φ ↔ IsIso φ.hom₁ ∧ IsIso φ.hom₂ ∧ IsIso φ.hom₃ := by
  refine ⟨fun _ ↦ ⟨⟨⟨(inv φ).hom₁, congrArg Hom.hom₁ (IsIso.hom_inv_id φ),
      congrArg Hom.hom₁ (IsIso.inv_hom_id φ)⟩⟩,
    ⟨⟨(inv φ).hom₂, congrArg Hom.hom₂ (IsIso.hom_inv_id φ),
      congrArg Hom.hom₂ (IsIso.inv_hom_id φ)⟩⟩,
    ⟨⟨(inv φ).hom₃, congrArg Hom.hom₃ (IsIso.hom_inv_id φ),
      congrArg Hom.hom₃ (IsIso.inv_hom_id φ)⟩⟩⟩, fun ⟨_, _, _⟩ ↦ ?_⟩
  let e := isoMk (asIso φ.hom₁) (asIso φ.hom₂) (asIso φ.hom₃) φ.comm₁₂ φ.comm₂₃ φ.isExtMorphism
  have he : e.hom = φ := by ext <;> rfl
  rw [← he]; infer_instance
end ETriangle
end ETriangles

section SplitTriangles
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (S : ExtriangulatedStructure.{w} C)

/-- The split sequence `A ⟶ A ⊞ B ⟶ B` realizes `0 ∈ E(B, A)`. -/
theorem split_realizes (A B : C) :
    S.Realizes (0 : (S.E.obj (Opposite.op B)).obj A) ⟨A ⊞ B, biprod.inl, biprod.snd⟩ :=
  S.isAdditiveRealization.map_zero B A
theorem split_isConflation (A B : C) :
    S.IsConflation (biprod.inl : A ⟶ A ⊞ B) biprod.snd := (S.split_realizes A B).isConflation
theorem isInflation_biprod_inl (A B : C) :
    S.IsInflation (biprod.inl : A ⟶ A ⊞ B) := (S.split_isConflation A B).isInflation
theorem isDeflation_biprod_snd (A B : C) :
    S.IsDeflation (biprod.snd : A ⊞ B ⟶ B) := (S.split_isConflation A B).isDeflation
/-- The swapped split sequence `A ⟶ B ⊞ A ⟶ B` realizes `0 ∈ E(B, A)`. -/
theorem split_swap_realizes (A B : C) :
    S.Realizes (0 : (S.E.obj (Opposite.op B)).obj A) ⟨B ⊞ A, biprod.inr, biprod.fst⟩ :=
  S.realizes_of_rel (S.split_realizes A B) ⟨biprod.braiding A B, by ext <;> simp, by ext <;> simp⟩
theorem split_swap_isConflation (A B : C) :
    S.IsConflation (biprod.inr : A ⟶ B ⊞ A) biprod.fst := (S.split_swap_realizes A B).isConflation
theorem isInflation_biprod_inr (A B : C) :
    S.IsInflation (biprod.inr : A ⟶ B ⊞ A) := (S.split_swap_isConflation A B).isInflation
theorem isDeflation_biprod_fst (A B : C) :
    S.IsDeflation (biprod.fst : B ⊞ A ⟶ B) := (S.split_swap_isConflation A B).isDeflation
/-- The identity sequence `A ⟶ A ⟶ 0` realizes `0 ∈ E(0, A)`. -/
theorem id_zero_realizes (A : C) :
    S.Realizes (0 : (S.E.obj (Opposite.op (0 : C))).obj A) ⟨A, 𝟙 A, 0⟩ :=
  S.realizes_of_rel (S.split_realizes A 0)
    ⟨(isoBiprodZero (isZero_zero C)).symm, by simp, (isZero_zero C).eq_of_tgt _ _⟩
theorem id_zero_isConflation (A : C) :
    S.IsConflation (𝟙 A) (0 : A ⟶ (0 : C)) := (S.id_zero_realizes A).isConflation
theorem isInflation_id (A : C) : S.IsInflation (𝟙 A) := (S.id_zero_isConflation A).isInflation
/-- The identity sequence `0 ⟶ C₀ ⟶ C₀` realizes `0 ∈ E(C₀, 0)`. -/
theorem zero_id_realizes (C₀ : C) :
    S.Realizes (0 : (S.E.obj (Opposite.op C₀)).obj 0) ⟨C₀, 0, 𝟙 C₀⟩ :=
  S.realizes_of_rel (S.split_realizes 0 C₀)
    ⟨(isoZeroBiprod (isZero_zero C)).symm, (isZero_zero C).eq_of_src _ _, by simp⟩
theorem zero_id_isConflation (C₀ : C) :
    S.IsConflation (0 : (0 : C) ⟶ C₀) (𝟙 C₀) := (S.zero_id_realizes C₀).isConflation
theorem isDeflation_id (C₀ : C) : S.IsDeflation (𝟙 C₀) := (S.zero_id_isConflation C₀).isDeflation
end SplitTriangles
end ExtriangulatedStructure

namespace ShortComplex.Splitting
/-- Any split short complex `K` realizes `0 ∈ E(K.X₃, K.X₁)`. -/
theorem realizes_zero {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] {K : ShortComplex C} (hK : K.Splitting)
    (S : ExtriangulatedStructure.{w} C) :
    S.Realizes (0 : (S.E.obj (Opposite.op K.X₃)).obj K.X₁) ⟨K.X₂, K.f, K.g⟩ := by
  refine S.realizes_of_rel (S.split_realizes K.X₁ K.X₃) ⟨hK.isoBinaryBiproduct.symm, ?_, ?_⟩
  · dsimp; simp [ShortComplex.Splitting.isoBinaryBiproduct_inv]
  · dsimp; apply biprod.hom_ext' <;> simp [ShortComplex.Splitting.isoBinaryBiproduct_inv, hK.s_g]
theorem isConflation {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] {K : ShortComplex C} (hK : K.Splitting)
    (S : ExtriangulatedStructure.{w} C) : S.IsConflation K.f K.g :=
  (hK.realizes_zero S).isConflation
theorem isInflation_f {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] {K : ShortComplex C} (hK : K.Splitting)
    (S : ExtriangulatedStructure.{w} C) : S.IsInflation K.f :=
  (hK.isConflation S).isInflation
theorem isDeflation_g {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] {K : ShortComplex C} (hK : K.Splitting)
    (S : ExtriangulatedStructure.{w} C) : S.IsDeflation K.g :=
  (hK.isConflation S).isDeflation
end ShortComplex.Splitting

namespace ExtriangulatedStructure

section IsoInvariance
private lemma isIso_of_end_sq_zero {C : Type u} [Category.{v} C] [Preadditive C]
    {B : C} (f : B ⟶ B) (he : (𝟙 B - f) ≫ (𝟙 B - f) = 0) : IsIso f := by
  let e : B ⟶ B := 𝟙 B - f
  have hf : f = 𝟙 B - e := by simp [e]
  refine ⟨⟨𝟙 B + e, ?_, ?_⟩⟩
  · rw [hf, Preadditive.sub_comp, Preadditive.comp_add, Preadditive.comp_add,
      Category.id_comp, Category.comp_id, Category.id_comp, show e ≫ e = 0 from he]; abel
  · rw [hf, Preadditive.comp_sub, Preadditive.add_comp, Preadditive.add_comp,
      Category.id_comp, Category.comp_id, Category.id_comp, show e ≫ e = 0 from he]; abel
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (S : ExtriangulatedStructure.{w} C)
/-- Automatic zero composition for any sequence realizing an $\mathbb{E}$-extension. -/
theorem comp_eq_zero_of_realizes {C₀ A : C} {δ : (S.E.obj (Opposite.op C₀)).obj A}
    {T : ThreeTermSeq C A C₀} (hT : S.Realizes δ T) : T.hom₁ ≫ T.hom₂ = 0 := by
  obtain ⟨c, -, hc⟩ := S.realizes_et3 (S.id_zero_realizes A) hT (a := 𝟙 A) (b := T.hom₁) (by simp)
  simpa using hc.symm
private lemma isIso_mid_of_morphism_outer_iso {C₀ A C' A' : C}
    {δ : (S.E.obj (Opposite.op C₀)).obj A} {δ' : (S.E.obj (Opposite.op C')).obj A'}
    {T : ThreeTermSeq C A C₀} {T' : ThreeTermSeq C A' C'}
    (hT : S.Realizes δ T) (hT' : S.Realizes δ' T')
    (e₁ : A ≅ A') (e₃ : C₀ ≅ C') (hδ : S.IsExtMorphism δ δ' e₁.hom e₃.hom)
    {b : T.mid ⟶ T'.mid} (hb₁ : T.hom₁ ≫ b = e₁.hom ≫ T'.hom₁)
    (hb₂ : b ≫ T'.hom₂ = T.hom₂ ≫ e₃.hom) : IsIso b := by
  obtain ⟨b', hb'₁, hb'₂⟩ := S.realizes_lift (ETriangle.inv_isExtMorphism hδ) hT' hT
  have sq_zero : ∀ {X Y : C} {U : ThreeTermSeq C X Y} {δU},
      S.Realizes δU U → ∀ g : U.mid ⟶ U.mid, U.hom₁ ≫ g = 0 → g ≫ U.hom₂ = 0 → g ≫ g = 0 := by
    intro X Y U δU hU g hx hy
    obtain ⟨v, -, hv⟩ := S.realizes_et3 hU (S.zero_id_realizes U.mid)
      (a := (0 : X ⟶ 0)) (b := g) (by simpa using hx)
    obtain ⟨u, -, hu⟩ := S.realizes_et3Op (S.id_zero_realizes U.mid) hU
      (b := g) (c := (0 : 0 ⟶ Y)) (by simpa using hy)
    have hu' : g = u ≫ U.hom₁ := by simpa using hu
    have hv' : g = U.hom₂ ≫ v := by simpa using hv.symm
    calc g ≫ g = (u ≫ U.hom₁) ≫ g := by rw [hu']
      _ = (u ≫ U.hom₁) ≫ (U.hom₂ ≫ v) := by rw [hv']
      _ = u ≫ (U.hom₁ ≫ U.hom₂) ≫ v := by simp only [Category.assoc]
      _ = 0 := by rw [S.comp_eq_zero_of_realizes hU, zero_comp, comp_zero]
  have hb'b : IsIso (b ≫ b') := isIso_of_end_sq_zero (b ≫ b') <| sq_zero hT _
    (by rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hb₁, Category.assoc, hb'₁,
      IsIso.hom_inv_id_assoc, sub_self])
    (by rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hb'₂, ← Category.assoc b, hb₂,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id, sub_self])
  have hbb' : IsIso (b' ≫ b) := isIso_of_end_sq_zero (b' ≫ b) <| sq_zero hT' _
    (by rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hb'₁, Category.assoc, hb₁,
      IsIso.inv_hom_id_assoc, sub_self])
    (by rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hb₂, ← Category.assoc b', hb'₂,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id, sub_self])
  let g := b' ≫ inv (b ≫ b')
  have hrg : b ≫ g = 𝟙 T.mid := by rw [← Category.assoc, IsIso.hom_inv_id]
  have hl : (inv (b' ≫ b) ≫ b') ≫ b = 𝟙 T'.mid := by rw [Category.assoc, IsIso.inv_hom_id]
  have hlg : g ≫ b = 𝟙 T'.mid := by
    have heq : inv (b' ≫ b) ≫ b' = g := by
      calc inv (b' ≫ b) ≫ b' = (inv (b' ≫ b) ≫ b') ≫ (b ≫ g) := by rw [hrg, Category.comp_id]
        _ = ((inv (b' ≫ b) ≫ b') ≫ b) ≫ g := by simp only [Category.assoc]
        _ = g := by rw [hl, Category.id_comp]
    rwa [← heq]
  exact ⟨⟨g, hrg, hlg⟩⟩
/-- Isomorphism invariance of `Realizes` under arbitrary object isomorphisms `(e₁, e₂, e₃)`. -/
theorem realizes_of_iso {C₀ A C' A' : C}
    {δ : (S.E.obj (Opposite.op C₀)).obj A} {δ' : (S.E.obj (Opposite.op C')).obj A'}
    {T : ThreeTermSeq C A C₀} {T' : ThreeTermSeq C A' C'}
    (e₁ : A ≅ A') (e₂ : T.mid ≅ T'.mid) (e₃ : C₀ ≅ C')
    (h₁₂ : T.hom₁ ≫ e₂.hom = e₁.hom ≫ T'.hom₁) (h₂₃ : e₂.hom ≫ T'.hom₂ = T.hom₂ ≫ e₃.hom)
    (hδ : S.IsExtMorphism δ δ' e₁.hom e₃.hom) (hT : S.Realizes δ T) : S.Realizes δ' T' := by
  obtain ⟨T'', hT''⟩ := S.exists_realizes δ'
  obtain ⟨b, hb₁, hb₂⟩ := S.realizes_lift hδ hT hT''
  have hb_iso : IsIso b := S.isIso_mid_of_morphism_outer_iso hT hT'' e₁ e₃ hδ hb₁ hb₂
  refine S.realizes_of_rel hT'' ⟨(asIso b).symm.trans e₂, ?_, ?_⟩
  · dsimp; rw [← cancel_epi e₁.hom, ← Category.assoc, ← hb₁, Category.assoc, ← Category.assoc b,
      IsIso.hom_inv_id, Category.id_comp, h₁₂]
  · dsimp; calc (inv b ≫ e₂.hom) ≫ T'.hom₂ = inv b ≫ (e₂.hom ≫ T'.hom₂) := Category.assoc _ _ _
      _ = inv b ≫ (T.hom₂ ≫ e₃.hom) := by rw [h₂₃]
      _ = inv b ≫ (b ≫ T''.hom₂) := by rw [hb₂]
      _ = T''.hom₂ := by rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
/-- Isomorphism invariance of `IsConflation` under isomorphisms `(e₁, e₂, e₃)`. -/
theorem isConflation_of_iso {A B C₀ A' B' C' : C} {f : A ⟶ B} {g : B ⟶ C₀}
    {f' : A' ⟶ B'} {g' : B' ⟶ C'} (e₁ : A ≅ A') (e₂ : B ≅ B') (e₃ : C₀ ≅ C')
    (h₁₂ : f ≫ e₂.hom = e₁.hom ≫ f') (h₂₃ : e₂.hom ≫ g' = g ≫ e₃.hom)
    (h : S.IsConflation f g) : S.IsConflation f' g' := by
  obtain ⟨δ, hδ⟩ := h
  refine ⟨S.pushforward e₁.hom (S.pullback e₃.inv δ), S.realizes_of_iso e₁ e₂ e₃ h₁₂ h₂₃ ?_ hδ⟩
  simp only [isExtMorphism_iff, extPushforward_extPullback, ← extPullback_comp, e₃.hom_inv_id,
    extPullback_id]
theorem isInflation_comp_iso {A B B' : C} {f : A ⟶ B} (hf : S.IsInflation f) (e : B ≅ B') :
    S.IsInflation (f ≫ e.hom) := by
  obtain ⟨C₀, g, hfg⟩ := hf
  exact ⟨C₀, e.inv ≫ g, S.isConflation_of_iso (Iso.refl A) e (Iso.refl C₀) (by simp) (by simp) hfg⟩
theorem isInflation_iso_comp {A' A B : C} (e : A' ≅ A) {f : A ⟶ B} (hf : S.IsInflation f) :
    S.IsInflation (e.hom ≫ f) := by
  obtain ⟨C₀, g, hfg⟩ := hf
  exact ⟨C₀, g, S.isConflation_of_iso e.symm (Iso.refl B) (Iso.refl C₀) (by simp) (by simp) hfg⟩
theorem isDeflation_comp_iso {B C₀ C' : C} {g : B ⟶ C₀} (hg : S.IsDeflation g) (e : C₀ ≅ C') :
    S.IsDeflation (g ≫ e.hom) := by
  obtain ⟨A, f, hfg⟩ := hg
  exact ⟨A, f, S.isConflation_of_iso (Iso.refl A) (Iso.refl B) e (by simp) (by simp) hfg⟩
theorem isDeflation_iso_comp {B' B C₀ : C} (e : B' ≅ B) {g : B ⟶ C₀} (hg : S.IsDeflation g) :
    S.IsDeflation (e.hom ≫ g) := by
  obtain ⟨A, f, hfg⟩ := hg
  exact ⟨A, f ≫ e.inv, S.isConflation_of_iso (Iso.refl A) e.symm (Iso.refl C₀)
    (by simp) (by simp) hfg⟩
end IsoInvariance

section RLinearity
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
/-- `S` is `R`-linear if `(r • 𝟙 C₀)^* δ = (r • 𝟙 A)_* δ` for all `r : R`, `A, C₀ : C`, `δ`. -/
def IsLinear (R : Type*) [CommRing R] [Linear R C] (S : ExtriangulatedStructure.{w} C) : Prop :=
  ∀ (r : R) (A C₀ : C) (δ : (S.E.obj (Opposite.op C₀)).obj A),
    S.pullback (r • 𝟙 C₀) δ = S.pushforward (r • 𝟙 A) δ
lemma isLinear_iff (R : Type*) [CommRing R] [Linear R C] (S : ExtriangulatedStructure.{w} C) :
    IsLinear R S ↔ ∀ (r : R) (A C₀ : C) (δ : (S.E.obj (Opposite.op C₀)).obj A),
      S.pullback (r • 𝟙 C₀) δ = S.pushforward (r • 𝟙 A) δ := Iff.rfl
/-- Every extriangulated structure is automatically `ℤ`-linear. -/
theorem isLinear_int (S : ExtriangulatedStructure.{w} C) : IsLinear ℤ S := fun _ _ _ _ ↦ by simp
/-- The `R`-module structure on `(S.E.obj (Opposite.op C₀)).obj A` induced by `R`-linearity. -/
@[implicit_reducible]
def moduleOfIsLinear (R : Type*) [CommRing R] [Linear R C]
    (S : ExtriangulatedStructure.{w} C) (_hR : IsLinear R S) {C₀ A : C} :
    Module R ((S.E.obj (Opposite.op C₀)).obj A) where
  smul r δ := S.pushforward (r • 𝟙 A) δ
  one_smul δ := by change S.pushforward ((1 : R) • 𝟙 A) δ = δ; rw [one_smul, extPushforward_id]
  mul_smul r s δ := by
    change S.pushforward ((r * s) • 𝟙 A) δ = S.pushforward (r • 𝟙 A) (S.pushforward (s • 𝟙 A) δ)
    rw [show (r * s) • 𝟙 A = (s • 𝟙 A) ≫ (r • 𝟙 A) by
      rw [Linear.smul_comp, Category.id_comp, smul_smul, mul_comm], extPushforward_comp]
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  add_smul r s δ := by
    change S.pushforward ((r + s) • 𝟙 A) δ = S.pushforward (r • 𝟙 A) δ + S.pushforward (s • 𝟙 A) δ
    rw [add_smul, extPushforward_add]
  zero_smul δ := by
    change S.pushforward ((0 : R) • 𝟙 A) δ = 0; rw [zero_smul, extPushforward_zero]
lemma moduleOfIsLinear_smul (R : Type*) [CommRing R] [Linear R C]
    (S : ExtriangulatedStructure.{w} C) (hR : IsLinear R S) {C₀ A : C}
    (r : R) (δ : (S.E.obj (Opposite.op C₀)).obj A) :
    @SMul.smul R _ (moduleOfIsLinear R S hR).toSMul r δ = S.pushforward (r • 𝟙 A) δ := rfl
lemma moduleOfIsLinear_smul_eq_pullback (R : Type*) [CommRing R] [Linear R C]
    (S : ExtriangulatedStructure.{w} C) (hR : IsLinear R S) {C₀ A : C}
    (r : R) (δ : (S.E.obj (Opposite.op C₀)).obj A) :
    @SMul.smul R _ (moduleOfIsLinear R S hR).toSMul r δ = S.pullback (r • 𝟙 C₀) δ :=
  (hR r A C₀ δ).symm
theorem pushforward_smul_hom (R : Type*) [CommRing R] [Linear R C]
    (S : ExtriangulatedStructure.{w} C) {C₀ A A' : C}
    (r : R) (a : A ⟶ A') (δ : (S.E.obj (Opposite.op C₀)).obj A) :
    S.pushforward (r • a) δ = S.pushforward (r • 𝟙 A') (S.pushforward a δ) := by
  rw [show r • a = a ≫ (r • 𝟙 A') by simp, extPushforward_comp]
theorem pullback_smul_hom (R : Type*) [CommRing R] [Linear R C]
    (S : ExtriangulatedStructure.{w} C) (hR : IsLinear R S) {C₀ C' A : C}
    (r : R) (c : C' ⟶ C₀) (δ : (S.E.obj (Opposite.op C₀)).obj A) :
    S.pullback (r • c) δ = S.pushforward (r • 𝟙 A) (S.pullback c δ) := by
  rw [show r • c = c ≫ (r • 𝟙 C₀) by simp, extPullback_comp, hR, extPullback_extPushforward]
end RLinearity

section OppositeDuality
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

lemma map_biprod_op (S : ExtriangulatedStructure.{w} C) {C₁ A₁ C₂ A₂ : Cᵒᵖ}
    (δ₁ : ((opExt S.E).obj (Opposite.op C₁)).obj A₁)
    (δ₂ : ((opExt S.E).obj (Opposite.op C₂)).obj A₂) :
    (S.realization (C₀ := (A₁ ⊞ A₂).unop) (A := (C₁ ⊞ C₂).unop)
      (CategoryTheory.biprodExt (opExt S.E) δ₁ δ₂)).op =
    (S.realization (C₀ := A₁.unop) (A := C₁.unop) δ₁).op.biprod
      (S.realization (C₀ := A₂.unop) (A := C₂.unop) δ₂).op := by
  cases C₁ with | op C₁ => cases A₁ with | op A₁ =>
  cases C₂ with | op C₂ => cases A₂ with | op A₂ =>
  let eC : Opposite.unop (Opposite.op C₁ ⊞ Opposite.op C₂) ≅ C₁ ⊞ C₂ :=
    (biprod.opIso C₁ C₂).unop
  let eA : Opposite.unop (Opposite.op A₁ ⊞ Opposite.op A₂) ≅ A₁ ⊞ A₂ :=
    (biprod.opIso A₁ A₂).unop
  obtain ⟨T₁, hT₁⟩ := S.exists_realizes (C₀ := A₁) (A := C₁) δ₁
  obtain ⟨T₂, hT₂⟩ := S.exists_realizes (C₀ := A₂) (A := C₂) δ₂
  obtain ⟨T, hT⟩ := S.exists_realizes (C₀ := (Opposite.op A₁ ⊞ Opposite.op A₂).unop)
    (A := (Opposite.op C₁ ⊞ Opposite.op C₂).unop) (CategoryTheory.biprodExt (opExt S.E) δ₁ δ₂)
  have hC1 : eC.hom ≫ biprod.fst = (biprod.inl : Opposite.op C₁ ⟶ _).unop :=
    eC.eq_inv_comp.mp (congrArg Quiver.Hom.unop (biprod.inl_opIso_inv C₁ C₂)).symm
  have hC2 : eC.hom ≫ biprod.snd = (biprod.inr : Opposite.op C₂ ⟶ _).unop :=
    eC.eq_inv_comp.mp (congrArg Quiver.Hom.unop (biprod.inr_opIso_inv C₁ C₂)).symm
  have hA1 : biprod.inl ≫ eA.inv = (biprod.fst : _ ⟶ Opposite.op A₁).unop :=
    eA.comp_inv_eq.mpr (congrArg Quiver.Hom.unop (biprod.opIso_hom_fst A₁ A₂)).symm
  have hA2 : biprod.inr ≫ eA.inv = (biprod.snd : _ ⟶ Opposite.op A₂).unop :=
    eA.comp_inv_eq.mpr (congrArg Quiver.Hom.unop (biprod.opIso_hom_snd A₁ A₂)).symm
  have h1 : S.pushforward eC.hom (S.pullback eA.inv (CategoryTheory.biprodExt (opExt S.E) δ₁ δ₂)) =
      S.biprodExt (C₁ := A₁) (A₁ := C₁) (C₂ := A₂) (A₂ := C₂) δ₁ δ₂ := by
    rw [eq_biprodExt_iff S.E]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [extPullback_extPushforward, ← extPushforward_comp, hC1, ← extPullback_comp, hA1]
      exact extPullback_inl_extPushforward_fst_biprodExt (opExt S.E) δ₁ δ₂
    · rw [extPullback_extPushforward, ← extPushforward_comp, hC1, ← extPullback_comp, hA2]
      exact extPullback_inl_extPushforward_snd_biprodExt (opExt S.E) δ₁ δ₂
    · rw [extPullback_extPushforward, ← extPushforward_comp, hC2, ← extPullback_comp, hA1]
      exact extPullback_inr_extPushforward_fst_biprodExt (opExt S.E) δ₁ δ₂
    · rw [extPullback_extPushforward, ← extPushforward_comp, hC2, ← extPullback_comp, hA2]
      exact extPullback_inr_extPushforward_snd_biprodExt (opExt S.E) δ₁ δ₂
  have h2 := congrArg (fun x ↦ S.pushforward eC.inv (S.pullback eA.hom x)) h1
  rw [extPullback_extPushforward, ← extPushforward_comp, eC.hom_inv_id, extPushforward_id,
    ← extPullback_comp, eA.hom_inv_id, extPullback_id] at h2
  have hT_bip : S.Realizes (S.biprodExt δ₁ δ₂) (T₁.biprod T₂) := S.realizes_biprod hT₁ hT₂
  have hm : S.IsExtMorphism (CategoryTheory.biprodExt (opExt S.E) δ₁ δ₂)
      (S.biprodExt δ₁ δ₂) eC.hom eA.hom := by
    simp only [isExtMorphism_iff]
    change extPushforward S.E eC.hom (CategoryTheory.biprodExt (opExt S.E) δ₁ δ₂) =
      extPullback S.E eA.hom (S.biprodExt δ₁ δ₂)
    rw [h2, ← extPushforward_comp, eC.inv_hom_id, extPushforward_id]
  obtain ⟨b, hb₁, hb₂⟩ := S.realizes_lift hm hT hT_bip
  have hb_iso : IsIso b := S.isIso_mid_of_morphism_outer_iso hT hT_bip eC eA hm hb₁ hb₂
  dsimp [ThreeTermSeq.biprod] at b hb₁ hb₂ hb_iso
  have hrel_op : T.op.Rel (T₁.op.biprod T₂.op) := by
    refine ⟨(asIso b).op.symm.trans (biprod.opIso T₁.mid T₂.mid), ?_, ?_⟩
    · dsimp [ThreeTermSeq.op, ThreeTermSeq.biprod]
      have hb2' := congrArg Quiver.Hom.op (congrArg (fun φ ↦ inv b ≫ φ ≫ eA.inv) hb₂.symm)
      simp only [Category.assoc, IsIso.inv_hom_id_assoc, eA.hom_inv_id, Category.comp_id] at hb2'
      change T.hom₂.op ≫ (inv b).op ≫ (biprod.opIso T₁.mid T₂.mid).hom =
        biprod.map T₁.hom₂.op T₂.hom₂.op
      rw [← Category.assoc, ← op_comp, hb2', op_comp, Category.assoc]
      change (biprod.opIso A₁ A₂).inv ≫ (biprod.map T₁.hom₂ T₂.hom₂).op ≫
          (biprod.opIso T₁.mid T₂.mid).hom = biprod.map T₁.hom₂.op T₂.hom₂.op
      apply biprod.hom_ext <;> apply biprod.hom_ext'
      · simp [biprod.opIso_hom_fst, biprod.inl_opIso_inv_assoc]; simp [← op_comp]
      · simp [biprod.opIso_hom_fst, biprod.inr_opIso_inv_assoc]; simp [← op_comp]
      · simp [biprod.opIso_hom_snd, biprod.inl_opIso_inv_assoc]; simp [← op_comp]
      · simp [biprod.opIso_hom_snd, biprod.inr_opIso_inv_assoc]; simp [← op_comp]
    · dsimp [ThreeTermSeq.op, ThreeTermSeq.biprod]
      have hb1' : T.hom₁ = eC.hom ≫ biprod.map T₁.hom₁ T₂.hom₁ ≫ inv b := by
        rw [← Category.assoc, ← hb₁, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      have hb1op := congrArg Quiver.Hom.op hb1'
      rw [op_comp, op_comp, Category.assoc] at hb1op
      change ((inv b).op ≫ (biprod.opIso T₁.mid T₂.mid).hom) ≫
          biprod.map T₁.hom₁.op T₂.hom₁.op = T.hom₁.op
      rw [hb1op, Category.assoc]
      congr 1
      change (biprod.opIso T₁.mid T₂.mid).hom ≫ biprod.map T₁.hom₁.op T₂.hom₁.op =
        (biprod.map T₁.hom₁ T₂.hom₁).op ≫ (biprod.opIso C₁ C₂).hom
      apply biprod.hom_ext <;> simp [biprod.opIso_hom_fst, biprod.opIso_hom_snd, ← op_comp]
  rw [hT, hT₁, hT₂, ThreeTermSeqClass.op_mk, ThreeTermSeqClass.op_mk, ThreeTermSeqClass.op_mk,
    ThreeTermSeqClass.biprod_mk, ThreeTermSeqClass.mk_eq_mk_iff]
  exact hrel_op

/-- The opposite extriangulated structure `S.op` on `Cᵒᵖ`. -/
def op (S : ExtriangulatedStructure.{w} C) : ExtriangulatedStructure.{w} Cᵒᵖ where
  E := opExt S.E; additive_E := inferInstance; additive_obj := inferInstance
  realization {A C₀} δ := (S.realization (C₀ := C₀.unop) (A := A.unop) δ).op
  isAdditiveRealization :=
    { isRealization := IsRealization.op S.isAdditiveRealization.isRealization
      map_zero := fun A C₀ ↦ by
        change (S.realization (0 : (S.E.obj C₀).obj A.unop)).op = ThreeTermSeqClass.split C₀ A
        rw [S.isAdditiveRealization.map_zero C₀.unop A.unop, ThreeTermSeqClass.op_split]
      map_biprod := fun δ₁ δ₂ ↦ map_biprod_op S δ₁ δ₂ }
  et3 {A C₀ A' C' δ δ' T T'} hT hT' a b hab := by
    have hTu : S.Realizes (C₀ := C₀.unop) (A := A.unop) δ T.unop := by
      simpa [Realizes] using congrArg ThreeTermSeqClass.unop hT
    have hT'u : S.Realizes (C₀ := C'.unop) (A := A'.unop) δ' T'.unop := by
      simpa [Realizes] using congrArg ThreeTermSeqClass.unop hT'
    obtain ⟨c, hc, hcb⟩ := S.realizes_et3Op hT'u hTu (congrArg Quiver.Hom.unop hab)
    exact ⟨c.op, by simp only [isExtMorphism_iff] at hc ⊢; exact hc.symm,
      Quiver.Hom.unop_inj (by simpa using hcb.symm)⟩
  et3Op {A C₀ A' C' δ δ' T T'} hT hT' b c hbc := by
    have hTu : S.Realizes (C₀ := C₀.unop) (A := A.unop) δ T.unop := by
      simpa [Realizes] using congrArg ThreeTermSeqClass.unop hT
    have hT'u : S.Realizes (C₀ := C'.unop) (A := A'.unop) δ' T'.unop := by
      simpa [Realizes] using congrArg ThreeTermSeqClass.unop hT'
    obtain ⟨a, ha, hab⟩ := S.realizes_et3 hT'u hTu (congrArg Quiver.Hom.unop hbc)
    exact ⟨a.op, by simp only [isExtMorphism_iff] at ha ⊢; exact ha.symm,
      Quiver.Hom.unop_inj (by simpa using hab.symm)⟩
  et4 {A B C₀ D F f f' g g' δ δ'} h₁ h₂ := by
    have h₁u : S.Realizes (C₀ := A.unop) (A := D.unop) δ ⟨B.unop, f'.unop, f.unop⟩ := by
      simpa [Realizes, ThreeTermSeq.unop] using congrArg ThreeTermSeqClass.unop h₁
    have h₂u : S.Realizes (C₀ := B.unop) (A := F.unop) δ' ⟨C₀.unop, g'.unop, g.unop⟩ := by
      simpa [Realizes, ThreeTermSeq.unop] using congrArg ThreeTermSeqClass.unop h₂
    obtain ⟨E₀, h, d, e, δ'', hδ'', h1, h2, hde, h3, h4⟩ := S.et4Op h₁u h₂u
    refine ⟨Opposite.op E₀, h.op, e.op, d.op, δ'', ?_,
      Quiver.Hom.unop_inj h1, Quiver.Hom.unop_inj h2, ?_, h3, h4⟩
    · change (S.realization (C₀ := A.unop) (A := E₀) δ'').op = _
      rw [hδ'', ThreeTermSeqClass.op_mk]; rfl
    · change (S.realization (C₀ := D.unop) (A := F.unop) (extPullback S.E f'.unop δ')).op = _
      rw [hde, ThreeTermSeqClass.op_mk]; rfl
  et4Op {A B C₀ D F f f' g g' δ δ'} h₁ h₂ := by
    have h₁u : S.Realizes (C₀ := D.unop) (A := A.unop) δ ⟨B.unop, f'.unop, f.unop⟩ := by
      simpa [Realizes, ThreeTermSeq.unop] using congrArg ThreeTermSeqClass.unop h₁
    have h₂u : S.Realizes (C₀ := F.unop) (A := B.unop) δ' ⟨C₀.unop, g'.unop, g.unop⟩ := by
      simpa [Realizes, ThreeTermSeq.unop] using congrArg ThreeTermSeqClass.unop h₂
    obtain ⟨E₀, h', d, e, δ'', hδ'', h1, h2, hde, h3, h4⟩ := S.et4 h₁u h₂u
    refine ⟨Opposite.op E₀, h'.op, e.op, d.op, δ'', ?_,
      Quiver.Hom.unop_inj h1, Quiver.Hom.unop_inj h2, ?_, h3, h4⟩
    · change (S.realization (C₀ := E₀) (A := A.unop) δ'').op = _
      rw [hδ'', ThreeTermSeqClass.op_mk]; rfl
    · change (S.realization (C₀ := F.unop) (A := D.unop) (extPushforward S.E f.unop δ')).op = _
      rw [hde, ThreeTermSeqClass.op_mk]; rfl

theorem op_pushforward (S : ExtriangulatedStructure.{w} C) {A C₀ C' : Cᵒᵖ} (c : C₀ ⟶ C')
    (δ : ((S.op).E.obj (Opposite.op A)).obj C₀) :
    S.op.pushforward c δ = extPullback S.E c.unop δ := rfl
theorem op_pullback (S : ExtriangulatedStructure.{w} C) {A A' C₀ : Cᵒᵖ} (a : A' ⟶ A)
    (δ : ((S.op).E.obj (Opposite.op A)).obj C₀) :
    S.op.pullback a δ = extPushforward S.E a.unop δ := rfl
theorem op_isExtMorphism_iff (S : ExtriangulatedStructure.{w} C) {A C₀ A' C' : Cᵒᵖ}
    (δ : ((S.op).E.obj (Opposite.op A)).obj C₀) (δ' : ((S.op).E.obj (Opposite.op A')).obj C')
    (c : C₀ ⟶ C') (a : A ⟶ A') :
    S.op.IsExtMorphism δ δ' c a ↔
      extPushforward S.E a.unop δ' = extPullback S.E c.unop δ := by
  change extPushforward (opExt S.E) c δ = extPullback (opExt S.E) a δ' ↔ _; exact eq_comm
@[simp] theorem op_realizes_iff (S : ExtriangulatedStructure.{w} C) {A C₀ : Cᵒᵖ}
    (δ : ((S.op).E.obj (Opposite.op A)).obj C₀) (T : ThreeTermSeq Cᵒᵖ C₀ A) :
    S.op.Realizes δ T ↔ S.Realizes (C₀ := C₀.unop) (A := A.unop) δ T.unop := by
  constructor
  · intro h; simpa [Realizes, op] using congrArg ThreeTermSeqClass.unop h
  · intro h; simpa [Realizes, op] using congrArg ThreeTermSeqClass.op h
theorem op_realizes_op_iff (S : ExtriangulatedStructure.{w} C) {C₀ A : C}
    (δ : (S.E.obj (Opposite.op C₀)).obj A) (T : ThreeTermSeq C A C₀) :
    S.op.Realizes (C₀ := Opposite.op A) (A := Opposite.op C₀) δ T.op ↔ S.Realizes δ T := by
  have h := op_realizes_iff S (A := Opposite.op A) (C₀ := Opposite.op C₀) δ T.op
  simpa only [ThreeTermSeq.unop_op] using h
@[simp] theorem op_isConflation_iff (S : ExtriangulatedStructure.{w} C) {A B C₀ : Cᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ C₀) : S.op.IsConflation f g ↔ S.IsConflation g.unop f.unop := by
  simp only [isConflation_iff, op_realizes_iff]; rfl
theorem op_isConflation_op_iff (S : ExtriangulatedStructure.{w} C) {A B C₀ : C}
    (f : A ⟶ B) (g : B ⟶ C₀) : S.op.IsConflation g.op f.op ↔ S.IsConflation f g := by simp
@[simp] theorem op_isInflation_iff (S : ExtriangulatedStructure.{w} C) {A B : Cᵒᵖ} (f : A ⟶ B) :
    S.op.IsInflation f ↔ S.IsDeflation f.unop :=
  ⟨fun ⟨C₀, g, h⟩ ↦ ⟨C₀.unop, g.unop, (op_isConflation_iff S f g).mp h⟩,
   fun ⟨C₀, g, h⟩ ↦ ⟨Opposite.op C₀, g.op, (op_isConflation_iff S f g.op).mpr h⟩⟩
@[simp] theorem op_isDeflation_iff (S : ExtriangulatedStructure.{w} C) {B C₀ : Cᵒᵖ} (g : B ⟶ C₀) :
    S.op.IsDeflation g ↔ S.IsInflation g.unop :=
  ⟨fun ⟨A, f, h⟩ ↦ ⟨A.unop, f.unop, (op_isConflation_iff S f g).mp h⟩,
   fun ⟨A, f, h⟩ ↦ ⟨Opposite.op A, f.op, (op_isConflation_iff S f.op g).mpr h⟩⟩
theorem op_op_realizes_iff (S : ExtriangulatedStructure.{w} C) {C₀ A : C}
    (δ : (S.E.obj (Opposite.op C₀)).obj A) (T : ThreeTermSeq C A C₀) :
    S.op.op.Realizes (C₀ := Opposite.op (Opposite.op C₀)) (A := Opposite.op (Opposite.op A))
      δ T.op.op ↔ S.Realizes δ T := by
  have h1 := op_realizes_iff S.op (A := Opposite.op (Opposite.op C₀))
    (C₀ := Opposite.op (Opposite.op A)) δ T.op.op
  rw [ThreeTermSeq.unop_op] at h1; exact h1.trans (op_realizes_op_iff S δ T)
theorem op_op_isConflation_iff (S : ExtriangulatedStructure.{w} C) {A B C₀ : C}
    (f : A ⟶ B) (g : B ⟶ C₀) : S.op.op.IsConflation f.op.op g.op.op ↔ S.IsConflation f g := by
  simp
theorem op_op_isInflation_iff (S : ExtriangulatedStructure.{w} C) {A B : C} (f : A ⟶ B) :
    S.op.op.IsInflation f.op.op ↔ S.IsInflation f := by simp
theorem op_op_isDeflation_iff (S : ExtriangulatedStructure.{w} C) {B C₀ : C} (g : B ⟶ C₀) :
    S.op.op.IsDeflation g.op.op ↔ S.IsDeflation g := by simp
theorem isLinear_op_iff (R : Type*) [CommRing R] [Linear R C]
    (S : ExtriangulatedStructure.{w} C) : IsLinear R S.op ↔ IsLinear R S :=
  ⟨fun h r A C₀ δ ↦ (h r (Opposite.op C₀) (Opposite.op A) δ).symm,
   fun h r A C₀ δ ↦ (h r C₀.unop A.unop δ).symm⟩
end OppositeDuality

section SplitExtriangulatedStructure
private lemma split_rel_iff {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasBinaryBiproducts C] {A C₀ : C} (T : ThreeTermSeq C A C₀) :
    ThreeTermSeqClass.split A C₀ = ThreeTermSeqClass.mk T ↔
      ∃ b : T.mid ≅ A ⊞ C₀, T.hom₁ ≫ b.hom = biprod.inl ∧ b.hom ≫ biprod.snd = T.hom₂ := by
  rw [ThreeTermSeqClass.split_def, eq_comm, ThreeTermSeqClass.mk_eq_mk_iff]; rfl

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- The **split extriangulated structure** on `C`, with `E = 0` and split realization. -/
noncomputable def split : ExtriangulatedStructure.{w} C where
  E :=
    { obj := fun _ ↦ { obj := fun _ ↦ AddCommGrpCat.of PUnit.{w + 1}, map := fun _ ↦ 0 }
      map := fun _ ↦ { app := fun _ ↦ 0 } }
  additive_E := { map_add := by intros; ext }
  additive_obj := fun _ ↦ { map_add := by intros; ext }
  realization {C₀ A} _ := ThreeTermSeqClass.split A C₀
  isAdditiveRealization :=
    { isRealization := by
        intro C₀ A C' A' δ δ' a c _ T T' hT hT'
        obtain ⟨b₁, h₁₁, h₁₂⟩ := (split_rel_iff T).mp hT
        obtain ⟨b₂, h₂₁, h₂₂⟩ := (split_rel_iff T').mp hT'
        refine ⟨b₁.hom ≫ biprod.map a c ≫ b₂.inv, ?_, ?_⟩
        · rw [← Category.assoc, h₁₁, ← Category.assoc, biprod.inl_map, Category.assoc, ← h₂₁,
            Category.assoc, Iso.hom_inv_id, Category.comp_id]
        · rw [Category.assoc, Category.assoc, ← h₂₂, ← Category.assoc b₂.inv, b₂.inv_hom_id,
            Category.id_comp, biprod.map_snd, ← Category.assoc, h₁₂]
      map_zero := fun _ _ ↦ rfl
      map_biprod := fun _ _ ↦ (ThreeTermSeqClass.split_biprod _ _ _ _).symm }
  et3 {C₀ A C' A' δ δ' T T'} hT hT' a b hab := by
    obtain ⟨b₁, h₁₁, h₁₂⟩ := (split_rel_iff T).mp hT
    obtain ⟨b₂, h₂₁, h₂₂⟩ := (split_rel_iff T').mp hT'
    refine ⟨biprod.inr ≫ b₁.inv ≫ b ≫ b₂.hom ≫ biprod.snd, rfl, ?_⟩
    have hT₁ : biprod.inl ≫ b₁.inv = T.hom₁ := by
      rw [← h₁₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hT'₁ : T'.hom₁ = biprod.inl ≫ b₂.inv := by
      rw [← h₂₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hinv : b₁.inv ≫ b ≫ T'.hom₂ =
        biprod.snd ≫ biprod.inr ≫ b₁.inv ≫ b ≫ b₂.hom ≫ biprod.snd := by
      apply biprod.hom_ext'
      · calc biprod.inl ≫ b₁.inv ≫ b ≫ T'.hom₂
            = (T.hom₁ ≫ b) ≫ T'.hom₂ := by rw [← Category.assoc, hT₁, Category.assoc]
          _ = a ≫ T'.hom₁ ≫ T'.hom₂ := by rw [hab, Category.assoc]
          _ = 0 := by
              rw [hT'₁, Category.assoc, ← h₂₂, ← Category.assoc b₂.inv, b₂.inv_hom_id,
                Category.id_comp, biprod.inl_snd, comp_zero]
          _ = biprod.inl ≫ biprod.snd ≫ biprod.inr ≫ b₁.inv ≫ b ≫ b₂.hom ≫ biprod.snd := by
              rw [biprod.inl_snd_assoc, zero_comp]
      · simp [h₂₂]
    calc T.hom₂ ≫ biprod.inr ≫ b₁.inv ≫ b ≫ b₂.hom ≫ biprod.snd
        = b₁.hom ≫ biprod.snd ≫ biprod.inr ≫ b₁.inv ≫ b ≫ b₂.hom ≫ biprod.snd := by
            rw [← h₁₂, Category.assoc]
      _ = b₁.hom ≫ b₁.inv ≫ b ≫ T'.hom₂ := by rw [← hinv]
      _ = b ≫ T'.hom₂ := by rw [← Category.assoc, b₁.hom_inv_id, Category.id_comp]
  et3Op {C₀ A C' A' δ δ' T T'} hT hT' b c hbc := by
    obtain ⟨b₁, h₁₁, h₁₂⟩ := (split_rel_iff T).mp hT
    obtain ⟨b₂, h₂₁, h₂₂⟩ := (split_rel_iff T').mp hT'
    refine ⟨biprod.inl ≫ b₁.inv ≫ b ≫ b₂.hom ≫ biprod.fst, rfl, ?_⟩
    have hT₁ : biprod.inl ≫ b₁.inv = T.hom₁ := by
      rw [← h₁₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hT₁₂ : T.hom₁ ≫ T.hom₂ = 0 := by
      rw [← hT₁, Category.assoc, ← h₁₂, ← Category.assoc b₁.inv, b₁.inv_hom_id, Category.id_comp,
        biprod.inl_snd]
    have hinv : T.hom₁ ≫ b ≫ b₂.hom =
        (biprod.inl ≫ b₁.inv ≫ b ≫ b₂.hom ≫ biprod.fst) ≫ biprod.inl := by
      apply biprod.hom_ext
      · calc (T.hom₁ ≫ b ≫ b₂.hom) ≫ biprod.fst
            = biprod.inl ≫ b₁.inv ≫ b ≫ b₂.hom ≫ biprod.fst := by
              rw [← hT₁, Category.assoc, Category.assoc, Category.assoc]
          _ = ((biprod.inl ≫ b₁.inv ≫ b ≫ b₂.hom ≫ biprod.fst) ≫ biprod.inl) ≫ biprod.fst := by
              rw [Category.assoc, biprod.inl_fst, Category.comp_id]
      · calc (T.hom₁ ≫ b ≫ b₂.hom) ≫ biprod.snd
            = T.hom₁ ≫ b ≫ (b₂.hom ≫ biprod.snd) := by simp only [Category.assoc]
          _ = T.hom₁ ≫ b ≫ T'.hom₂ := by rw [h₂₂]
          _ = 0 := by rw [hbc, ← Category.assoc, hT₁₂, zero_comp]
          _ = ((biprod.inl ≫ b₁.inv ≫ b ≫ b₂.hom ≫ biprod.fst) ≫ biprod.inl) ≫ biprod.snd := by
              rw [Category.assoc, biprod.inl_snd, comp_zero]
    have hT'₁ : biprod.inl ≫ b₂.inv = T'.hom₁ := by
      rw [← h₂₁, Category.assoc, b₂.hom_inv_id, Category.comp_id]
    calc T.hom₁ ≫ b = (T.hom₁ ≫ b ≫ b₂.hom) ≫ b₂.inv := by
          rw [Category.assoc, Category.assoc, b₂.hom_inv_id, Category.comp_id]
      _ = ((biprod.inl ≫ b₁.inv ≫ b ≫ b₂.hom ≫ biprod.fst) ≫ biprod.inl) ≫ b₂.inv := by rw [hinv]
      _ = (biprod.inl ≫ b₁.inv ≫ b ≫ b₂.hom ≫ biprod.fst) ≫ T'.hom₁ := by
          rw [Category.assoc, hT'₁]
  et4 {A B C₀ D F f f' g g' δ δ'} h₁ h₂ := by
    obtain ⟨b₁, h₁₁, h₁₂⟩ := (split_rel_iff ⟨B, f, f'⟩).mp h₁
    obtain ⟨b₂, h₂₁, h₂₂⟩ := (split_rel_iff ⟨C₀, g, g'⟩).mp h₂
    dsimp at b₁ h₁₁ h₁₂ b₂ h₂₁ h₂₂
    let φ : C₀ ≅ A ⊞ (D ⊞ F) :=
      b₂.trans ((biprod.mapIso b₁ (Iso.refl F)).trans (biprod.associator A D F))
    refine ⟨D ⊞ F, φ.hom ≫ biprod.snd, biprod.inl, biprod.snd, PUnit.unit, ?_, ?_, ?_,
      rfl, rfl, rfl⟩
    · rw [ThreeTermSeqClass.split_def, ThreeTermSeqClass.mk_eq_mk_iff]
      refine ⟨φ.symm, ?_, by simp⟩
      have hg : biprod.inl ≫ b₂.inv = g := by
        rw [← h₂₁, Category.assoc, b₂.hom_inv_id, Category.comp_id]
      have hf : biprod.inl ≫ b₁.inv = f := by
        rw [← h₁₁, Category.assoc, b₁.hom_inv_id, Category.comp_id]
      dsimp [φ]
      have ha : biprod.inl ≫ (biprod.associator A D F).inv = biprod.inl ≫ biprod.inl := by
        ext <;> simp
      rw [← Category.assoc, ← Category.assoc, ha, Category.assoc biprod.inl, biprod.mapIso_inv,
        biprod.inl_map, ← Category.assoc, hf, Category.assoc, hg]
    · dsimp [φ]; rw [← Category.assoc g, ← Category.assoc g, h₂₁]
      apply biprod.hom_ext <;> simp [← h₁₂]
    · simp [φ, h₂₂]
  et4Op {A B C₀ D F f f' g g' δ δ'} h₁ h₂ := by
    obtain ⟨b₁, h₁₁, h₁₂⟩ := (split_rel_iff ⟨B, f, f'⟩).mp h₁
    obtain ⟨b₂, h₂₁, h₂₂⟩ := (split_rel_iff ⟨C₀, g, g'⟩).mp h₂
    dsimp at b₁ h₁₁ h₁₂ b₂ h₂₁ h₂₂
    let ψ : C₀ ≅ (F ⊞ D) ⊞ A :=
      b₂.trans ((biprod.mapIso (Iso.refl F) b₁).trans (biprod.associator F D A).symm)
    refine ⟨F ⊞ D, biprod.inl ≫ ψ.inv, biprod.inl, biprod.snd, PUnit.unit, ?_, ?_, ?_,
      rfl, rfl, rfl⟩
    · rw [ThreeTermSeqClass.split_def, ThreeTermSeqClass.mk_eq_mk_iff]
      refine ⟨ψ.symm, by simp, ?_⟩
      dsimp [ψ]; rw [biprod.mapIso_inv, Iso.refl_inv]
      apply biprod.hom_ext' <;> simp [← h₁₂, ← h₂₂]
    · have hf : biprod.inl ≫ b₁.inv = f := by
        rw [← h₁₁, Category.assoc, b₁.hom_inv_id, Category.comp_id]
      have ha : biprod.inl ≫ (biprod.associator F D A).hom =
          (biprod.map (𝟙 F) biprod.inl : F ⊞ D ⟶ F ⊞ (D ⊞ A)) := by
        apply biprod.hom_ext' <;> ext <;> simp
      have hmap : biprod.map (𝟙 F) (biprod.inl ≫ b₁.inv) =
          biprod.map (𝟙 F) biprod.inl ≫ biprod.map (𝟙 F) b₁.inv := by
        apply biprod.hom_ext' <;> simp
      dsimp [ψ]; rw [biprod.mapIso_inv, Iso.refl_inv]
      calc biprod.snd ≫ f = biprod.map (𝟙 F) f ≫ biprod.snd := by simp
        _ = biprod.map (𝟙 F) f ≫ (b₂.inv ≫ b₂.hom) ≫ biprod.snd := by
            rw [b₂.inv_hom_id, Category.id_comp]
        _ = biprod.map (𝟙 F) f ≫ b₂.inv ≫ g' := by rw [Category.assoc, h₂₂]
        _ = (biprod.map (𝟙 F) (biprod.inl ≫ b₁.inv) ≫ b₂.inv) ≫ g' := by
            rw [hf, Category.assoc]
        _ = ((biprod.inl ≫ (biprod.associator F D A).hom) ≫
              biprod.map (𝟙 F) b₁.inv ≫ b₂.inv) ≫ g' := by
            rw [ha, hmap]; simp only [Category.assoc]
        _ = _ := by simp only [Category.assoc]
    · have hg : biprod.inl ≫ b₂.inv = g := by
        rw [← h₂₁, Category.assoc, b₂.hom_inv_id, Category.comp_id]
      dsimp [ψ]; rw [biprod.mapIso_inv, Iso.refl_inv]
      have ha : (biprod.inl ≫ biprod.inl) ≫ (biprod.associator F D A).hom = biprod.inl := by
        ext <;> simp
      simp only [← Category.assoc, ha, biprod.inl_map, Category.id_comp, hg]

variable {C}
@[simp] theorem split_realizes_iff {C₀ A : C}
    (δ : ((split.{w} C).E.obj (Opposite.op C₀)).obj A) (T : ThreeTermSeq C A C₀) :
    (split.{w} C).Realizes δ T ↔ T.Rel (ThreeTermSeq.split A C₀) := by
  rw [realizes_iff]; change ThreeTermSeqClass.split A C₀ = ThreeTermSeqClass.mk T ↔ _
  rw [ThreeTermSeqClass.split_def, eq_comm, ThreeTermSeqClass.mk_eq_mk_iff]

theorem split_isConflation_iff {A B C₀ : C} (f : A ⟶ B) (g : B ⟶ C₀) :
    (split.{w} C).IsConflation f g ↔
      ∃ h : f ≫ g = 0, Nonempty (ShortComplex.mk f g h).Splitting := by
  refine ⟨?_, fun ⟨_, ⟨s⟩⟩ ↦ s.isConflation (split.{w} C)⟩
  rintro ⟨δ, hδ⟩; obtain ⟨b, hb₁, hb₂⟩ := (split_rel_iff ⟨B, f, g⟩).mp hδ; dsimp at b hb₁ hb₂
  have hf : f = biprod.inl ≫ b.inv := by rw [← hb₁, Category.assoc, b.hom_inv_id, Category.comp_id]
  have hfg : f ≫ g = 0 := by rw [hf, Category.assoc, ← hb₂]; simp
  refine ⟨hfg, ⟨⟨b.hom ≫ biprod.fst, biprod.inr ≫ b.inv, by simp [reassoc_of% hb₁],
    by simp [← hb₂], ?_⟩⟩⟩
  have ht := congrArg (fun φ ↦ b.hom ≫ φ ≫ b.inv) (biprod.total (X := A) (Y := C₀))
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc] at ht
  rw [← hf, ← Category.assoc b.hom biprod.snd, hb₂, Category.id_comp, b.hom_inv_id,
    ← Category.assoc b.hom biprod.fst] at ht
  exact ht
theorem split_isInflation_iff {A B : C} (f : A ⟶ B) :
    (split.{w} C).IsInflation f ↔ ∃ (C₀ : C) (e : B ≅ A ⊞ C₀), f ≫ e.hom = biprod.inl := by
  refine ⟨fun ⟨C₀, g, hfg⟩ ↦ ?_, fun ⟨C₀, e, he⟩ ↦ ?_⟩
  · obtain ⟨hfg0, ⟨s⟩⟩ := (split_isConflation_iff f g).mp hfg
    exact ⟨C₀, s.isoBinaryBiproduct, by apply biprod.hom_ext <;> simp [s.f_r, hfg0]⟩
  · have hf : f = biprod.inl ≫ e.inv := by rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
    rw [hf]
    exact (split.{w} C).isInflation_comp_iso ((split.{w} C).isInflation_biprod_inl A C₀) e.symm
theorem split_isDeflation_iff {B C₀ : C} (g : B ⟶ C₀) :
    (split.{w} C).IsDeflation g ↔ ∃ (A : C) (e : B ≅ A ⊞ C₀), e.inv ≫ g = biprod.snd := by
  refine ⟨fun ⟨A, f, hfg⟩ ↦ ?_, fun ⟨A, e, he⟩ ↦ ?_⟩
  · obtain ⟨hfg0, ⟨s⟩⟩ := (split_isConflation_iff f g).mp hfg
    exact ⟨A, s.isoBinaryBiproduct, by apply biprod.hom_ext' <;> simp [s.s_g, hfg0]⟩
  · have hg : g = e.hom ≫ biprod.snd := by
      rw [← he, ← Category.assoc, e.hom_inv_id, Category.id_comp]
    rw [hg]; exact (split.{w} C).isDeflation_iso_comp e ((split.{w} C).isDeflation_biprod_snd A C₀)
theorem split_isSplitMono_of_isInflation {A B : C} {f : A ⟶ B}
    (hf : (split.{w} C).IsInflation f) : IsSplitMono f := by
  obtain ⟨C₀, e, he⟩ := (split_isInflation_iff f).mp hf
  exact ⟨⟨e.hom ≫ biprod.fst, by rw [← Category.assoc, he, biprod.inl_fst]⟩⟩
theorem split_isSplitEpi_of_isDeflation {B C₀ : C} {g : B ⟶ C₀}
    (hg : (split.{w} C).IsDeflation g) : IsSplitEpi g := by
  obtain ⟨A, e, he⟩ := (split_isDeflation_iff g).mp hg
  exact ⟨⟨biprod.inr ≫ e.inv, by rw [Category.assoc, he, biprod.inr_snd]⟩⟩
theorem split_isLinear (R : Type*) [CommRing R] [Linear R C] :
    IsLinear R (split.{w} C) := fun _ _ _ _ ↦ rfl
end SplitExtriangulatedStructure

section Witnesses
private noncomputable def twoIdIntGrp : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ :=
  (2 : ℤ) • 𝟙 (AddCommGrpCat.of ℤ)
private lemma mono_twoIdIntGrp : Mono twoIdIntGrp := by
  refine ⟨fun {X} u v h ↦ AddCommGrpCat.ext fun x ↦ ?_⟩
  have hx := congrArg (fun φ : X ⟶ AddCommGrpCat.of ℤ ↦ φ x) h
  dsimp [twoIdIntGrp] at hx; change 2 * u x = 2 * v x at hx
  exact Int.eq_of_mul_eq_mul_left (by decide) hx
private lemma not_isSplitMono_twoIdIntGrp : ¬ IsSplitMono twoIdIntGrp := by
  rintro ⟨⟨r, hr⟩⟩
  have h1 := congrArg (fun φ : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ ↦ φ 1) hr
  dsimp [twoIdIntGrp] at h1; change r.hom ((2 : ℤ) • (1 : ℤ)) = 1 at h1
  rw [map_zsmul] at h1; change 2 * r.hom 1 = 1 at h1; lia
private noncomputable def modTwoProj : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod 2) :=
  AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))
private lemma epi_modTwoProj : Epi modTwoProj := by
  refine ⟨fun {X} u v h ↦ AddCommGrpCat.ext fun z ↦ ?_⟩
  obtain ⟨n, rfl⟩ := @ZMod.intCast_surjective 2 z
  simpa [modTwoProj] using congrArg (fun φ : AddCommGrpCat.of ℤ ⟶ X ↦ φ n) h
private lemma not_isSplitEpi_modTwoProj : ¬ IsSplitEpi modTwoProj := by
  rintro ⟨⟨s, hs⟩⟩
  have h1 := congrArg (fun φ : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 2) ↦ φ 1) hs
  have h2 : (2 : ℤ) • s 1 = 0 := by
    change (2 : ℤ) • s.hom 1 = 0
    rw [← map_zsmul s.hom 2 1, show (2 : ℤ) • (1 : ZMod 2) = 0 by decide, map_zero]
  have hs1 : s 1 = 0 := by change 2 * s 1 = 0 at h2; lia
  dsimp [modTwoProj] at h1; simp [hs1] at h1
/-- Non-vacuity witness for split inflations on a nontrivial object in `AddCommGrpCat.{0}`. -/
theorem exists_split_isInflation_nontrivial :
    ∃ (A B : AddCommGrpCat.{0}) (_ : Nontrivial A) (f : A ⟶ B),
      f ≠ 0 ∧ (ExtriangulatedStructure.split.{0} AddCommGrpCat.{0}).IsInflation f := by
  let Z := AddCommGrpCat.of ℤ
  refine ⟨Z, Z ⊞ Z, inferInstance, biprod.inl, ?_,
    (ExtriangulatedStructure.split.{0} AddCommGrpCat.{0}).isInflation_biprod_inl Z Z⟩
  intro hz; have h1 := congrArg (fun φ : Z ⟶ Z ⊞ Z ↦ (φ ≫ biprod.fst) 1) hz; simp [Z] at h1
/-- Witness separating monomorphisms from split inflations in `AddCommGrpCat.{0}`. -/
theorem exists_mono_not_split_isInflation_nontrivial :
    ∃ (A B : AddCommGrpCat.{0}) (_ : Nontrivial A) (f : A ⟶ B),
      Mono f ∧ ¬ (ExtriangulatedStructure.split.{0} AddCommGrpCat.{0}).IsInflation f :=
  ⟨AddCommGrpCat.of ℤ, AddCommGrpCat.of ℤ, inferInstance, twoIdIntGrp, mono_twoIdIntGrp,
    fun h ↦ not_isSplitMono_twoIdIntGrp
      (ExtriangulatedStructure.split_isSplitMono_of_isInflation h)⟩
/-- Non-vacuity witness for split deflations on a nontrivial object in `AddCommGrpCat.{0}`. -/
theorem exists_split_isDeflation_nontrivial :
    ∃ (B C₀ : AddCommGrpCat.{0}) (_ : Nontrivial C₀) (g : B ⟶ C₀),
      g ≠ 0 ∧ (ExtriangulatedStructure.split.{0} AddCommGrpCat.{0}).IsDeflation g := by
  let Z := AddCommGrpCat.of ℤ
  refine ⟨Z ⊞ Z, Z, inferInstance, biprod.snd, ?_,
    (ExtriangulatedStructure.split.{0} AddCommGrpCat.{0}).isDeflation_biprod_snd Z Z⟩
  intro hz; have h1 := congrArg (fun φ : Z ⊞ Z ⟶ Z ↦ (biprod.inr ≫ φ) 1) hz; simp [Z] at h1
/-- Witness separating epimorphisms from split deflations in `AddCommGrpCat.{0}`. -/
theorem exists_epi_not_split_isDeflation_nontrivial :
    ∃ (B C₀ : AddCommGrpCat.{0}) (_ : Nontrivial C₀) (g : B ⟶ C₀),
      Epi g ∧ ¬ (ExtriangulatedStructure.split.{0} AddCommGrpCat.{0}).IsDeflation g :=
  ⟨AddCommGrpCat.of ℤ, AddCommGrpCat.of (ZMod 2), inferInstance, modTwoProj, epi_modTwoProj,
    fun h ↦ not_isSplitEpi_modTwoProj
      (ExtriangulatedStructure.split_isSplitEpi_of_isDeflation h)⟩
end Witnesses
end ExtriangulatedStructure
end CategoryTheory
