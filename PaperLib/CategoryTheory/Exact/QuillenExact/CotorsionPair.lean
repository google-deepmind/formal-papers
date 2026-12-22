module

public import PaperLib.CategoryTheory.Abelian.CotorsionPair
public import PaperLib.CategoryTheory.Localization.ObjectProperty.WeakTorsionPair
public import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian.Basic
public import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian.Derived
public import TauCeti.CategoryTheory.Exact.YonedaExt.LongExact

import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Intrinsic `Ext¹`-Orthogonality, Weak Cotorsion Pairs, and Complete Cotorsion Pairs

Intrinsic `Ext¹`-orthogonality, orthogonal classes, weak cotorsion pairs, and complete (Salce)
cotorsion pairs in an arbitrary Quillen exact category `(C, E)` using `TauCeti.ExactStructure.Ext1`
(no ambient abelian category or enough projectives/injectives required), `ObjectProperty.addClosure`
invariance, canonical projective/injective cotorsion pairs under `E.EnoughProjectives` /
`E.EnoughInjectives`, and the unconditional equivalence with
`CategoryTheory.Abelian.IsCotorsionPair` and `CategoryTheory.Abelian.IsCompleteCotorsionPair` on
abelian categories equipped with `[HasExt C]`.

## Main declarations

In `PaperLib.CategoryTheory.Exact.ExactStructure`:

- `IsExtOneOrthogonal`, `isExtOneOrthogonal_iff_forall_eq_zero`,
  `isExtOneOrthogonal_iff_forall_isSplitMono`, `isExtOneOrthogonal_iff_forall_isSplitEpi`,
  `isExtOneOrthogonal_iff_forall_nonempty_splitting`, `isExtOneOrthogonal_of_retract_left`,
  `isExtOneOrthogonal_of_retract_right`, `isExtOneOrthogonal_biprod_left`,
  `isExtOneOrthogonal_biprod_right`, `isExtOneOrthogonal_biproduct_left`,
  `isExtOneOrthogonal_biproduct_right`, `isExtOneOrthogonal_of_isZero_left`,
  `isExtOneOrthogonal_of_isZero_right`.
- `Ext1.toExt_surjective_abelian`, `Ext1.abelianEquivGeneral`, `abelian_isExtOneOrthogonal_iff`.
- `rightExtOneOrthogonal`, `leftExtOneOrthogonal`,
  `gc_rightExtOneOrthogonal_leftExtOneOrthogonal`,
  `le_leftExtOneOrthogonal_iff_le_rightExtOneOrthogonal`,
  `rightExtOneOrthogonal_leftExtOneOrthogonal_rightExtOneOrthogonal`,
  `leftExtOneOrthogonal_rightExtOneOrthogonal_leftExtOneOrthogonal`,
  `isExtensionClosed_rightExtOneOrthogonal`, `isExtensionClosed_leftExtOneOrthogonal`,
  `rightExtOneOrthogonal_addClosure`, `leftExtOneOrthogonal_addClosure`,
  `isExtOneOrthogonal_addClosure_iff`.
- `IsWeakCotorsionPair`, `HasSpecialPrecover`, `HasSpecialPreenvelope`, `IsCotorsionPair`,
  `weakCotorsionPairs`, `cotorsionPairs`, `IsCotorsionPair.isWeakCotorsionPair`,
  `cotorsionPairs_subset_weakCotorsionPairs`, `isCotorsionPair_iff_isWeakCotorsionPair`,
  `isCotorsionPair_isProjective_top`, `isCotorsionPair_top_isInjective`.
- `abelian_hasSpecialPrecover_iff`, `abelian_hasSpecialPreenvelope_iff`,
  `abelian_rightExtOneOrthogonal_eq`, `abelian_leftExtOneOrthogonal_eq`,
  `abelian_isWeakCotorsionPair_iff`, `abelian_isCotorsionPair_iff`.
- `isCotorsionPair_isProjective_top_ab`, `isCotorsionPair_top_isInjective_ab`,
  `not_isWeakCotorsionPair_top_top_ab`, `not_isCotorsionPair_top_top_ab`.
-/

public section

namespace PaperLib.CategoryTheory.Exact.ExactStructure

open _root_.CategoryTheory _root_.CategoryTheory.Limits ZeroObject TauCeti TauCeti.ExactStructure
open PaperLib.CategoryTheory.ObjectProperty
  (addClosure le_addClosure addClosure_iff addClosure_le_iff)

universe w v u

section ExtOneOrthogonal
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Objects `X, Y : C` are **`Ext¹`-orthogonal** relative to `E` (`Ext¹_E(X, Y) = 0`) if
`E.Ext1 X Y` is a subsingleton (every `E`-conflation `0 ⟶ Y ⟶ M ⟶ X ⟶ 0` splits). -/
@[expose] def IsExtOneOrthogonal (E : ExactStructure C) (X Y : C) : Prop :=
  Subsingleton (E.Ext1 X Y)

lemma isExtOneOrthogonal_def (E : ExactStructure C) (X Y : C) :
    IsExtOneOrthogonal E X Y = Subsingleton (E.Ext1 X Y) := rfl

@[grind =] lemma isExtOneOrthogonal_iff (E : ExactStructure C) (X Y : C) :
    IsExtOneOrthogonal E X Y ↔ Subsingleton (E.Ext1 X Y) := Iff.rfl

/-- `IsExtOneOrthogonal E X Y` holds iff every Yoneda extension class in `E.Ext1 X Y` vanishes. -/
theorem isExtOneOrthogonal_iff_forall_eq_zero (E : ExactStructure C) {X Y : C} :
    IsExtOneOrthogonal E X Y ↔ ∀ ξ : E.Ext1 X Y, ξ = 0 :=
  ⟨fun h ξ ↦ @Subsingleton.elim _ h ξ 0, fun h ↦ subsingleton_of_forall_eq 0 h⟩

/-- Every `E`-conflation `Y ⟶ M ⟶ X` has split monomorphic inflation iff `Ext¹_E(X, Y) = 0`. -/
theorem isExtOneOrthogonal_iff_forall_isSplitMono (E : ExactStructure C) {X Y : C} :
    IsExtOneOrthogonal E X Y ↔
      ∀ S : ShortComplex C, E.Conflation S → S.X₁ = Y → S.X₃ = X → IsSplitMono S.f := by
  rw [isExtOneOrthogonal_iff_forall_eq_zero]
  refine ⟨fun h S hS h₁ h₃ ↦ ?_, fun h ξ ↦ ?_⟩
  · subst h₁; subst h₃
    exact (Ext1.mk_eq_zero_iff_isSplitMono ⟨S.X₂, S.f, S.g, S.zero, hS⟩).mp (h _)
  · induction ξ using Ext1.induction with
    | h e => exact (Ext1.mk_eq_zero_iff_isSplitMono e).mpr (h e.shortComplex e.conflation rfl rfl)

/-- Every `E`-conflation `Y ⟶ M ⟶ X` has split epimorphic deflation iff `Ext¹_E(X, Y) = 0`. -/
theorem isExtOneOrthogonal_iff_forall_isSplitEpi (E : ExactStructure C) {X Y : C} :
    IsExtOneOrthogonal E X Y ↔
      ∀ S : ShortComplex C, E.Conflation S → S.X₁ = Y → S.X₃ = X → IsSplitEpi S.g := by
  rw [isExtOneOrthogonal_iff_forall_eq_zero]
  refine ⟨fun h S hS h₁ h₃ ↦ ?_, fun h ξ ↦ ?_⟩
  · subst h₁; subst h₃
    exact (Ext1.mk_eq_zero_iff_isSplitEpi ⟨S.X₂, S.f, S.g, S.zero, hS⟩).mp (h _)
  · induction ξ using Ext1.induction with
    | h e => exact (Ext1.mk_eq_zero_iff_isSplitEpi e).mpr (h e.shortComplex e.conflation rfl rfl)

/-- Every `E`-conflation `Y ⟶ M ⟶ X` admits a splitting iff `Ext¹_E(X, Y) = 0`. -/
theorem isExtOneOrthogonal_iff_forall_nonempty_splitting (E : ExactStructure C) {X Y : C} :
    IsExtOneOrthogonal E X Y ↔
      ∀ S : ShortComplex C, E.Conflation S → S.X₁ = Y → S.X₃ = X → Nonempty S.Splitting := by
  rw [isExtOneOrthogonal_iff_forall_isSplitEpi]
  refine ⟨fun h S hS h₁ h₃ ↦ ?_, fun h S hS h₁ h₃ ↦ (h S hS h₁ h₃).some.isSplitEpi_g⟩
  have := h S hS h₁ h₃
  exact ⟨(E.isKernelCokernelPair S hS).splittingOfSection (section_ S.g) (IsSplitEpi.id S.g)⟩

/-- `Ext¹`-orthogonality implies splitting of the inflation of any `E`-conflation. -/
theorem IsExtOneOrthogonal.isSplitMono_f {E : ExactStructure C} {S : ShortComplex C}
    (hS : E.Conflation S) (h : IsExtOneOrthogonal E S.X₃ S.X₁) : IsSplitMono S.f :=
  (isExtOneOrthogonal_iff_forall_isSplitMono E).mp h S hS rfl rfl

/-- `Ext¹`-orthogonality implies split-epimorphy of the deflation of any `E`-conflation. -/
theorem IsExtOneOrthogonal.isSplitEpi_g {E : ExactStructure C} {S : ShortComplex C}
    (hS : E.Conflation S) (h : IsExtOneOrthogonal E S.X₃ S.X₁) : IsSplitEpi S.g :=
  (isExtOneOrthogonal_iff_forall_isSplitEpi E).mp h S hS rfl rfl

/-- `Ext¹`-orthogonality yields a section of `S.g` for any `E`-conflation `S`. -/
theorem IsExtOneOrthogonal.exists_section {E : ExactStructure C} {S : ShortComplex C}
    (hS : E.Conflation S) (h : IsExtOneOrthogonal E S.X₃ S.X₁) :
    ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ :=
  have := h.isSplitEpi_g hS; ⟨section_ S.g, IsSplitEpi.id S.g⟩

/-- `Ext¹`-orthogonality yields a retraction of `S.f` for any `E`-conflation `S`. -/
theorem IsExtOneOrthogonal.exists_retraction {E : ExactStructure C} {S : ShortComplex C}
    (hS : E.Conflation S) (h : IsExtOneOrthogonal E S.X₃ S.X₁) :
    ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁ :=
  have := h.isSplitMono_f hS; ⟨retraction S.f, IsSplitMono.id S.f⟩

/-- `Ext¹`-orthogonality is stable under retracts in the contravariant (first) argument. -/
theorem isExtOneOrthogonal_of_retract_left (E : ExactStructure C) {X X' Y : C}
    (r : Retract X X') (h : IsExtOneOrthogonal E X' Y) : IsExtOneOrthogonal E X Y := by
  rw [isExtOneOrthogonal_iff_forall_eq_zero] at h ⊢; intro ξ
  calc ξ = ξ.pullback (𝟙 X) := (Ext1.pullback_id ξ).symm
    _ = ξ.pullback (r.i ≫ r.r) := by rw [r.retract]
    _ = (ξ.pullback r.r).pullback r.i := (Ext1.pullback_pullback ξ r.r r.i).symm
    _ = (0 : E.Ext1 X' Y).pullback r.i := by rw [h (ξ.pullback r.r)]
    _ = 0 := Ext1.zero_pullback r.i

/-- `Ext¹`-orthogonality is stable under retracts in the covariant (second) argument. -/
theorem isExtOneOrthogonal_of_retract_right (E : ExactStructure C) {X Y Y' : C}
    (r : Retract Y Y') (h : IsExtOneOrthogonal E X Y') : IsExtOneOrthogonal E X Y := by
  rw [isExtOneOrthogonal_iff_forall_eq_zero] at h ⊢; intro ξ
  calc ξ = ξ.pushout (𝟙 Y) := (Ext1.pushout_id ξ).symm
    _ = ξ.pushout (r.i ≫ r.r) := by rw [r.retract]
    _ = (ξ.pushout r.i).pushout r.r := (Ext1.pushout_pushout ξ r.i r.r).symm
    _ = (0 : E.Ext1 X Y').pushout r.r := by rw [h (ξ.pushout r.i)]
    _ = 0 := Ext1.zero_pushout r.r

/-- `Ext¹`-orthogonality is invariant under isomorphisms in the first argument. -/
theorem isExtOneOrthogonal_of_iso_left (E : ExactStructure C) {X X' Y : C} (e : X ≅ X') :
    IsExtOneOrthogonal E X Y ↔ IsExtOneOrthogonal E X' Y :=
  ⟨isExtOneOrthogonal_of_retract_left E e.symm.retract,
   isExtOneOrthogonal_of_retract_left E e.retract⟩

/-- `Ext¹`-orthogonality is invariant under isomorphisms in the second argument. -/
theorem isExtOneOrthogonal_of_iso_right (E : ExactStructure C) {X Y Y' : C} (e : Y ≅ Y') :
    IsExtOneOrthogonal E X Y ↔ IsExtOneOrthogonal E X Y' :=
  ⟨isExtOneOrthogonal_of_retract_right E e.symm.retract,
   isExtOneOrthogonal_of_retract_right E e.retract⟩

/-- Zero objects are `Ext¹`-orthogonal on the left to every object. -/
theorem isExtOneOrthogonal_of_isZero_left (E : ExactStructure C) {X Y : C} (hX : IsZero X) :
    IsExtOneOrthogonal E X Y := by
  rw [isExtOneOrthogonal_iff_forall_eq_zero]; intro ξ
  calc ξ = ξ.pullback (𝟙 X) := (Ext1.pullback_id ξ).symm
    _ = ξ.pullback (0 : X ⟶ X) := by rw [hX.eq_of_src (𝟙 X) 0]
    _ = 0 := Ext1.pullback_zero ξ

/-- Zero objects are `Ext¹`-orthogonal on the right to every object. -/
theorem isExtOneOrthogonal_of_isZero_right (E : ExactStructure C) {X Y : C} (hY : IsZero Y) :
    IsExtOneOrthogonal E X Y := by
  rw [isExtOneOrthogonal_iff_forall_eq_zero]; intro ξ
  calc ξ = ξ.pushout (𝟙 Y) := (Ext1.pushout_id ξ).symm
    _ = ξ.pushout (0 : Y ⟶ Y) := by rw [hY.eq_of_tgt (𝟙 Y) 0]
    _ = 0 := Ext1.pushout_zero ξ

/-- Extension closure of `Ext¹`-orthogonality in the first argument along any `E`-conflation. -/
theorem isExtOneOrthogonal_X₂_left (E : ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) {W : C}
    (h₁ : IsExtOneOrthogonal E S.X₁ W) (h₃ : IsExtOneOrthogonal E S.X₃ W) :
    IsExtOneOrthogonal E S.X₂ W := by
  rw [isExtOneOrthogonal_iff_forall_eq_zero] at h₁ h₃ ⊢; intro ξ
  let e : E.Extension S.X₃ S.X₁ := ⟨S.X₂, S.f, S.g, S.zero, hS⟩
  obtain ⟨η, rfl⟩ := (Ext1.pullback_f_eq_zero_iff e ξ).mp (h₁ (ξ.pullback e.f))
  rw [h₃ η, Ext1.zero_pullback]

/-- Extension closure of `Ext¹`-orthogonality in the second argument along any `E`-conflation. -/
theorem isExtOneOrthogonal_X₂_right (E : ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) {W : C}
    (h₁ : IsExtOneOrthogonal E W S.X₁) (h₃ : IsExtOneOrthogonal E W S.X₃) :
    IsExtOneOrthogonal E W S.X₂ := by
  rw [isExtOneOrthogonal_iff_forall_eq_zero] at h₁ h₃ ⊢; intro ξ
  let e : E.Extension S.X₃ S.X₁ := ⟨S.X₂, S.f, S.g, S.zero, hS⟩
  obtain ⟨η, rfl⟩ := (Ext1.pushout_g_eq_zero_iff e ξ).mp (h₃ (ξ.pushout e.g))
  rw [h₁ η, Ext1.zero_pushout]

/-- Binary biproduct decomposition of `Ext¹`-orthogonality in the first argument. -/
@[simp] theorem isExtOneOrthogonal_biprod_left (E : ExactStructure C) {X₁ X₂ Y : C} :
    IsExtOneOrthogonal E (X₁ ⊞ X₂) Y ↔
      IsExtOneOrthogonal E X₁ Y ∧ IsExtOneOrthogonal E X₂ Y :=
  ⟨fun h ↦ ⟨isExtOneOrthogonal_of_retract_left E ⟨biprod.inl, biprod.fst, by simp⟩ h,
      isExtOneOrthogonal_of_retract_left E ⟨biprod.inr, biprod.snd, by simp⟩ h⟩,
   fun ⟨h₁, h₂⟩ ↦ isExtOneOrthogonal_X₂_left E (E.conflation_biprodShortComplex X₁ X₂) h₁ h₂⟩

/-- Binary biproduct decomposition of `Ext¹`-orthogonality in the second argument. -/
@[simp] theorem isExtOneOrthogonal_biprod_right (E : ExactStructure C) {X Y₁ Y₂ : C} :
    IsExtOneOrthogonal E X (Y₁ ⊞ Y₂) ↔
      IsExtOneOrthogonal E X Y₁ ∧ IsExtOneOrthogonal E X Y₂ :=
  ⟨fun h ↦ ⟨isExtOneOrthogonal_of_retract_right E ⟨biprod.inl, biprod.fst, by simp⟩ h,
      isExtOneOrthogonal_of_retract_right E ⟨biprod.inr, biprod.snd, by simp⟩ h⟩,
   fun ⟨h₁, h₂⟩ ↦ isExtOneOrthogonal_X₂_right E (E.conflation_biprodShortComplex Y₁ Y₂) h₁ h₂⟩

private noncomputable def finSuccBiproductIso [HasFiniteBiproducts C] {n : ℕ}
    (f : Fin (n + 1) → C) : (⨁ f) ≅ f 0 ⊞ (⨁ fun i : Fin n ↦ f i.succ) := by
  let e : Fin (n + 1) ≃ Unit ⊕ Fin n :=
    { toFun := Fin.cases (Sum.inl ()) Sum.inr, invFun := Sum.elim (fun _ ↦ 0) Fin.succ
      left_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun x ↦ by cases x with | inl u => rfl | inr i => rfl }
  have : HasBiproduct (Sum.elim (fun _ : Unit ↦ f 0) (fun i : Fin n ↦ f i.succ)) :=
    TauCeti.hasBiproduct_sum_elim _ _
  have h1 : (⨁ f) ≅ (⨁ Sum.elim (fun _ : Unit ↦ f 0) (fun i : Fin n ↦ f i.succ)) :=
    biproduct.whiskerEquiv e fun i ↦ eqToIso (by cases i using Fin.cases <;> rfl)
  have h3 : (⨁ fun _ : Unit ↦ f 0) ≅ f 0 :=
    { hom := biproduct.π (fun _ : Unit ↦ f 0) (), inv := biproduct.ι (fun _ : Unit ↦ f 0) ()
      hom_inv_id := by apply biproduct.hom_ext'; intro u; cases u; simp
      inv_hom_id := by simp }
  exact h1 ≪≫ TauCeti.biproductSumIso (fun _ : Unit ↦ f 0) (fun i : Fin n ↦ f i.succ) ≪≫
    biprod.mapIso h3 (Iso.refl _)

private theorem isExtOneOrthogonal_fin_biproduct_left (E : ExactStructure C)
    [HasFiniteBiproducts C] :
    ∀ {n : ℕ} (f : Fin n → C) {Y : C},
      (∀ i, IsExtOneOrthogonal E (f i) Y) → IsExtOneOrthogonal E (⨁ f) Y
  | 0, f, _, _ => isExtOneOrthogonal_of_isZero_left E (TauCeti.isZero_biproduct_of_isEmpty f)
  | _ + 1, f, _, hf => by
    rw [isExtOneOrthogonal_of_iso_left E (finSuccBiproductIso f), isExtOneOrthogonal_biprod_left]
    exact ⟨hf 0, isExtOneOrthogonal_fin_biproduct_left E (fun i ↦ f i.succ) (fun i ↦ hf i.succ)⟩

private theorem isExtOneOrthogonal_fin_biproduct_right (E : ExactStructure C)
    [HasFiniteBiproducts C] :
    ∀ {n : ℕ} {X : C} (f : Fin n → C),
      (∀ i, IsExtOneOrthogonal E X (f i)) → IsExtOneOrthogonal E X (⨁ f)
  | 0, _, f, _ => isExtOneOrthogonal_of_isZero_right E (TauCeti.isZero_biproduct_of_isEmpty f)
  | _ + 1, _, f, hf => by
    rw [isExtOneOrthogonal_of_iso_right E (finSuccBiproductIso f), isExtOneOrthogonal_biprod_right]
    exact ⟨hf 0, isExtOneOrthogonal_fin_biproduct_right E (fun i ↦ f i.succ) (fun i ↦ hf i.succ)⟩

/-- Finite biproduct decomposition of `Ext¹`-orthogonality in the first argument. -/
@[simp] theorem isExtOneOrthogonal_biproduct_left (E : ExactStructure C) {J : Type w} [Finite J]
    (f : J → C) [HasBiproduct f] {Y : C} :
    IsExtOneOrthogonal E (⨁ f) Y ↔ ∀ j : J, IsExtOneOrthogonal E (f j) Y := by
  refine ⟨fun h j ↦ isExtOneOrthogonal_of_retract_left E
    ⟨biproduct.ι f j, biproduct.π f j, by simp⟩ h, fun h ↦ ?_⟩
  let _ : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  let _ : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  obtain ⟨_, ⟨eqv⟩⟩ := Finite.exists_equiv_fin J
  have iso : (⨁ f) ≅ (⨁ (f ∘ eqv.symm)) := biproduct.whiskerEquiv eqv fun _ ↦ eqToIso (by simp)
  rw [isExtOneOrthogonal_of_iso_left E iso]
  exact isExtOneOrthogonal_fin_biproduct_left E (f ∘ eqv.symm) (fun i ↦ h (eqv.symm i))

/-- Finite biproduct decomposition of `Ext¹`-orthogonality in the second argument. -/
@[simp] theorem isExtOneOrthogonal_biproduct_right (E : ExactStructure C) {X : C} {J : Type w}
    [Finite J] (f : J → C) [HasBiproduct f] :
    IsExtOneOrthogonal E X (⨁ f) ↔ ∀ j : J, IsExtOneOrthogonal E X (f j) := by
  refine ⟨fun h j ↦ isExtOneOrthogonal_of_retract_right E
    ⟨biproduct.ι f j, biproduct.π f j, by simp⟩ h, fun h ↦ ?_⟩
  let _ : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  let _ : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  obtain ⟨_, ⟨eqv⟩⟩ := Finite.exists_equiv_fin J
  have iso : (⨁ f) ≅ (⨁ (f ∘ eqv.symm)) := biproduct.whiskerEquiv eqv fun _ ↦ eqToIso (by simp)
  rw [isExtOneOrthogonal_of_iso_right E iso]
  exact isExtOneOrthogonal_fin_biproduct_right E (f ∘ eqv.symm) (fun i ↦ h (eqv.symm i))

/-- Relative projectives are left `Ext¹`-orthogonal to every object. -/
theorem isExtOneOrthogonal_of_isProjective (E : ExactStructure C) {P Y : C}
    (hP : E.isProjective P) : IsExtOneOrthogonal E P Y := by
  rw [isExtOneOrthogonal_iff_forall_nonempty_splitting]
  intro S hS _ h₃; subst h₃; exact ⟨E.splittingOfProjective hS hP⟩

/-- Relative injectives are right `Ext¹`-orthogonal to every object. -/
theorem isExtOneOrthogonal_of_isInjective (E : ExactStructure C) {X I : C}
    (hI : E.isInjective I) : IsExtOneOrthogonal E X I := by
  rw [isExtOneOrthogonal_iff_forall_nonempty_splitting]
  intro S hS h₁ _; subst h₁; exact ⟨E.splittingOfInjective hS hI⟩
end ExtOneOrthogonal

section AbelianExtBridge
open DerivedCategory Pretriangulated
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- On any abelian category with `[HasExt C]` (without assuming enough projectives or injectives),
the comparison map `Ext1.toExt : (ExactStructure.abelian C).Ext1 Z X → Abelian.Ext Z X 1`
is surjective: every degree-one derived `Ext` class is realized by a short exact sequence via
its distinguished triangle in `DerivedCategory C` and the canonical t-structure heart. -/
theorem Ext1.toExt_surjective_abelian (Z X : C) :
    Function.Surjective
      (Ext1.toExt : (ExactStructure.abelian C).Ext1 Z X → Abelian.Ext.{w} Z X 1) := by
  intro α
  let := HasDerivedCategory.standard C
  let hα : (singleFunctor C 0).obj Z ⟶ ((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧ := α.hom
  obtain ⟨Y, u, v, hT⟩ := Pretriangulated.distinguished_cocone_triangle₂ hα
  let T := Triangle.mk u v hα
  have hYge : Y.IsGE 0 := by
    rw [DerivedCategory.isGE_iff]; intro i hi
    exact (HomologySequence.exact₂ T hT i).isZero_X₂
      ((DerivedCategory.isZero_of_isGE ((singleFunctor C 0).obj X) 0 i hi).eq_of_src _ _)
      ((DerivedCategory.isZero_of_isGE ((singleFunctor C 0).obj Z) 0 i hi).eq_of_tgt _ _)
  have hYle : Y.IsLE 0 := by
    rw [DerivedCategory.isLE_iff]; intro i hi
    exact (HomologySequence.exact₂ T hT i).isZero_X₂
      ((DerivedCategory.isZero_of_isLE ((singleFunctor C 0).obj X) 0 i hi).eq_of_src _ _)
      ((DerivedCategory.isZero_of_isLE ((singleFunctor C 0).obj Z) 0 i hi).eq_of_tgt _ _)
  obtain ⟨M, ⟨eY⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y 0
  let f : X ⟶ M := (singleFunctor C 0).preimage (u ≫ eY.hom)
  let g : M ⟶ Z := (singleFunctor C 0).preimage (eY.inv ≫ v)
  have hf : (singleFunctor C 0).map f = u ≫ eY.hom := Functor.map_preimage _ _
  have hg : (singleFunctor C 0).map g = eY.inv ≫ v := Functor.map_preimage _ _
  have hfg : f ≫ g = 0 := (singleFunctor C 0).map_injective (by
    rw [Functor.map_comp, Functor.map_zero, hf, hg, Category.assoc, eY.hom_inv_id_assoc]
    exact comp_distTriang_mor_zero₁₂ T hT)
  let T' : Triangle (DerivedCategory C) :=
    Triangle.mk ((singleFunctor C 0).map f) ((singleFunctor C 0).map g) hα
  have hT' : T' ∈ distTriang (DerivedCategory C) :=
    isomorphic_distinguished T hT T' (Triangle.isoMk T T' (Iso.refl _) eY (Iso.refl _)
      (by simp [T, T', hf]) (by simp [T, T', hg]) (by simp [T, T'])).symm
  let ε := singleFunctorCompHomologyFunctorIso C 0
  have hS_exact : (ShortComplex.mk f g hfg).Exact :=
    ShortComplex.exact_of_iso (ShortComplex.isoMk (ε.app X) (ε.app M) (ε.app Z)
      (ε.hom.naturality f).symm (ε.hom.naturality g).symm) (HomologySequence.exact₂ T' hT' 0)
  have hmono : Mono f := by
    have hm : Mono ((homologyFunctor C 0).map T'.mor₁) :=
      (HomologySequence.mono_homologyMap_mor₁_iff T' hT' (-1) 0 (by omega)).mpr
        ((DerivedCategory.isZero_of_isGE ((singleFunctor C 0).obj Z) 0 (-1)
          (by omega)).eq_of_src _ _)
    have hc : f = (ε.app X).inv ≫ (homologyFunctor C 0).map T'.mor₁ ≫ (ε.app M).hom := by
      simpa [T', ε] using (NatIso.naturality_1 ε f).symm
    rw [hc]; exact mono_comp _ _
  have hepi : Epi g := by
    have he : Epi ((homologyFunctor C 0).map T'.mor₂) :=
      (HomologySequence.epi_homologyMap_mor₂_iff T' hT' 0 1 (by omega)).mpr
        ((DerivedCategory.isZero_of_isLE ((singleFunctor C 0).obj X) 0 1 (by omega)).eq_of_tgt _ _)
    have hc : g = (ε.app M).inv ≫ (homologyFunctor C 0).map T'.mor₂ ≫ (ε.app Z).hom := by
      simpa [T', ε] using (NatIso.naturality_1 ε g).symm
    rw [hc]; exact epi_comp _ _
  have hSE : (ShortComplex.mk f g hfg).ShortExact := ShortComplex.ShortExact.mk' hS_exact hmono hepi
  obtain ⟨c, hc₁, hc₂⟩ := Pretriangulated.complete_distinguished_triangle_morphism
    hSE.singleTriangle T' hSE.singleTriangle_distinguished hT' (𝟙 _) (𝟙 _) (by simp [T'])
  let c₀ : Z ⟶ Z := (singleFunctor C 0).preimage c
  have hc₀ : (singleFunctor C 0).map c₀ = c := Functor.map_preimage _ _
  have hgc : g ≫ c₀ = g := (singleFunctor C 0).map_injective (by
    rw [Functor.map_comp, hc₀]; simpa [T'] using hc₁)
  have hc_eq : c = 𝟙 ((singleFunctor C 0).obj Z) := by
    rw [← hc₀, (cancel_epi g).mp (hgc.trans (Category.comp_id g).symm),
      _root_.CategoryTheory.Functor.map_id]
  have hδeq : hSE.singleδ = α.hom := by
    change hSE.singleTriangle.mor₃ = hα; simpa [hc_eq, T'] using hc₂
  refine ⟨Ext1.mk ⟨M, f, g, hfg, (abelian_conflation _).mpr hSE⟩, ?_⟩
  rw [Ext1.toExt_mk]; exact Abelian.Ext.ext (hSE.extClass_hom.trans hδeq)

/-- On any abelian category with `[HasExt C]`, `Ext1.toExt` is bijective, yielding a canonical
equivalence `(ExactStructure.abelian C).Ext1 Z X ≃ Abelian.Ext Z X 1`. -/
@[expose] noncomputable def Ext1.abelianEquivGeneral (Z X : C) :
    (ExactStructure.abelian C).Ext1 Z X ≃ Abelian.Ext.{w} Z X 1 :=
  Equiv.ofBijective Ext1.toExt ⟨Ext1.toExt_injective, Ext1.toExt_surjective_abelian Z X⟩

@[simp] lemma Ext1.abelianEquivGeneral_apply (Z X : C)
    (ξ : (ExactStructure.abelian C).Ext1 Z X) :
    Ext1.abelianEquivGeneral.{w} Z X ξ = ξ.toExt := rfl

/-- On any abelian category with `[HasExt C]`, intrinsic `Ext¹`-orthogonality for
`ExactStructure.abelian C` coincides with derived `CategoryTheory.Abelian.IsExtOrthogonal`
in degree `1`. -/
theorem abelian_isExtOneOrthogonal_iff (X Y : C) :
    IsExtOneOrthogonal (ExactStructure.abelian C) X Y ↔
      Abelian.IsExtOrthogonal.{w} X Y 1 := by
  rw [isExtOneOrthogonal_iff, Abelian.isExtOrthogonal_iff_subsingleton]
  exact (Ext1.abelianEquivGeneral.{w} X Y).subsingleton_congr
end AbelianExtBridge

section OrthogonalClasses
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- The **right `Ext¹`-orthogonal** `D^{⊥₁}` of `D : ObjectProperty C` relative to `E`:
objects `Y` such that `Ext¹_E(X, Y) = 0` for all `X` satisfying `D`. -/
@[expose] def rightExtOneOrthogonal (E : ExactStructure C) (D : ObjectProperty C) :
    ObjectProperty C :=
  fun Y ↦ ∀ ⦃X : C⦄, D X → IsExtOneOrthogonal E X Y

lemma rightExtOneOrthogonal_def (E : ExactStructure C) (D : ObjectProperty C) :
    rightExtOneOrthogonal E D = fun Y ↦ ∀ ⦃X : C⦄, D X → IsExtOneOrthogonal E X Y := rfl

@[grind =] lemma rightExtOneOrthogonal_iff (E : ExactStructure C) (D : ObjectProperty C) (Y : C) :
    rightExtOneOrthogonal E D Y ↔ ∀ ⦃X : C⦄, D X → IsExtOneOrthogonal E X Y := Iff.rfl

/-- The **left `Ext¹`-orthogonal** `^{⊥₁}D` of `D : ObjectProperty C` relative to `E`:
objects `X` such that `Ext¹_E(X, Y) = 0` for all `Y` satisfying `D`. -/
@[expose] def leftExtOneOrthogonal (E : ExactStructure C) (D : ObjectProperty C) :
    ObjectProperty C :=
  fun X ↦ ∀ ⦃Y : C⦄, D Y → IsExtOneOrthogonal E X Y

lemma leftExtOneOrthogonal_def (E : ExactStructure C) (D : ObjectProperty C) :
    leftExtOneOrthogonal E D = fun X ↦ ∀ ⦃Y : C⦄, D Y → IsExtOneOrthogonal E X Y := rfl

@[grind =] lemma leftExtOneOrthogonal_iff (E : ExactStructure C) (D : ObjectProperty C) (X : C) :
    leftExtOneOrthogonal E D X ↔ ∀ ⦃Y : C⦄, D Y → IsExtOneOrthogonal E X Y := Iff.rfl

/-- `(rightExtOneOrthogonal E, leftExtOneOrthogonal E)` forms an antitone Galois connection
between `ObjectProperty C` and `(ObjectProperty C)ᵒᵈ`. -/
theorem gc_rightExtOneOrthogonal_leftExtOneOrthogonal (E : ExactStructure C) :
    GaloisConnection
      (OrderDual.toDual (α := ObjectProperty C) ∘ rightExtOneOrthogonal E)
      (leftExtOneOrthogonal E ∘ OrderDual.ofDual) :=
  fun _ _ ↦ ⟨fun h _ hA _ hB ↦ h _ hB hA, fun h _ hB _ hA ↦ h _ hA hB⟩

/-- Antitone Galois equivalence `A ≤ leftExtOneOrthogonal E B ↔ B ≤ rightExtOneOrthogonal E A`. -/
theorem le_leftExtOneOrthogonal_iff_le_rightExtOneOrthogonal (E : ExactStructure C)
    (A B : ObjectProperty C) :
    A ≤ leftExtOneOrthogonal E B ↔ B ≤ rightExtOneOrthogonal E A :=
  (gc_rightExtOneOrthogonal_leftExtOneOrthogonal E A (OrderDual.toDual B)).symm

/-- `rightExtOneOrthogonal E` is antitone. -/
theorem antitone_rightExtOneOrthogonal (E : ExactStructure C) :
    Antitone (rightExtOneOrthogonal E) := fun _ _ h _ hY _ hX ↦ hY (h _ hX)

/-- `leftExtOneOrthogonal E` is antitone. -/
theorem antitone_leftExtOneOrthogonal (E : ExactStructure C) :
    Antitone (leftExtOneOrthogonal E) := fun _ _ h _ hX _ hY ↦ hX (h _ hY)

/-- Inflationary law `A ≤ leftExtOneOrthogonal E (rightExtOneOrthogonal E A)`. -/
theorem le_leftExtOneOrthogonal_rightExtOneOrthogonal (E : ExactStructure C)
    (A : ObjectProperty C) : A ≤ leftExtOneOrthogonal E (rightExtOneOrthogonal E A) :=
  (gc_rightExtOneOrthogonal_leftExtOneOrthogonal E).le_u_l A

/-- Inflationary law `B ≤ rightExtOneOrthogonal E (leftExtOneOrthogonal E B)`. -/
theorem le_rightExtOneOrthogonal_leftExtOneOrthogonal (E : ExactStructure C)
    (B : ObjectProperty C) : B ≤ rightExtOneOrthogonal E (leftExtOneOrthogonal E B) :=
  (gc_rightExtOneOrthogonal_leftExtOneOrthogonal E).dual.le_u_l B

/-- Triple-orthogonal stabilization on the right. -/
@[simp] theorem rightExtOneOrthogonal_leftExtOneOrthogonal_rightExtOneOrthogonal
    (E : ExactStructure C) (A : ObjectProperty C) :
    rightExtOneOrthogonal E (leftExtOneOrthogonal E (rightExtOneOrthogonal E A)) =
      rightExtOneOrthogonal E A :=
  (gc_rightExtOneOrthogonal_leftExtOneOrthogonal E).l_u_l_eq_l A

/-- Triple-orthogonal stabilization on the left. -/
@[simp] theorem leftExtOneOrthogonal_rightExtOneOrthogonal_leftExtOneOrthogonal
    (E : ExactStructure C) (B : ObjectProperty C) :
    leftExtOneOrthogonal E (rightExtOneOrthogonal E (leftExtOneOrthogonal E B)) =
      leftExtOneOrthogonal E B :=
  (gc_rightExtOneOrthogonal_leftExtOneOrthogonal E).dual.l_u_l_eq_l B

/-- `rightExtOneOrthogonal E D` is stable under retracts (hence closed under isomorphisms). -/
instance instIsStableUnderRetractsRightExtOneOrthogonal (E : ExactStructure C)
    (D : ObjectProperty C) : (rightExtOneOrthogonal E D).IsStableUnderRetracts where
  of_retract r hY _ hX := isExtOneOrthogonal_of_retract_right E r (hY hX)

/-- `leftExtOneOrthogonal E D` is stable under retracts (hence closed under isomorphisms). -/
instance instIsStableUnderRetractsLeftExtOneOrthogonal (E : ExactStructure C)
    (D : ObjectProperty C) : (leftExtOneOrthogonal E D).IsStableUnderRetracts where
  of_retract r hX _ hY := isExtOneOrthogonal_of_retract_left E r (hX hY)

/-- `rightExtOneOrthogonal E D` contains a zero object. -/
instance instContainsZeroRightExtOneOrthogonal (E : ExactStructure C) (D : ObjectProperty C) :
    (rightExtOneOrthogonal E D).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, fun _ _ ↦ isExtOneOrthogonal_of_isZero_right E (isZero_zero C)⟩

/-- `leftExtOneOrthogonal E D` contains a zero object. -/
instance instContainsZeroLeftExtOneOrthogonal (E : ExactStructure C) (D : ObjectProperty C) :
    (leftExtOneOrthogonal E D).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, fun _ _ ↦ isExtOneOrthogonal_of_isZero_left E (isZero_zero C)⟩

/-- `rightExtOneOrthogonal E D` is extension-closed for `E`. -/
theorem isExtensionClosed_rightExtOneOrthogonal (E : ExactStructure C) (D : ObjectProperty C) :
    E.IsExtensionClosed (rightExtOneOrthogonal E D) where
  prop_X₂ hS h₁ h₃ _ hX := isExtOneOrthogonal_X₂_right E hS (h₁ hX) (h₃ hX)

/-- `leftExtOneOrthogonal E D` is extension-closed for `E`. -/
theorem isExtensionClosed_leftExtOneOrthogonal (E : ExactStructure C) (D : ObjectProperty C) :
    E.IsExtensionClosed (leftExtOneOrthogonal E D) where
  prop_X₂ hS h₁ h₃ _ hY := isExtOneOrthogonal_X₂_left E hS (h₁ hY) (h₃ hY)

/-- `rightExtOneOrthogonal E D` is closed under binary products (biproducts). -/
instance instIsClosedUnderBinaryProductsRightExtOneOrthogonal (E : ExactStructure C)
    (D : ObjectProperty C) : (rightExtOneOrthogonal E D).IsClosedUnderBinaryProducts :=
  (isExtensionClosed_rightExtOneOrthogonal E D).isClosedUnderBinaryProducts

/-- `leftExtOneOrthogonal E D` is closed under binary products (biproducts). -/
instance instIsClosedUnderBinaryProductsLeftExtOneOrthogonal (E : ExactStructure C)
    (D : ObjectProperty C) : (leftExtOneOrthogonal E D).IsClosedUnderBinaryProducts :=
  (isExtensionClosed_leftExtOneOrthogonal E D).isClosedUnderBinaryProducts

/-- `rightExtOneOrthogonal E D` is closed under finite products (finite biproducts). -/
instance instIsClosedUnderFiniteProductsRightExtOneOrthogonal (E : ExactStructure C)
    (D : ObjectProperty C) : (rightExtOneOrthogonal E D).IsClosedUnderFiniteProducts := by
  let _ : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  exact _root_.CategoryTheory.ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- `leftExtOneOrthogonal E D` is closed under finite products (finite biproducts). -/
instance instIsClosedUnderFiniteProductsLeftExtOneOrthogonal (E : ExactStructure C)
    (D : ObjectProperty C) : (leftExtOneOrthogonal E D).IsClosedUnderFiniteProducts := by
  let _ : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  exact _root_.CategoryTheory.ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- Replacing `D` by its additive closure `addClosure D` leaves `rightExtOneOrthogonal E D`
unchanged. -/
@[simp] theorem rightExtOneOrthogonal_addClosure (E : ExactStructure C) [HasFiniteBiproducts C]
    (D : ObjectProperty C) :
    rightExtOneOrthogonal E (addClosure D) = rightExtOneOrthogonal E D := by
  refine le_antisymm (antitone_rightExtOneOrthogonal E (le_addClosure D)) fun Y hY X hX ↦ ?_
  obtain ⟨_, f, hf, ⟨r⟩⟩ := (addClosure_iff D X).mp hX
  exact isExtOneOrthogonal_of_retract_left E r
    ((isExtOneOrthogonal_biproduct_left E f).mpr fun i ↦ hY (hf i))

/-- Replacing `D` by its additive closure `addClosure D` leaves `leftExtOneOrthogonal E D`
unchanged. -/
@[simp] theorem leftExtOneOrthogonal_addClosure (E : ExactStructure C) [HasFiniteBiproducts C]
    (D : ObjectProperty C) :
    leftExtOneOrthogonal E (addClosure D) = leftExtOneOrthogonal E D := by
  refine le_antisymm (antitone_leftExtOneOrthogonal E (le_addClosure D)) fun X hX Y hY ↦ ?_
  obtain ⟨_, f, hf, ⟨r⟩⟩ := (addClosure_iff D Y).mp hY
  exact isExtOneOrthogonal_of_retract_right E r
    ((isExtOneOrthogonal_biproduct_right E f).mpr fun i ↦ hX (hf i))

/-- Mutual `Ext¹`-orthogonality between `addClosure T` and `addClosure F` is equivalent to
mutual `Ext¹`-orthogonality between `T` and `F`. -/
theorem isExtOneOrthogonal_addClosure_iff (E : ExactStructure C) [HasFiniteBiproducts C]
    (T F : ObjectProperty C) :
    (∀ ⦃X Y : C⦄, addClosure T X → addClosure F Y → IsExtOneOrthogonal E X Y) ↔
      (∀ ⦃X Y : C⦄, T X → F Y → IsExtOneOrthogonal E X Y) := by
  refine ⟨fun h _ _ hX hY ↦ h (le_addClosure T _ hX) (le_addClosure F _ hY), fun h ↦ ?_⟩
  have h1 : F ≤ rightExtOneOrthogonal E T := fun _ hY _ hX ↦ h hX hY
  have h2 : addClosure F ≤ rightExtOneOrthogonal E (addClosure T) := by
    rw [rightExtOneOrthogonal_addClosure E]; exact addClosure_le_iff.mpr h1
  exact fun _ _ hX hY ↦ h2 _ hY hX

/-- Every `E`-projective object lies in every left `Ext¹`-orthogonal. -/
theorem isProjective_le_leftExtOneOrthogonal (E : ExactStructure C) (D : ObjectProperty C) :
    E.isProjective ≤ leftExtOneOrthogonal E D :=
  fun _ hP _ _ ↦ isExtOneOrthogonal_of_isProjective E hP

/-- Every `E`-injective object lies in every right `Ext¹`-orthogonal. -/
theorem isInjective_le_rightExtOneOrthogonal (E : ExactStructure C) (D : ObjectProperty C) :
    E.isInjective ≤ rightExtOneOrthogonal E D :=
  fun _ hI _ _ ↦ isExtOneOrthogonal_of_isInjective E hI

/-- The right `Ext¹`-orthogonal of `E.isProjective` is `⊤`. -/
@[simp] theorem rightExtOneOrthogonal_isProjective (E : ExactStructure C) :
    rightExtOneOrthogonal E E.isProjective = ⊤ :=
  top_unique fun _ _ _ hP ↦ isExtOneOrthogonal_of_isProjective E hP

/-- The left `Ext¹`-orthogonal of `E.isInjective` is `⊤`. -/
@[simp] theorem leftExtOneOrthogonal_isInjective (E : ExactStructure C) :
    leftExtOneOrthogonal E E.isInjective = ⊤ :=
  top_unique fun _ _ _ hI ↦ isExtOneOrthogonal_of_isInjective E hI

/-- When `E` has enough projectives, `^{⊥₁}⊤ = E.isProjective`. -/
@[simp] theorem leftExtOneOrthogonal_top_eq_isProjective (E : ExactStructure C)
    (hE : E.EnoughProjectives) : leftExtOneOrthogonal E ⊤ = E.isProjective := by
  refine le_antisymm (fun X hX ↦ ?_) (isProjective_le_leftExtOneOrthogonal E ⊤)
  obtain ⟨P⟩ := hE.presentation X
  obtain ⟨s, hs⟩ := (hX trivial).exists_section P.conflation
  exact E.isProjective.prop_of_retract ⟨s, P.p, hs⟩ P.isProjective

/-- When `E` has enough injectives, `⊤^{⊥₁} = E.isInjective`. -/
@[simp] theorem rightExtOneOrthogonal_top_eq_isInjective (E : ExactStructure C)
    (hE : E.EnoughInjectives) : rightExtOneOrthogonal E ⊤ = E.isInjective := by
  refine le_antisymm (fun Y hY ↦ ?_) (isInjective_le_rightExtOneOrthogonal E ⊤)
  obtain ⟨I⟩ := hE.presentation Y
  obtain ⟨r, hr⟩ := (hY trivial).exists_retraction I.conflation
  exact E.isInjective.prop_of_retract ⟨I.i, r, hr⟩ I.isInjective
end OrthogonalClasses

section CotorsionPairs
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- A pair `(T, F)` of object properties is a **weak cotorsion pair** (Salce cotorsion pair)
for `E` if `T^{⊥₁} = F` and `^{⊥₁}F = T`. -/
@[expose] def IsWeakCotorsionPair (E : ExactStructure C) (T F : ObjectProperty C) : Prop :=
  rightExtOneOrthogonal E T = F ∧ leftExtOneOrthogonal E F = T

lemma isWeakCotorsionPair_def (E : ExactStructure C) (T F : ObjectProperty C) :
    IsWeakCotorsionPair E T F =
      (rightExtOneOrthogonal E T = F ∧ leftExtOneOrthogonal E F = T) := rfl

@[simp, grind =] lemma isWeakCotorsionPair_iff (E : ExactStructure C) (T F : ObjectProperty C) :
    IsWeakCotorsionPair E T F ↔
      rightExtOneOrthogonal E T = F ∧ leftExtOneOrthogonal E F = T := Iff.rfl

/-- An object `X` admits a **special `T`-precover** relative to `(T, F)` in `(C, E)` if there is
an `E`-conflation `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ X ⟶ 0` with `F S.X₁` and `T S.X₂`. -/
@[expose] def HasSpecialPrecover (E : ExactStructure C) (T F : ObjectProperty C) (X : C) :
    Prop :=
  ∃ S : ShortComplex C, E.Conflation S ∧ S.X₃ = X ∧ F S.X₁ ∧ T S.X₂

lemma hasSpecialPrecover_def (E : ExactStructure C) (T F : ObjectProperty C) (X : C) :
    HasSpecialPrecover E T F X =
      ∃ S : ShortComplex C, E.Conflation S ∧ S.X₃ = X ∧ F S.X₁ ∧ T S.X₂ := rfl

@[grind =] lemma hasSpecialPrecover_iff (E : ExactStructure C) (T F : ObjectProperty C) (X : C) :
    HasSpecialPrecover E T F X ↔
      ∃ S : ShortComplex C, E.Conflation S ∧ S.X₃ = X ∧ F S.X₁ ∧ T S.X₂ := Iff.rfl

/-- An object `X` admits a **special `F`-preenvelope** relative to `(T, F)` in `(C, E)` if there
is an `E`-conflation `0 ⟶ X ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` with `F S.X₂` and `T S.X₃`. -/
@[expose] def HasSpecialPreenvelope (E : ExactStructure C) (T F : ObjectProperty C) (X : C) :
    Prop :=
  ∃ S : ShortComplex C, E.Conflation S ∧ S.X₁ = X ∧ F S.X₂ ∧ T S.X₃

lemma hasSpecialPreenvelope_def (E : ExactStructure C) (T F : ObjectProperty C) (X : C) :
    HasSpecialPreenvelope E T F X =
      ∃ S : ShortComplex C, E.Conflation S ∧ S.X₁ = X ∧ F S.X₂ ∧ T S.X₃ := rfl

@[grind =] lemma hasSpecialPreenvelope_iff (E : ExactStructure C) (T F : ObjectProperty C)
    (X : C) :
    HasSpecialPreenvelope E T F X ↔
      ∃ S : ShortComplex C, E.Conflation S ∧ S.X₁ = X ∧ F S.X₂ ∧ T S.X₃ := Iff.rfl

/-- A pair `(T, F)` of object properties is a **complete cotorsion pair** (complete Salce
cotorsion pair) for `E` if `T` and `F` are stable under retracts, mutually `Ext¹`-orthogonal,
and every object admits both a special `T`-precover and a special `F`-preenvelope. -/
@[expose] def IsCotorsionPair (E : ExactStructure C) (T F : ObjectProperty C) : Prop :=
  T.IsStableUnderRetracts ∧ F.IsStableUnderRetracts ∧
    (∀ ⦃X Y : C⦄, T X → F Y → IsExtOneOrthogonal E X Y) ∧
    (∀ X : C, HasSpecialPrecover E T F X) ∧ (∀ X : C, HasSpecialPreenvelope E T F X)

lemma isCotorsionPair_def (E : ExactStructure C) (T F : ObjectProperty C) :
    IsCotorsionPair E T F = (T.IsStableUnderRetracts ∧ F.IsStableUnderRetracts ∧
      (∀ ⦃X Y : C⦄, T X → F Y → IsExtOneOrthogonal E X Y) ∧
      (∀ X : C, HasSpecialPrecover E T F X) ∧ (∀ X : C, HasSpecialPreenvelope E T F X)) := rfl

@[grind =] lemma isCotorsionPair_iff (E : ExactStructure C) (T F : ObjectProperty C) :
    IsCotorsionPair E T F ↔ T.IsStableUnderRetracts ∧ F.IsStableUnderRetracts ∧
      (∀ ⦃X Y : C⦄, T X → F Y → IsExtOneOrthogonal E X Y) ∧
      (∀ X : C, HasSpecialPrecover E T F X) ∧ (∀ X : C, HasSpecialPreenvelope E T F X) := Iff.rfl

/-- The set of all weak cotorsion pairs `(T, F)` for `E`. -/
@[expose] def weakCotorsionPairs (E : ExactStructure C) :
    Set (ObjectProperty C × ObjectProperty C) :=
  {p | IsWeakCotorsionPair E p.1 p.2}

lemma weakCotorsionPairs_def (E : ExactStructure C) :
    weakCotorsionPairs E = {p | IsWeakCotorsionPair E p.1 p.2} := rfl

@[simp, grind =] lemma mem_weakCotorsionPairs_iff (E : ExactStructure C)
    (p : ObjectProperty C × ObjectProperty C) :
    p ∈ weakCotorsionPairs E ↔ IsWeakCotorsionPair E p.1 p.2 := Iff.rfl

/-- The set of all complete cotorsion pairs `(T, F)` for `E`. -/
@[expose] def cotorsionPairs (E : ExactStructure C) :
    Set (ObjectProperty C × ObjectProperty C) :=
  {p | IsCotorsionPair E p.1 p.2}

lemma cotorsionPairs_def (E : ExactStructure C) :
    cotorsionPairs E = {p | IsCotorsionPair E p.1 p.2} := rfl

@[simp, grind =] lemma mem_cotorsionPairs_iff (E : ExactStructure C)
    (p : ObjectProperty C × ObjectProperty C) :
    p ∈ cotorsionPairs E ↔ IsCotorsionPair E p.1 p.2 := Iff.rfl

namespace IsWeakCotorsionPair
variable {E : ExactStructure C} {T F : ObjectProperty C} (h : IsWeakCotorsionPair E T F)
include h
lemma rightExtOneOrthogonal_eq : rightExtOneOrthogonal E T = F := h.1

lemma leftExtOneOrthogonal_eq : leftExtOneOrthogonal E F = T := h.2

/-- Every pair of objects `X ∈ T`, `Y ∈ F` in a weak cotorsion pair is `Ext¹`-orthogonal. -/
theorem isExtOneOrthogonal {X Y : C} (hX : T X) (hY : F Y) : IsExtOneOrthogonal E X Y :=
  (h.1 ▸ hY) hX

/-- `T` is stable under retracts in a weak cotorsion pair `(T, F)`. -/
theorem isStableUnderRetracts_left : T.IsStableUnderRetracts := h.2 ▸ inferInstance

/-- `F` is stable under retracts in a weak cotorsion pair `(T, F)`. -/
theorem isStableUnderRetracts_right : F.IsStableUnderRetracts := h.1 ▸ inferInstance

/-- `T` is extension-closed in a weak cotorsion pair `(T, F)`. -/
theorem isExtensionClosed_left : E.IsExtensionClosed T :=
  h.2 ▸ isExtensionClosed_leftExtOneOrthogonal E F

/-- `F` is extension-closed in a weak cotorsion pair `(T, F)`. -/
theorem isExtensionClosed_right : E.IsExtensionClosed F :=
  h.1 ▸ isExtensionClosed_rightExtOneOrthogonal E T
end IsWeakCotorsionPair

/-- Generating a weak cotorsion pair from any `D : ObjectProperty C`. -/
theorem isWeakCotorsionPair_rightExtOneOrthogonal (E : ExactStructure C) (D : ObjectProperty C) :
    IsWeakCotorsionPair E (leftExtOneOrthogonal E (rightExtOneOrthogonal E D))
      (rightExtOneOrthogonal E D) :=
  ⟨rightExtOneOrthogonal_leftExtOneOrthogonal_rightExtOneOrthogonal E D, rfl⟩

/-- Cogenerating a weak cotorsion pair from any `D : ObjectProperty C`. -/
theorem isWeakCotorsionPair_leftExtOneOrthogonal (E : ExactStructure C) (D : ObjectProperty C) :
    IsWeakCotorsionPair E (leftExtOneOrthogonal E D)
      (rightExtOneOrthogonal E (leftExtOneOrthogonal E D)) :=
  ⟨rfl, leftExtOneOrthogonal_rightExtOneOrthogonal_leftExtOneOrthogonal E D⟩

/-- Every complete cotorsion pair `(T, F)` in `(C, E)` is a weak cotorsion pair: retract stability
plus special precovers and special preenvelopes force `T^{⊥₁} = F` and `^{⊥₁}F = T`. -/
theorem IsCotorsionPair.isWeakCotorsionPair {E : ExactStructure C} {T F : ObjectProperty C}
    (h : IsCotorsionPair E T F) : IsWeakCotorsionPair E T F := by
  obtain ⟨hT, hF, horth, hprec, hpree⟩ := h
  refine ⟨le_antisymm (fun Y hY ↦ ?_) (fun _ hY _ hX ↦ horth hX hY),
    le_antisymm (fun X hX ↦ ?_) (fun _ hX _ hY ↦ horth hX hY)⟩
  · obtain ⟨S, hS, hX₁, hS₂, hS₃⟩ := hpree Y; subst hX₁
    obtain ⟨r, hr⟩ := (hY hS₃).exists_retraction hS
    exact F.prop_of_retract ⟨S.f, r, hr⟩ hS₂
  · obtain ⟨S, hS, hX₃, hS₁, hS₂⟩ := hprec X; subst hX₃
    obtain ⟨s, hs⟩ := (hX hS₁).exists_section hS
    exact T.prop_of_retract ⟨s, S.g, hs⟩ hS₂

/-- The set of complete cotorsion pairs is a subset of the set of weak cotorsion pairs. -/
theorem cotorsionPairs_subset_weakCotorsionPairs (E : ExactStructure C) :
    cotorsionPairs E ⊆ weakCotorsionPairs E := fun _ hp ↦ hp.isWeakCotorsionPair

/-- Alternative characterization: `(T, F)` is a complete cotorsion pair iff it is a weak cotorsion
pair and every object admits both a special `T`-precover and a special `F`-preenvelope. -/
theorem isCotorsionPair_iff_isWeakCotorsionPair (E : ExactStructure C) (T F : ObjectProperty C) :
    IsCotorsionPair E T F ↔
      IsWeakCotorsionPair E T F ∧
        (∀ X : C, HasSpecialPrecover E T F X) ∧ (∀ X : C, HasSpecialPreenvelope E T F X) :=
  ⟨fun h ↦ ⟨h.isWeakCotorsionPair, h.2.2.2.1, h.2.2.2.2⟩, fun ⟨hw, hprec, hpree⟩ ↦
    ⟨hw.isStableUnderRetracts_left, hw.isStableUnderRetracts_right,
      fun _ _ hX hY ↦ hw.isExtOneOrthogonal hX hY, hprec, hpree⟩⟩

/-- Trivial special precover `0 ⟶ 0 ⟶ X ⟶ X ⟶ 0` when `F` contains `0` and `T X`. -/
theorem hasSpecialPrecover_of_mem_left (E : ExactStructure C) {T F : ObjectProperty C}
    (hF0 : F 0) {X : C} (hX : T X) : HasSpecialPrecover E T F X :=
  ⟨ShortComplex.mk (0 : 0 ⟶ X) (𝟙 X) (by simp), E.conflation_zero_id X, rfl, hF0, hX⟩

/-- Trivial special preenvelope `0 ⟶ X ⟶ X ⟶ 0 ⟶ 0` when `T` contains `0` and `F X`. -/
theorem hasSpecialPreenvelope_of_mem_right (E : ExactStructure C) {T F : ObjectProperty C}
    (hT0 : T 0) {X : C} (hX : F X) : HasSpecialPreenvelope E T F X :=
  ⟨ShortComplex.mk (𝟙 X) (0 : X ⟶ 0) (by simp), E.conflation_id_zero X, rfl, hX, hT0⟩

/-- When `E` has enough projectives, `(E.isProjective, ⊤)` is a complete cotorsion pair. -/
theorem isCotorsionPair_isProjective_top (E : ExactStructure C) (hE : E.EnoughProjectives) :
    IsCotorsionPair E E.isProjective ⊤ := by
  refine ⟨inferInstance, inferInstance, fun _ _ hP _ ↦ isExtOneOrthogonal_of_isProjective E hP,
    fun X ↦ ?_, fun _ ↦ hasSpecialPreenvelope_of_mem_right E
      (E.isProjective.prop_of_isZero (isZero_zero C)) trivial⟩
  obtain ⟨P⟩ := hE.presentation X
  exact ⟨ShortComplex.mk P.i P.p P.zero, P.conflation, rfl, trivial, P.isProjective⟩

/-- When `E` has enough injectives, `(⊤, E.isInjective)` is a complete cotorsion pair. -/
theorem isCotorsionPair_top_isInjective (E : ExactStructure C) (hE : E.EnoughInjectives) :
    IsCotorsionPair E ⊤ E.isInjective := by
  refine ⟨inferInstance, inferInstance, fun _ _ _ hI ↦ isExtOneOrthogonal_of_isInjective E hI,
    fun _ ↦ hasSpecialPrecover_of_mem_left E
      (E.isInjective.prop_of_isZero (isZero_zero C)) trivial, fun X ↦ ?_⟩
  obtain ⟨I⟩ := hE.presentation X
  exact ⟨ShortComplex.mk I.i I.p I.zero, I.conflation, rfl, I.isInjective, trivial⟩
end CotorsionPairs

section AbelianBridge
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- On an abelian category, intrinsic `HasSpecialPrecover` for `ExactStructure.abelian C`
coincides with `CategoryTheory.Abelian.HasSpecialPrecover`. -/
theorem abelian_hasSpecialPrecover_iff (T F : ObjectProperty C) (X : C) :
    HasSpecialPrecover (ExactStructure.abelian C) T F X ↔ Abelian.HasSpecialPrecover T F X := by
  rw [hasSpecialPrecover_iff, Abelian.hasSpecialPrecover_iff]
  exact ⟨fun ⟨S, hS, h3, hF, hT⟩ ↦ h3 ▸ ⟨S.X₁, S.X₂, S.f, S.g, S.zero,
      (abelian_conflation S).mp hS, hT, hF⟩,
    fun ⟨_, _, f, g, hfg, hS, hT, hF⟩ ↦ ⟨ShortComplex.mk f g hfg,
      (abelian_conflation _).mpr hS, rfl, hF, hT⟩⟩

/-- On an abelian category, intrinsic `HasSpecialPreenvelope` for `ExactStructure.abelian C`
coincides with `CategoryTheory.Abelian.HasSpecialPreenvelope`. -/
theorem abelian_hasSpecialPreenvelope_iff (T F : ObjectProperty C) (X : C) :
    HasSpecialPreenvelope (ExactStructure.abelian C) T F X ↔
      Abelian.HasSpecialPreenvelope T F X := by
  rw [hasSpecialPreenvelope_iff, Abelian.hasSpecialPreenvelope_iff]
  exact ⟨fun ⟨S, hS, h1, hF, hT⟩ ↦ h1 ▸ ⟨S.X₂, S.X₃, S.f, S.g, S.zero,
      (abelian_conflation S).mp hS, hF, hT⟩,
    fun ⟨_, _, f, g, hfg, hS, hF, hT⟩ ↦ ⟨ShortComplex.mk f g hfg,
      (abelian_conflation _).mpr hS, rfl, hF, hT⟩⟩

variable [HasExt.{w} C]

/-- On an abelian category with `[HasExt C]`, `rightExtOneOrthogonal (ExactStructure.abelian C) D`
equals `D.extRightOrthogonal 1`. -/
theorem abelian_rightExtOneOrthogonal_eq (D : ObjectProperty C) :
    rightExtOneOrthogonal (ExactStructure.abelian C) D = D.extRightOrthogonal 1 := by
  ext Y
  rw [rightExtOneOrthogonal_iff,
    _root_.CategoryTheory.ObjectProperty.extRightOrthogonal_iff_isExtOrthogonal]
  exact forall₂_congr fun X _ ↦ abelian_isExtOneOrthogonal_iff.{w} X Y

/-- On an abelian category with `[HasExt C]`, `leftExtOneOrthogonal (ExactStructure.abelian C) D`
equals `D.extLeftOrthogonal 1`. -/
theorem abelian_leftExtOneOrthogonal_eq (D : ObjectProperty C) :
    leftExtOneOrthogonal (ExactStructure.abelian C) D = D.extLeftOrthogonal 1 := by
  ext X
  rw [leftExtOneOrthogonal_iff,
    _root_.CategoryTheory.ObjectProperty.extLeftOrthogonal_iff_isExtOrthogonal]
  exact forall₂_congr fun Y _ ↦ abelian_isExtOneOrthogonal_iff.{w} X Y

/-- On an abelian category with `[HasExt C]`, intrinsic weak cotorsion pairs for
`ExactStructure.abelian C` coincide with `CategoryTheory.Abelian.IsCotorsionPair`. -/
theorem abelian_isWeakCotorsionPair_iff (T F : ObjectProperty C) :
    IsWeakCotorsionPair (ExactStructure.abelian C) T F ↔ Abelian.IsCotorsionPair.{w} T F := by
  rw [isWeakCotorsionPair_iff, Abelian.isCotorsionPair_iff,
    abelian_rightExtOneOrthogonal_eq.{w} T, abelian_leftExtOneOrthogonal_eq.{w} F]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₂.symm, h₁.symm⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂.symm, h₁.symm⟩⟩

/-- On an abelian category with `[HasExt C]`, intrinsic complete cotorsion pairs for
`ExactStructure.abelian C` coincide with `CategoryTheory.Abelian.IsCompleteCotorsionPair`. -/
theorem abelian_isCotorsionPair_iff (T F : ObjectProperty C) :
    IsCotorsionPair (ExactStructure.abelian C) T F ↔
      Abelian.IsCompleteCotorsionPair.{w} T F := by
  rw [isCotorsionPair_iff_isWeakCotorsionPair, Abelian.isCompleteCotorsionPair_iff,
    abelian_isWeakCotorsionPair_iff.{w}]
  simp only [abelian_hasSpecialPrecover_iff, abelian_hasSpecialPreenvelope_iff, forall_and]
end AbelianBridge

section Witnesses
/-- In `ModuleCat.{0} ℤ`, `((ExactStructure.abelian _).isProjective, ⊤)` is a complete
cotorsion pair (positive witness). -/
theorem isCotorsionPair_isProjective_top_ab :
    IsCotorsionPair (ExactStructure.abelian (ModuleCat.{0} ℤ))
      (ExactStructure.abelian (ModuleCat.{0} ℤ)).isProjective ⊤ := by
  have heq : (ExactStructure.abelian (ModuleCat.{0} ℤ)).isProjective =
      _root_.CategoryTheory.isProjective (ModuleCat.{0} ℤ) := by
    ext M; exact abelian_isProjective_iff M
  rw [heq, abelian_isCotorsionPair_iff.{0}]
  exact Abelian.isCompleteCotorsionPair_isProjective_top_ab

/-- In `ModuleCat.{0} ℤ`, `(⊤, (ExactStructure.abelian _).isInjective)` is a complete
cotorsion pair (dual positive witness). -/
theorem isCotorsionPair_top_isInjective_ab :
    IsCotorsionPair (ExactStructure.abelian (ModuleCat.{0} ℤ))
      ⊤ (ExactStructure.abelian (ModuleCat.{0} ℤ)).isInjective := by
  have heq : (ExactStructure.abelian (ModuleCat.{0} ℤ)).isInjective =
      _root_.CategoryTheory.isInjective (ModuleCat.{0} ℤ) := by
    ext M; exact abelian_isInjective_iff M
  rw [heq, abelian_isCotorsionPair_iff.{0}]
  exact Abelian.isCompleteCotorsionPair_top_isInjective_ab

/-- In `ModuleCat.{0} ℤ`, `(⊤, ⊤)` is not a weak cotorsion pair (negative witness). -/
theorem not_isWeakCotorsionPair_top_top_ab :
    ¬ IsWeakCotorsionPair (ExactStructure.abelian (ModuleCat.{0} ℤ)) ⊤ ⊤ := by
  rw [abelian_isWeakCotorsionPair_iff.{0}]
  exact Abelian.not_isCotorsionPair_top_top_ab

/-- In `ModuleCat.{0} ℤ`, `(⊤, ⊤)` is not a complete cotorsion pair (negative witness). -/
theorem not_isCotorsionPair_top_top_ab :
    ¬ IsCotorsionPair (ExactStructure.abelian (ModuleCat.{0} ℤ)) ⊤ ⊤ :=
  fun h ↦ not_isWeakCotorsionPair_top_top_ab h.isWeakCotorsionPair
end Witnesses

end PaperLib.CategoryTheory.Exact.ExactStructure
