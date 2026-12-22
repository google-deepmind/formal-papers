module

public import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

import Mathlib.CategoryTheory.Category.Preorder

/-!
# Ulmer's Density Characterization Without Fullness and Dense Left Kan Extensions

This module generalizes Mathlib's
`CategoryTheory.Functor.isDense_iff_fullyFaithful_restrictedYoneda` (`DenseIff.lean`) by removing
the redundant `[F.Full]` hypothesis, establishing Ulmer's lemma [Ulmer 1968, Lemma 1.7] for
arbitrary functors `F : C ⥤ D`, together with the canonical pointwise left Kan extension property
of colimit-preserving functors out of the codomain of a dense functor and concrete non-full
positive and negative witnesses on `Bool`.

## Main declarations

- `CategoryTheory.Functor.IsDense.of_fullyFaithful_restrictedShrinkYoneda'`,
  `CategoryTheory.Functor.IsDense.of_fullyFaithful_restrictedYoneda'`,
  `CategoryTheory.Functor.IsDense.of_fullyFaithful_restrictedULiftYoneda'`: density of an arbitrary
  functor `F : C ⥤ D` (without assuming `F.Full`) from full faithfulness of its restricted Yoneda
  nerve.
- `CategoryTheory.Functor.isDense_iff_fullyFaithful_restrictedShrinkYoneda'`,
  `CategoryTheory.Functor.isDense_iff_fullyFaithful_restrictedYoneda'`,
  `CategoryTheory.Functor.isDense_iff_fullyFaithful_restrictedULiftYoneda'`,
  `CategoryTheory.Functor.isDense_iff_full_and_faithful_restrictedYoneda`: full iff
  characterizations of density for arbitrary functors `F : C ⥤ D`.
- `CategoryTheory.Functor.IsDense.isPointwiseLeftKanExtensionOfPreservesColimit`,
  `CategoryTheory.Functor.IsDense.isLeftKanExtension_of_preservesColimit`,
  `CategoryTheory.Functor.IsDense.homEquivOfPreservesColimit`,
  `CategoryTheory.Functor.IsDense.natIsoOfCompIsoOfPreservesColimit`: every functor `G : D ⥤ E`
  preserving canonical `CostructuredArrow.proj F d ⋙ F` colimits is a pointwise left Kan extension
  of `F ⋙ G` along `F`, inducing equivalences on morphisms and natural isomorphisms.
- `CategoryTheory.Functor.discreteBoolToBool`,
  `CategoryTheory.Functor.isDense_discreteBoolToBool`,
  `CategoryTheory.Functor.not_full_discreteBoolToBool`,
  `CategoryTheory.Functor.not_isDense_punitFalseToBool`: non-full dense witness and non-dense
  witness on `Bool`.

## References

* Calin Tataru, *Partial orders are the free conservative cocompletion of total orders*,
  arXiv:2404.12924 (2024) (source licensed under CC BY 4.0).
-/

public section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

open Opposite Limits Presheaf

section UlmerWithoutFullness

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D}

/-- **Ulmer's lemma** without assuming `[F.Full]`: if the restricted shrink-Yoneda functor
`Presheaf.restrictedShrinkYoneda.{w} F : D ⥤ Cᵒᵖ ⥤ Type w` is fully faithful, then `F` is
dense. -/
lemma IsDense.of_fullyFaithful_restrictedShrinkYoneda' [LocallySmall.{w} D]
    (h : (restrictedShrinkYoneda.{w} F).FullyFaithful) :
    F.IsDense where
  isDenseAt Y :=
    let φ (s : Cocone (CostructuredArrow.proj F Y ⋙ F)) :
        (restrictedShrinkYoneda.{w} F).obj Y ⟶ (restrictedShrinkYoneda.{w} F).obj s.pt :=
      { app X := ↾(fun x ↦ shrinkYonedaObjObjEquiv.symm
          (s.ι.app (.mk (shrinkYonedaObjObjEquiv x))))
        naturality X₁ X₂ f := by
          ext x
          let α : CostructuredArrow.mk (shrinkYonedaObjObjEquiv
            ((shrinkYoneda.{w}.obj Y).map (F.map f.unop).op x)) ⟶
              CostructuredArrow.mk (shrinkYonedaObjObjEquiv x) :=
            CostructuredArrow.homMk f.unop (by simp [shrinkYoneda_obj_map])
          simp [dsimp% [α] (s.w α).symm,
            shrinkYoneda_obj_map_shrinkYonedaObjObjEquiv_symm.{w}] }
    ⟨{desc s := h.preimage (φ s)
      fac s j := by
        have hmap := congrArg (fun η ↦ (η.app (op j.left)) (shrinkYonedaObjObjEquiv.symm j.hom))
          (h.map_preimage (φ s))
        have hcomp :
            ((restrictedShrinkYoneda.{w} F).map (h.preimage (φ s))).app (op j.left)
              (shrinkYonedaObjObjEquiv.symm j.hom) =
            shrinkYonedaObjObjEquiv.symm (j.hom ≫ h.preimage (φ s)) := by
          dsimp only [restrictedShrinkYoneda_map_app]
          rw [shrinkYoneda_map_app_shrinkYonedaObjObjEquiv_symm.{w}]
        have hrhs : (φ s).app (op j.left) (shrinkYonedaObjObjEquiv.symm j.hom) =
            shrinkYonedaObjObjEquiv.symm (s.ι.app j) := by
          dsimp [φ]
          congr 1
          rw [Equiv.apply_symm_apply]
          cases j
          rfl
        rw [hcomp, hrhs] at hmap
        simpa using shrinkYonedaObjObjEquiv.{w}.symm.injective hmap
      uniq s m hm := h.map_injective (by
        ext X x
        obtain ⟨x, rfl⟩ := shrinkYonedaObjObjEquiv.symm.surjective x
        apply shrinkYonedaObjObjEquiv.{w}.injective
        simp [φ, ← hm, shrinkYoneda_map_app_shrinkYonedaObjObjEquiv_symm.{w}]) }⟩

/-- If `Presheaf.restrictedShrinkYoneda.{w} F` has `[Full]` and `[Faithful]` instances, then `F`
is dense without assuming `[F.Full]`. -/
lemma IsDense.of_full_of_faithful_restrictedShrinkYoneda' [LocallySmall.{w} D]
    [(restrictedShrinkYoneda.{w} F).Full] [(restrictedShrinkYoneda.{w} F).Faithful] :
    F.IsDense :=
  IsDense.of_fullyFaithful_restrictedShrinkYoneda' (.ofFullyFaithful _)

/-- If `Presheaf.restrictedYoneda F` is fully faithful, then `F` is dense without assuming
`[F.Full]`. -/
lemma IsDense.of_fullyFaithful_restrictedYoneda'
    (h : (restrictedYoneda F).FullyFaithful) :
    F.IsDense :=
  IsDense.of_fullyFaithful_restrictedShrinkYoneda'.{v₂} (h.ofIso (restrictedYonedaIso F))

/-- If `Presheaf.restrictedYoneda F` has `[Full]` and `[Faithful]` instances, then `F` is dense
without assuming `[F.Full]`. -/
lemma IsDense.of_full_of_faithful_restrictedYoneda'
    [(restrictedYoneda F).Full] [(restrictedYoneda F).Faithful] :
    F.IsDense :=
  IsDense.of_fullyFaithful_restrictedYoneda' (.ofFullyFaithful _)

/-- If `Presheaf.restrictedULiftYoneda.{w} F` is fully faithful, then `F` is dense without
assuming `[F.Full]`. -/
lemma IsDense.of_fullyFaithful_restrictedULiftYoneda'
    (h : (restrictedULiftYoneda.{w} F).FullyFaithful) :
    F.IsDense :=
  IsDense.of_fullyFaithful_restrictedShrinkYoneda'.{max w v₂}
    (h.ofIso (restrictedULiftYonedaIso F))

/-- If `Presheaf.restrictedULiftYoneda.{w} F` has `[Full]` and `[Faithful]` instances, then `F` is
dense without assuming `[F.Full]`. -/
lemma IsDense.of_full_of_faithful_restrictedULiftYoneda'
    [(restrictedULiftYoneda.{w} F).Full] [(restrictedULiftYoneda.{w} F).Faithful] :
    F.IsDense :=
  IsDense.of_fullyFaithful_restrictedULiftYoneda' (.ofFullyFaithful _)

/-- **Ulmer's theorem**: an arbitrary functor `F : C ⥤ D` (with `[LocallySmall.{w} D]`) is dense
if and only if `Presheaf.restrictedShrinkYoneda.{w} F` is fully faithful. -/
theorem isDense_iff_fullyFaithful_restrictedShrinkYoneda' [LocallySmall.{w} D] :
    F.IsDense ↔ Nonempty (restrictedShrinkYoneda.{w} F).FullyFaithful :=
  ⟨fun _ ↦ ⟨FullyFaithful.ofFullyFaithful _⟩,
    fun ⟨h⟩ ↦ IsDense.of_fullyFaithful_restrictedShrinkYoneda' h⟩

/-- **Ulmer's theorem**: an arbitrary functor `F : C ⥤ D` is dense if and only if its nerve
`Presheaf.restrictedYoneda F : D ⥤ Cᵒᵖ ⥤ Type v₂` is fully faithful. -/
theorem isDense_iff_fullyFaithful_restrictedYoneda' :
    F.IsDense ↔ Nonempty (restrictedYoneda F).FullyFaithful :=
  ⟨fun _ ↦ ⟨FullyFaithful.ofFullyFaithful _⟩,
    fun ⟨h⟩ ↦ IsDense.of_fullyFaithful_restrictedYoneda' h⟩

/-- **Ulmer's theorem**: an arbitrary functor `F : C ⥤ D` is dense if and only if
`Presheaf.restrictedULiftYoneda.{w} F` is fully faithful. -/
theorem isDense_iff_fullyFaithful_restrictedULiftYoneda' :
    F.IsDense ↔ Nonempty (restrictedULiftYoneda.{w} F).FullyFaithful :=
  ⟨fun _ ↦ ⟨FullyFaithful.ofFullyFaithful _⟩,
    fun ⟨h⟩ ↦ IsDense.of_fullyFaithful_restrictedULiftYoneda' h⟩

/-- An arbitrary functor `F : C ⥤ D` is dense if and only if `Presheaf.restrictedYoneda F` is
both full and faithful. -/
theorem isDense_iff_full_and_faithful_restrictedYoneda :
    F.IsDense ↔ (restrictedYoneda F).Full ∧ (restrictedYoneda F).Faithful :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun ⟨_, _⟩ ↦ IsDense.of_full_of_faithful_restrictedYoneda'⟩

end UlmerWithoutFullness

section DenseLeftKanExtension

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- When `F : C ⥤ D` is dense and `G : D ⥤ E` preserves the canonical colimit
`CostructuredArrow.proj F Y ⋙ F` at every `Y : D`, `(G, 𝟙 (F ⋙ G))` is a pointwise left Kan
extension of `F ⋙ G` along `F`. -/
noncomputable def IsDense.isPointwiseLeftKanExtensionOfPreservesColimit
    (F : C ⥤ D) [F.IsDense] (G : D ⥤ E)
    [∀ Y : D, PreservesColimit (CostructuredArrow.proj F Y ⋙ F) G] :
    (LeftExtension.mk G (𝟙 (F ⋙ G))).IsPointwiseLeftKanExtension := fun Y ↦ by
  let hpres : IsColimit (G.mapCocone ((LeftExtension.mk (𝟭 D) F.rightUnitor.inv).coconeAt Y)) :=
    isColimitOfPreserves G (F.denseAt Y)
  refine IsColimit.ofIsoColimit hpres ?_
  refine Cocone.ext (Iso.refl _) fun j ↦ ?_
  simp

/-- When `F : C ⥤ D` is dense and `G : D ⥤ E` preserves the canonical colimits
`CostructuredArrow.proj F Y ⋙ F` for all `Y : D`, `G` is a left Kan extension of `F ⋙ G` along
`F`. -/
lemma IsDense.isLeftKanExtension_of_preservesColimit
    (F : C ⥤ D) [F.IsDense] (G : D ⥤ E)
    [∀ Y : D, PreservesColimit (CostructuredArrow.proj F Y ⋙ F) G] :
    G.IsLeftKanExtension (𝟙 (F ⋙ G)) :=
  (IsDense.isPointwiseLeftKanExtensionOfPreservesColimit F G).isLeftKanExtension

/-- When `F : C ⥤ D` is dense and `G₁ : D ⥤ E` preserves the canonical colimits
`CostructuredArrow.proj F Y ⋙ F`, whiskering along `F` gives a canonical equivalence
`(G₁ ⟶ G₂) ≃ (F ⋙ G₁ ⟶ F ⋙ G₂)` for any `G₂ : D ⥤ E`. -/
noncomputable def IsDense.homEquivOfPreservesColimit
    (F : C ⥤ D) [F.IsDense] (G₁ G₂ : D ⥤ E)
    [∀ Y : D, PreservesColimit (CostructuredArrow.proj F Y ⋙ F) G₁] :
    (G₁ ⟶ G₂) ≃ (F ⋙ G₁ ⟶ F ⋙ G₂) :=
  let _ : G₁.IsLeftKanExtension (𝟙 (F ⋙ G₁)) :=
    IsDense.isLeftKanExtension_of_preservesColimit F G₁
  G₁.homEquivOfIsLeftKanExtension (𝟙 (F ⋙ G₁)) G₂

/-- Applying `IsDense.homEquivOfPreservesColimit` to `η : G₁ ⟶ G₂` equals `whiskerLeft F η`. -/
@[simp]
lemma IsDense.homEquivOfPreservesColimit_apply
    (F : C ⥤ D) [F.IsDense] (G₁ G₂ : D ⥤ E)
    [∀ Y : D, PreservesColimit (CostructuredArrow.proj F Y ⋙ F) G₁] (η : G₁ ⟶ G₂) :
    IsDense.homEquivOfPreservesColimit F G₁ G₂ η = whiskerLeft F η := by
  dsimp [IsDense.homEquivOfPreservesColimit, homEquivOfIsLeftKanExtension]
  simp

/-- Between two functors `G₁, G₂ : D ⥤ E` preserving canonical `CostructuredArrow.proj F Y ⋙ F`
colimits along a dense functor `F : C ⥤ D`, any natural isomorphism `F ⋙ G₁ ≅ F ⋙ G₂` extends
canonically to a natural isomorphism `G₁ ≅ G₂`. -/
noncomputable def IsDense.natIsoOfCompIsoOfPreservesColimit
    (F : C ⥤ D) [F.IsDense] {G₁ G₂ : D ⥤ E}
    [∀ Y : D, PreservesColimit (CostructuredArrow.proj F Y ⋙ F) G₁]
    [∀ Y : D, PreservesColimit (CostructuredArrow.proj F Y ⋙ F) G₂]
    (e : F ⋙ G₁ ≅ F ⋙ G₂) :
    G₁ ≅ G₂ :=
  let _ : G₁.IsLeftKanExtension (𝟙 (F ⋙ G₁)) :=
    IsDense.isLeftKanExtension_of_preservesColimit F G₁
  let _ : G₂.IsLeftKanExtension (𝟙 (F ⋙ G₂)) :=
    IsDense.isLeftKanExtension_of_preservesColimit F G₂
  have h1 : F.whiskerLeft (G₁.descOfIsLeftKanExtension (𝟙 (F ⋙ G₁)) G₂ e.hom) = e.hom := by
    simpa using G₁.descOfIsLeftKanExtension_fac (𝟙 (F ⋙ G₁)) G₂ e.hom
  have h2 : F.whiskerLeft (G₂.descOfIsLeftKanExtension (𝟙 (F ⋙ G₂)) G₁ e.inv) = e.inv := by
    simpa using G₂.descOfIsLeftKanExtension_fac (𝟙 (F ⋙ G₂)) G₁ e.inv
  { hom := G₁.descOfIsLeftKanExtension (𝟙 (F ⋙ G₁)) G₂ e.hom
    inv := G₂.descOfIsLeftKanExtension (𝟙 (F ⋙ G₂)) G₁ e.inv
    hom_inv_id := G₁.hom_ext_of_isLeftKanExtension (𝟙 (F ⋙ G₁)) _ _ (by
      rw [whiskerLeft_comp, h1, h2, e.hom_inv_id]
      simp)
    inv_hom_id := G₂.hom_ext_of_isLeftKanExtension (𝟙 (F ⋙ G₂)) _ _ (by
      rw [whiskerLeft_comp, h2, h1, e.inv_hom_id]
      simp) }

/-- Restricting `IsDense.natIsoOfCompIsoOfPreservesColimit` along `F` recovers `e`. -/
@[simp]
lemma IsDense.whiskerLeft_natIsoOfCompIsoOfPreservesColimit
    (F : C ⥤ D) [F.IsDense] {G₁ G₂ : D ⥤ E}
    [∀ Y : D, PreservesColimit (CostructuredArrow.proj F Y ⋙ F) G₁]
    [∀ Y : D, PreservesColimit (CostructuredArrow.proj F Y ⋙ F) G₂]
    (e : F ⋙ G₁ ≅ F ⋙ G₂) :
    Functor.isoWhiskerLeft F (IsDense.natIsoOfCompIsoOfPreservesColimit F e) = e := by
  ext X
  let _ : G₁.IsLeftKanExtension (𝟙 (F ⋙ G₁)) :=
    IsDense.isLeftKanExtension_of_preservesColimit F G₁
  have hfac := congr_app (G₁.descOfIsLeftKanExtension_fac (𝟙 (F ⋙ G₁)) G₂ e.hom) X
  simpa [IsDense.natIsoOfCompIsoOfPreservesColimit] using hfac

end DenseLeftKanExtension

section Witnesses

/-- Inclusion functor `Discrete Bool ⥤ Bool` sending `⟨b⟩ ↦ b` into the walking-arrow poset
`Bool` (`false ≤ true`). -/
def discreteBoolToBool : Discrete Bool ⥤ Bool where
  obj x := x.as
  map {x y} f := eqToHom (Discrete.eq_of_hom f)

/-- `discreteBoolToBool` is not full (`false ⟶ true` exists in `Bool` with no preimage in
`Discrete Bool`). -/
theorem not_full_discreteBoolToBool : ¬ discreteBoolToBool.Full := by
  intro hfull
  obtain ⟨f, -⟩ := hfull.map_surjective (homOfLE (Bool.false_le true) :
    discreteBoolToBool.obj ⟨false⟩ ⟶ discreteBoolToBool.obj ⟨true⟩)
  exact Bool.false_ne_true (Discrete.eq_of_hom f)

/-- Positive non-full witness: `Presheaf.restrictedYoneda discreteBoolToBool` is fully faithful
and `discreteBoolToBool` is dense, even though `discreteBoolToBool` is not full. -/
theorem isDense_discreteBoolToBool : discreteBoolToBool.IsDense := by
  refine IsDense.of_fullyFaithful_restrictedYoneda' ?_
  refine
    { preimage := fun {a b} η ↦ homOfLE (by
        cases a <;> cases b
        · exact le_rfl
        · exact Bool.false_le true
        · exfalso
          let x : (discreteBoolToBool.obj ⟨true⟩ ⟶ true) := 𝟙 true
          exact False.elim (not_le_of_gt Bool.false_lt_true
            (leOfHom (η.app (op ⟨true⟩) x)))
        · exact le_rfl)
      map_preimage := fun {a b} η ↦ by
        ext x f
        exact Subsingleton.elim (α := discreteBoolToBool.obj x.unop ⟶ b) _ _
      preimage_map := fun {a b} f ↦ Subsingleton.elim _ _ }

/-- Negative witness: the constant functor `Discrete PUnit ⥤ Bool` at `false` is not dense
(the terminal object `true` cannot be a colimit of copies of `false`). -/
theorem not_isDense_punitFalseToBool :
    ¬ ((Functor.const (Discrete PUnit)).obj false).IsDense := by
  intro (_ : ((Functor.const (Discrete PUnit)).obj false).IsDense)
  have hiso :
      (Presheaf.restrictedYoneda ((Functor.const (Discrete PUnit)).obj false)).FullyFaithful :=
    FullyFaithful.ofFullyFaithful _
  let η :
      (Presheaf.restrictedYoneda ((Functor.const (Discrete PUnit)).obj false)).obj true ⟶
      (Presheaf.restrictedYoneda ((Functor.const (Discrete PUnit)).obj false)).obj false :=
    { app := fun _ ↦ ↾fun _ ↦ homOfLE (Bool.false_le false)
      naturality := fun _ _ _ ↦ by
        ext
        exact Subsingleton.elim (α := false ⟶ false) _ _ }
  have htf : (true : Bool) ≤ false := leOfHom (hiso.preimage η)
  exact absurd htf (by decide)

end Witnesses

end CategoryTheory.Functor
