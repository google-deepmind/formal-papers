module

public import PaperLib.Order.CompleteLattice.CompleteIrreducible
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Concept

/-!
# Reduced Contexts and Wille's Fundamental Theorem of Formal Concept Analysis

This module develops reduced formal contexts (`Concept.IsObjectReducible`,
`Concept.IsAttributeReducible`, `Concept.IsReduced`), context isomorphisms
(`Concept.orderIsoCongr`), and Wille's Fundamental Theorem of Formal Concept Analysis (Part II):
reconstructing a complete lattice from any join-dense and meet-dense pair of subsets
(`Concept.orderIsoOfSupDenseInfDense`), specializing to its complete irreducibles
(`Concept.orderIsoOfCompleteIrred`), proving that the canonical irreducible context is reduced
(`Concept.isReduced_completeIrred`), and establishing uniqueness of reduced contexts up to context
isomorphism (`Concept.exists_equiv_of_isReduced_orderIso`,
`Concept.exists_equiv_completeIrred_of_isReduced`).

## Main declarations

- `Concept.orderIsoOfSupDenseInfDense`: canonical order isomorphism
  `L ≃o Concept J M (fun x y ↦ (x : L) ≤ (y : L))` for join-dense `J` and meet-dense `M`.
- `Concept.IsObjectReducible`, `Concept.IsAttributeReducible`, `Concept.IsReduced`:
  reducibility of objects and attributes in a formal context `r : X → Y → Prop`, with
  bijections `Concept.equivCompleteSupIrredOfIsReduced` and
  `Concept.equivCompleteInfIrredOfIsReduced` between objects/attributes of a reduced context
  and completely join- and meet-irreducible concepts.
- `Concept.orderIsoCongr`: order isomorphism `Concept X₁ Y₁ r₁ ≃o Concept X₂ Y₂ r₂` induced
  by a context isomorphism `(eX, eY)`.
- `Concept.orderIsoOfCompleteIrred`, `Concept.isReduced_completeIrred`,
  `Concept.exists_equiv_of_isReduced_orderIso`,
  `Concept.exists_equiv_completeIrred_of_isReduced`: Wille's Fundamental Theorem of Formal
  Concept Analysis (Part II) and uniqueness of reduced formal contexts.
-/

@[expose] public section

open OrderDual Set

/-! ### Reconstruction from join-dense and meet-dense subsets -/

namespace Concept

section SupInfDenseReconstruction

variable {L : Type*} [CompleteLattice L] {J M : Set L}

/-- The upper polar of `{x : J | (x : L) ≤ z}` in the induced context `(J, M, ≤)` is
`{y : M | z ≤ (y : L)}` whenever `J` is join-dense. -/
theorem upperPolar_subtype_le_eq (hJ : IsSupDense J) (z : L) :
    upperPolar (fun (x : J) (y : M) ↦ (x : L) ≤ (y : L)) {x : J | (x : L) ≤ z} =
      {y : M | z ≤ (y : L)} := by
  ext y
  simp only [mem_upperPolar_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun h x hx ↦ hx.trans h⟩
  rw [hJ.eq_sSup z]
  exact sSup_le fun x hx ↦ h (a := ⟨x, hx.1⟩) hx.2

/-- The lower polar of `{y : M | z ≤ (y : L)}` in the induced context `(J, M, ≤)` is
`{x : J | (x : L) ≤ z}` whenever `M` is meet-dense. -/
theorem lowerPolar_subtype_le_eq (hM : IsInfDense M) (z : L) :
    lowerPolar (fun (x : J) (y : M) ↦ (x : L) ≤ (y : L)) {y : M | z ≤ (y : L)} =
      {x : J | (x : L) ≤ z} := by
  ext x
  simp only [mem_lowerPolar_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun h y hy ↦ h.trans hy⟩
  rw [hM.eq_sInf z]
  exact le_sInf fun y hy ↦ h (b := ⟨y, hy.1⟩) hy.2

private lemma sSup_extent_eq_sInf_intent (hM : IsInfDense M)
    (c : Concept J M (fun x y ↦ (x : L) ≤ (y : L))) :
    sSup ((Subtype.val : J → L) '' c.extent) = sInf ((Subtype.val : M → L) '' c.intent) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    exact c.rel_extent_intent hx hy
  · refine (hM.le_iff).2 fun y hy hbound ↦ ?_
    have hyc : (⟨y, hy⟩ : M) ∈ c.intent := by
      rw [← c.upperPolar_extent]
      intro x hx
      exact (le_sSup (mem_image_of_mem Subtype.val hx)).trans hbound
    exact sInf_le (mem_image_of_mem Subtype.val hyc)

/-- Given a join-dense subset `J` and a meet-dense subset `M` of a complete lattice `L`,
`L` is canonically order-isomorphic to the concept lattice of the induced context
`(J, M, ≤)`. -/
def orderIsoOfSupDenseInfDense (hJ : IsSupDense J) (hM : IsInfDense M) :
    L ≃o Concept J M (fun x y ↦ (x : L) ≤ (y : L)) where
  toFun z :=
    { extent := {x : J | (x : L) ≤ z}
      intent := {y : M | z ≤ (y : L)}
      upperPolar_extent := upperPolar_subtype_le_eq hJ z
      lowerPolar_intent := lowerPolar_subtype_le_eq hM z }
  invFun c := sSup ((Subtype.val : J → L) '' c.extent)
  left_inv z := by
    change sSup ((Subtype.val : J → L) '' {x : J | (x : L) ≤ z}) = z
    have himg : (Subtype.val : J → L) '' {x : J | (x : L) ≤ z} = {x ∈ J | x ≤ z} := by
      ext a
      simp only [mem_image, mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨b, hbJ, hbz, hba⟩ ↦ hba ▸ ⟨hbJ, hbz⟩, fun ⟨haJ, haz⟩ ↦ ⟨a, haJ, haz, rfl⟩⟩
    rw [himg, ← hJ.eq_sSup z]
  right_inv c := by
    apply Concept.ext
    ext x
    change (x : L) ≤ sSup ((Subtype.val : J → L) '' c.extent) ↔ x ∈ c.extent
    refine ⟨fun h ↦ ?_, fun hx ↦ le_sSup (mem_image_of_mem Subtype.val hx)⟩
    rw [sSup_extent_eq_sInf_intent hM c] at h
    rw [← c.lowerPolar_intent]
    intro y hy
    exact h.trans (sInf_le (mem_image_of_mem Subtype.val hy))
  map_rel_iff' {a b} := by
    change {x : J | (x : L) ≤ a} ⊆ {x : J | (x : L) ≤ b} ↔ a ≤ b
    refine ⟨fun h ↦ (hJ.le_iff).2 fun x hxJ hxa ↦ h (a := ⟨x, hxJ⟩) hxa,
      fun hab _ hxa ↦ hxa.trans hab⟩

/-- Definitional unfolding of `Concept.orderIsoOfSupDenseInfDense`. -/
theorem orderIsoOfSupDenseInfDense_def (hJ : IsSupDense J) (hM : IsInfDense M) (z : L) :
    orderIsoOfSupDenseInfDense hJ hM z =
      ⟨{x : J | (x : L) ≤ z}, {y : M | z ≤ (y : L)},
        upperPolar_subtype_le_eq hJ z, lowerPolar_subtype_le_eq hM z⟩ := rfl

@[simp, grind =]
theorem orderIsoOfSupDenseInfDense_apply_extent (hJ : IsSupDense J) (hM : IsInfDense M) (z : L) :
    (orderIsoOfSupDenseInfDense hJ hM z).extent = {x : J | (x : L) ≤ z} := rfl

@[simp, grind =]
theorem orderIsoOfSupDenseInfDense_apply_intent (hJ : IsSupDense J) (hM : IsInfDense M) (z : L) :
    (orderIsoOfSupDenseInfDense hJ hM z).intent = {y : M | z ≤ (y : L)} := rfl

@[simp, grind =]
theorem orderIsoOfSupDenseInfDense_symm_apply (hJ : IsSupDense J) (hM : IsInfDense M)
    (c : Concept J M (fun x y ↦ (x : L) ≤ (y : L))) :
    (orderIsoOfSupDenseInfDense hJ hM).symm c = sSup ((Subtype.val : J → L) '' c.extent) := rfl

/-- The inverse of `Concept.orderIsoOfSupDenseInfDense` also equals the infimum of the intent. -/
theorem orderIsoOfSupDenseInfDense_symm_apply_eq_sInf (hJ : IsSupDense J) (hM : IsInfDense M)
    (c : Concept J M (fun x y ↦ (x : L) ≤ (y : L))) :
    (orderIsoOfSupDenseInfDense hJ hM).symm c = sInf ((Subtype.val : M → L) '' c.intent) :=
  sSup_extent_eq_sInf_intent hM c

end SupInfDenseReconstruction

/-! ### Context isomorphisms and reduced formal contexts -/

section ContextIso

variable {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Type*}
variable {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop} {r₃ : X₃ → Y₃ → Prop}

private lemma upperPolar_image_equiv (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (hr : ∀ x y, r₁ x y ↔ r₂ (eX x) (eY y)) (s : Set X₁) :
    upperPolar r₂ (eX '' s) = eY '' upperPolar r₁ s := by
  ext y₂
  obtain ⟨y₁, rfl⟩ := eY.surjective y₂
  simp only [mem_upperPolar_iff, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun h ↦ ⟨y₁, fun x hx ↦ (hr x y₁).2 (h x hx), rfl⟩, ?_⟩
  rintro ⟨y₁', hy₁', hy⟩
  have hEq : y₁' = y₁ := eY.injective hy
  subst hEq
  exact fun x hx ↦ (hr x y₁').1 (hy₁' hx)

private lemma lowerPolar_image_equiv (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (hr : ∀ x y, r₁ x y ↔ r₂ (eX x) (eY y)) (t : Set Y₁) :
    lowerPolar r₂ (eY '' t) = eX '' lowerPolar r₁ t := by
  ext x₂
  obtain ⟨x₁, rfl⟩ := eX.surjective x₂
  simp only [mem_lowerPolar_iff, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun h ↦ ⟨x₁, fun y hy ↦ (hr x₁ y).2 (h y hy), rfl⟩, ?_⟩
  rintro ⟨x₁', hx₁', hx⟩
  have hEq : x₁' = x₁ := eX.injective hx
  subst hEq
  exact fun y hy ↦ (hr x₁' y).1 (hx₁' hy)

private lemma upperPolar_image_equiv_symm (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (hr : ∀ x y, r₁ x y ↔ r₂ (eX x) (eY y)) (s : Set X₂) :
    upperPolar r₁ (eX.symm '' s) = eY.symm '' upperPolar r₂ s := by
  refine upperPolar_image_equiv eX.symm eY.symm ?_ s
  intro x y
  simpa only [Equiv.apply_symm_apply] using (hr (eX.symm x) (eY.symm y)).symm

private lemma lowerPolar_image_equiv_symm (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (hr : ∀ x y, r₁ x y ↔ r₂ (eX x) (eY y)) (t : Set Y₂) :
    lowerPolar r₁ (eY.symm '' t) = eX.symm '' lowerPolar r₂ t := by
  refine lowerPolar_image_equiv eX.symm eY.symm ?_ t
  intro x y
  simpa only [Equiv.apply_symm_apply] using (hr (eX.symm x) (eY.symm y)).symm

/-- A context isomorphism `(eX, eY)` satisfying `r₁ x y ↔ r₂ (eX x) (eY y)` induces a
canonical order isomorphism `Concept X₁ Y₁ r₁ ≃o Concept X₂ Y₂ r₂`. -/
def orderIsoCongr (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (hr : ∀ x y, r₁ x y ↔ r₂ (eX x) (eY y)) :
    Concept X₁ Y₁ r₁ ≃o Concept X₂ Y₂ r₂ where
  toFun c :=
    { extent := eX '' c.extent
      intent := eY '' c.intent
      upperPolar_extent := by rw [upperPolar_image_equiv eX eY hr, c.upperPolar_extent]
      lowerPolar_intent := by rw [lowerPolar_image_equiv eX eY hr, c.lowerPolar_intent] }
  invFun d :=
    { extent := eX.symm '' d.extent
      intent := eY.symm '' d.intent
      upperPolar_extent := by rw [upperPolar_image_equiv_symm eX eY hr, d.upperPolar_extent]
      lowerPolar_intent := by rw [lowerPolar_image_equiv_symm eX eY hr, d.lowerPolar_intent] }
  left_inv c := by
    apply Concept.ext
    change eX.symm '' (eX '' c.extent) = c.extent
    simp [image_image]
  right_inv d := by
    apply Concept.ext
    change eX '' (eX.symm '' d.extent) = d.extent
    simp [image_image]
  map_rel_iff' {c d} := by
    change eX '' c.extent ⊆ eX '' d.extent ↔ c.extent ⊆ d.extent
    exact image_subset_image_iff eX.injective

/-- Definitional unfolding of `Concept.orderIsoCongr`. -/
theorem orderIsoCongr_def (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (hr : ∀ x y, r₁ x y ↔ r₂ (eX x) (eY y)) (c : Concept X₁ Y₁ r₁) :
    orderIsoCongr eX eY hr c =
      ⟨eX '' c.extent, eY '' c.intent,
        by rw [upperPolar_image_equiv eX eY hr, c.upperPolar_extent],
        by rw [lowerPolar_image_equiv eX eY hr, c.lowerPolar_intent]⟩ := rfl

@[simp, grind =]
theorem orderIsoCongr_apply_extent (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (hr : ∀ x y, r₁ x y ↔ r₂ (eX x) (eY y)) (c : Concept X₁ Y₁ r₁) :
    (orderIsoCongr eX eY hr c).extent = eX '' c.extent := rfl

@[simp, grind =]
theorem orderIsoCongr_apply_intent (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (hr : ∀ x y, r₁ x y ↔ r₂ (eX x) (eY y)) (c : Concept X₁ Y₁ r₁) :
    (orderIsoCongr eX eY hr c).intent = eY '' c.intent := rfl

/-- The inverse of `Concept.orderIsoCongr` maps extents by `eX.symm` and intents by `eY.symm`. -/
theorem orderIsoCongr_symm_apply (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (hr : ∀ x y, r₁ x y ↔ r₂ (eX x) (eY y)) (d : Concept X₂ Y₂ r₂) :
    (orderIsoCongr eX eY hr).symm d =
      ⟨eX.symm '' d.extent, eY.symm '' d.intent,
        by rw [upperPolar_image_equiv_symm eX eY hr, d.upperPolar_extent],
        by rw [lowerPolar_image_equiv_symm eX eY hr, d.lowerPolar_intent]⟩ := rfl

@[simp, grind =]
theorem orderIsoCongr_symm_apply_extent (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (hr : ∀ x y, r₁ x y ↔ r₂ (eX x) (eY y)) (d : Concept X₂ Y₂ r₂) :
    ((orderIsoCongr eX eY hr).symm d).extent = eX.symm '' d.extent := rfl

@[simp, grind =]
theorem orderIsoCongr_symm_apply_intent (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (hr : ∀ x y, r₁ x y ↔ r₂ (eX x) (eY y)) (d : Concept X₂ Y₂ r₂) :
    ((orderIsoCongr eX eY hr).symm d).intent = eY.symm '' d.intent := rfl

@[simp, grind =]
theorem orderIsoCongr_refl (r : X₁ → Y₁ → Prop) :
    orderIsoCongr (Equiv.refl X₁) (Equiv.refl Y₁) (fun _ _ ↦ Iff.rfl) =
      OrderIso.refl (Concept X₁ Y₁ r) := by
  ext c x
  change x ∈ Equiv.refl X₁ '' c.extent ↔ x ∈ c.extent
  simp

/-- Composition of context isomorphisms respects `Concept.orderIsoCongr`. -/
theorem orderIsoCongr_trans (eX₁ : X₁ ≃ X₂) (eY₁ : Y₁ ≃ Y₂)
    (hr₁ : ∀ x y, r₁ x y ↔ r₂ (eX₁ x) (eY₁ y))
    (eX₂ : X₂ ≃ X₃) (eY₂ : Y₂ ≃ Y₃)
    (hr₂ : ∀ x y, r₂ x y ↔ r₃ (eX₂ x) (eY₂ y)) :
    (orderIsoCongr eX₁ eY₁ hr₁).trans (orderIsoCongr eX₂ eY₂ hr₂) =
      orderIsoCongr (eX₁.trans eX₂) (eY₁.trans eY₂)
        (fun x y ↦ (hr₁ x y).trans (hr₂ (eX₁ x) (eY₁ y))) := by
  ext c z
  simp [image_image]

end ContextIso

section ReducedContext

variable {X Y : Type*} (r : X → Y → Prop)

/-- An object `x : X` is reducible in the formal context `r : X → Y → Prop` if its
upper polar equals the upper polar of some set `S : Set X` not containing `x`. -/
def IsObjectReducible (x : X) : Prop :=
  ∃ S : Set X, x ∉ S ∧ upperPolar r {x} = upperPolar r S

/-- An attribute `y : Y` is reducible in the formal context `r : X → Y → Prop` if its
lower polar equals the lower polar of some set `T : Set Y` not containing `y`. -/
def IsAttributeReducible (y : Y) : Prop :=
  ∃ T : Set Y, y ∉ T ∧ lowerPolar r {y} = lowerPolar r T

/-- A formal context `r : X → Y → Prop` is reduced if no object is reducible and no
attribute is reducible. -/
def IsReduced : Prop :=
  (∀ x : X, ¬ IsObjectReducible r x) ∧ (∀ y : Y, ¬ IsAttributeReducible r y)

/-- Definitional unfolding of `Concept.IsObjectReducible`. -/
theorem isObjectReducible_def (x : X) :
    IsObjectReducible r x = ∃ S : Set X, x ∉ S ∧ upperPolar r {x} = upperPolar r S := rfl

/-- Definitional unfolding of `Concept.IsAttributeReducible`. -/
theorem isAttributeReducible_def (y : Y) :
    IsAttributeReducible r y = ∃ T : Set Y, y ∉ T ∧ lowerPolar r {y} = lowerPolar r T := rfl

/-- Definitional unfolding of `Concept.IsReduced`. -/
theorem isReduced_def :
    IsReduced r =
      ((∀ x : X, ¬ IsObjectReducible r x) ∧ (∀ y : Y, ¬ IsAttributeReducible r y)) := rfl

/-- Definitional equivalence for `Concept.IsObjectReducible`. -/
theorem isObjectReducible_iff {x : X} :
    IsObjectReducible r x ↔ ∃ S : Set X, x ∉ S ∧ upperPolar r {x} = upperPolar r S := Iff.rfl

/-- Definitional equivalence for `Concept.IsAttributeReducible`. -/
theorem isAttributeReducible_iff {y : Y} :
    IsAttributeReducible r y ↔ ∃ T : Set Y, y ∉ T ∧ lowerPolar r {y} = lowerPolar r T := Iff.rfl

/-- Definitional equivalence for `Concept.IsReduced`. -/
theorem isReduced_iff :
    IsReduced r ↔
      (∀ x : X, ¬ IsObjectReducible r x) ∧ (∀ y : Y, ¬ IsAttributeReducible r y) := Iff.rfl

@[simp]
theorem isObjectReducible_swap_iff {y : Y} :
    IsObjectReducible (Function.swap r) y ↔ IsAttributeReducible r y := Iff.rfl

@[simp]
theorem isAttributeReducible_swap_iff {x : X} :
    IsAttributeReducible (Function.swap r) x ↔ IsObjectReducible r x := Iff.rfl

@[simp]
theorem isReduced_swap_iff :
    IsReduced (Function.swap r) ↔ IsReduced r :=
  and_comm

/-- Reducedness is invariant under context isomorphism. -/
theorem isReduced_congr {X₁ Y₁ X₂ Y₂ : Type*} {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop}
    (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂) (hr : ∀ x y, r₁ x y ↔ r₂ (eX x) (eY y)) :
    IsReduced r₁ ↔ IsReduced r₂ := by
  have hobj : ∀ x₁, IsObjectReducible r₁ x₁ ↔ IsObjectReducible r₂ (eX x₁) := by
    intro x₁
    refine ⟨fun ⟨S, hxS, hpol⟩ ↦ ?_, fun ⟨S, hxS, hpol⟩ ↦ ?_⟩
    · refine ⟨eX '' S, fun h ↦ hxS (by simpa [eX.injective.mem_set_image] using h), ?_⟩
      rw [← image_singleton, upperPolar_image_equiv eX eY hr, hpol,
        ← upperPolar_image_equiv eX eY hr]
    · refine ⟨eX.symm '' S, fun h ↦ hxS ?_, ?_⟩
      · rcases h with ⟨x₂, hx₂, hx₂eq⟩
        rwa [← eX.apply_symm_apply x₂, hx₂eq] at hx₂
      · have hsing : ({x₁} : Set X₁) = eX.symm '' {eX x₁} := by
          ext z; simp [eq_comm]
        rw [hsing, upperPolar_image_equiv_symm eX eY hr, hpol,
          ← upperPolar_image_equiv_symm eX eY hr]
  have hatt : ∀ y₁, IsAttributeReducible r₁ y₁ ↔ IsAttributeReducible r₂ (eY y₁) := by
    intro y₁
    refine ⟨fun ⟨T, hyT, hpol⟩ ↦ ?_, fun ⟨T, hyT, hpol⟩ ↦ ?_⟩
    · refine ⟨eY '' T, fun h ↦ hyT (by simpa [eY.injective.mem_set_image] using h), ?_⟩
      rw [← image_singleton, lowerPolar_image_equiv eX eY hr, hpol,
        ← lowerPolar_image_equiv eX eY hr]
    · refine ⟨eY.symm '' T, fun h ↦ hyT ?_, ?_⟩
      · rcases h with ⟨y₂, hy₂, hy₂eq⟩
        rwa [← eY.apply_symm_apply y₂, hy₂eq] at hy₂
      · have hsing : ({y₁} : Set Y₁) = eY.symm '' {eY y₁} := by
          ext z; simp [eq_comm]
        rw [hsing, lowerPolar_image_equiv_symm eX eY hr, hpol,
          ← lowerPolar_image_equiv_symm eX eY hr]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun x₂ ↦ ?_, fun y₂ ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun x₁ ↦ (hobj x₁).not.2 (h₁ (eX x₁)),
      fun y₁ ↦ (hatt y₁).not.2 (h₂ (eY y₁))⟩⟩
  · obtain ⟨x₁, rfl⟩ := eX.surjective x₂
    exact (hobj x₁).not.1 (h₁ x₁)
  · obtain ⟨y₁, rfl⟩ := eY.surjective y₂
    exact (hatt y₁).not.1 (h₂ y₁)

variable {r}

private lemma sSup_ofObject_eq (s : Set X) :
    sSup (ofObject r '' s) = ofObjects r s := by
  apply Concept.ext'
  ext y
  simp only [intent_sSup, intent_ofObjects, mem_iInter, mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, mem_upperPolar_iff, mem_singleton_iff, forall_eq]

private lemma sInf_ofAttribute_eq (t : Set Y) :
    sInf (ofAttribute r '' t) = ofAttributes r t := by
  apply Concept.ext
  ext x
  simp only [extent_sInf, extent_ofAttributes, mem_iInter, mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, mem_lowerPolar_iff, mem_singleton_iff, forall_eq]

private lemma eq_sSup_ofObject (c : Concept X Y r) :
    c = sSup (ofObject r '' c.extent) := by
  rw [sSup_ofObject_eq, ofObjects_extent]

private lemma eq_sInf_ofAttribute (c : Concept X Y r) :
    c = sInf (ofAttribute r '' c.intent) := by
  rw [sInf_ofAttribute_eq, ofAttributes_intent]

/-- Every completely join-irreducible concept is an object concept `ofObject r x`. -/
theorem exists_ofObject_of_completeSupIrred {c : Concept X Y r} (hc : CompleteSupIrred c) :
    ∃ x : X, ofObject r x = c := by
  have hmem : c ∈ ofObject r '' c.extent := hc _ (eq_sSup_ofObject c)
  rcases hmem with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- Every completely meet-irreducible concept is an attribute concept `ofAttribute r y`. -/
theorem exists_ofAttribute_of_completeInfIrred {c : Concept X Y r} (hc : CompleteInfIrred c) :
    ∃ y : Y, ofAttribute r y = c := by
  have hmem : c ∈ ofAttribute r '' c.intent := hc _ (eq_sInf_ofAttribute c)
  rcases hmem with ⟨y, _, hy⟩
  exact ⟨y, hy⟩

/-- An object `x : X` is irreducible (`¬ IsObjectReducible r x`) if and only if its object
concept `ofObject r x` is completely join-irreducible and uniquely generated by `x`. -/
theorem completeSupIrred_ofObject_iff (r : X → Y → Prop) (x : X) :
    ¬ IsObjectReducible r x ↔
      CompleteSupIrred (ofObject r x) ∧ ∀ x' : X, ofObject r x' = ofObject r x → x' = x := by
  refine ⟨fun hnot ↦ ⟨fun K hK ↦ ?_, fun x' hx' ↦ ?_⟩, fun ⟨hirr, hinj⟩ hred ↦ ?_⟩
  · let S : Set X := {z : X | ∃ c ∈ K, z ∈ c.extent}
    have hpol : upperPolar r {x} = upperPolar r S := by
      have hintent : (ofObject r x).intent = (sSup K).intent := congrArg Concept.intent hK
      simp only [intent_ofObjects, intent_sSup] at hintent
      rw [hintent]
      ext y
      simp only [mem_iInter, mem_upperPolar_iff, mem_ofPred_eq, S]
      refine ⟨fun hy z ⟨c, hcK, hzc⟩ ↦ c.rel_extent_intent hzc (hy c hcK), fun hy c hcK ↦ ?_⟩
      rw [← c.upperPolar_extent]
      exact fun z hzc ↦ hy ⟨c, hcK, hzc⟩
    have hxS : x ∈ S := by
      by_contra hxnot
      exact hnot ⟨S, hxnot, hpol⟩
    rcases hxS with ⟨c, hcK, hxc⟩
    have hle₁ : ofObject r x ≤ c := ofObjects_le_iff.2 (singleton_subset_iff.2 hxc)
    have hle₂ : c ≤ ofObject r x := hK ▸ le_sSup hcK
    rwa [le_antisymm hle₁ hle₂]
  · by_contra hne
    refine hnot ⟨{x'}, by simpa [eq_comm] using hne, ?_⟩
    exact (congrArg Concept.intent hx').symm
  · rcases hred with ⟨S, hxS, hpol⟩
    have heq : ofObject r x = sSup (ofObject r '' S) := by
      rw [sSup_ofObject_eq]
      apply Concept.ext'
      exact hpol
    have hmem : ofObject r x ∈ ofObject r '' S := hirr _ heq
    rcases hmem with ⟨x', hx'S, hx'eq⟩
    exact hxS (hinj x' hx'eq ▸ hx'S)

/-- Dual characterization for attributes: `¬ IsAttributeReducible r y` holds if and only if
`ofAttribute r y` is completely meet-irreducible and uniquely generated by `y`. -/
theorem completeInfIrred_ofAttribute_iff (r : X → Y → Prop) (y : Y) :
    ¬ IsAttributeReducible r y ↔
      CompleteInfIrred (ofAttribute r y) ∧
        ∀ y' : Y, ofAttribute r y' = ofAttribute r y → y' = y := by
  have h := completeSupIrred_ofObject_iff (Function.swap r) y
  rw [isObjectReducible_swap_iff] at h
  rw [h]
  have hswap : ∀ y' : Y,
      ofObject (Function.swap r) y' = (Concept.swapEquiv (r := r)) (toDual (ofAttribute r y')) :=
    fun _ ↦ Concept.ext rfl
  refine and_congr ?_ ?_
  · rw [hswap y, OrderIso.completeSupIrred_iff, completeSupIrred_toDual]
  · refine forall_congr' fun y' ↦ ?_
    rw [hswap y', hswap y]
    exact ⟨fun h' heq ↦ h' (congrArg (fun c ↦ Concept.swapEquiv (toDual c)) heq),
      fun h' heq ↦ h' (toDual.injective (Concept.swapEquiv.injective heq))⟩

/-- In a reduced formal context `r : X → Y → Prop`, `Concept.ofObject r` restricts to a
bijection between `X` and the completely join-irreducible concepts of `r`. -/
noncomputable def equivCompleteSupIrredOfIsReduced (r : X → Y → Prop) (hr : IsReduced r) :
    X ≃ {c : Concept X Y r // CompleteSupIrred c} :=
  Equiv.ofBijective
    (fun x ↦ ⟨ofObject r x, ((completeSupIrred_ofObject_iff r x).1 (hr.1 x)).1⟩)
    ⟨fun x₁ x₂ h ↦ ((completeSupIrred_ofObject_iff r x₂).1 (hr.1 x₂)).2 x₁
        (congrArg Subtype.val h),
      fun ⟨c, hc⟩ ↦ by
        obtain ⟨x, hx⟩ := exists_ofObject_of_completeSupIrred hc
        exact ⟨x, Subtype.ext hx⟩⟩

/-- Definitional unfolding of `Concept.equivCompleteSupIrredOfIsReduced`. -/
theorem equivCompleteSupIrredOfIsReduced_def (r : X → Y → Prop) (hr : IsReduced r) (x : X) :
    equivCompleteSupIrredOfIsReduced r hr x =
      ⟨ofObject r x, ((completeSupIrred_ofObject_iff r x).1 (hr.1 x)).1⟩ := rfl

@[simp, grind =]
theorem equivCompleteSupIrredOfIsReduced_apply (r : X → Y → Prop) (hr : IsReduced r) (x : X) :
    (equivCompleteSupIrredOfIsReduced r hr x : Concept X Y r) = ofObject r x := rfl

/-- In a reduced formal context `r : X → Y → Prop`, `Concept.ofAttribute r` restricts to a
bijection between `Y` and the completely meet-irreducible concepts of `r`. -/
noncomputable def equivCompleteInfIrredOfIsReduced (r : X → Y → Prop) (hr : IsReduced r) :
    Y ≃ {c : Concept X Y r // CompleteInfIrred c} :=
  Equiv.ofBijective
    (fun y ↦ ⟨ofAttribute r y, ((completeInfIrred_ofAttribute_iff r y).1 (hr.2 y)).1⟩)
    ⟨fun y₁ y₂ h ↦ ((completeInfIrred_ofAttribute_iff r y₂).1 (hr.2 y₂)).2 y₁
        (congrArg Subtype.val h),
      fun ⟨c, hc⟩ ↦ by
        obtain ⟨y, hy⟩ := exists_ofAttribute_of_completeInfIrred hc
        exact ⟨y, Subtype.ext hy⟩⟩

/-- Definitional unfolding of `Concept.equivCompleteInfIrredOfIsReduced`. -/
theorem equivCompleteInfIrredOfIsReduced_def (r : X → Y → Prop) (hr : IsReduced r) (y : Y) :
    equivCompleteInfIrredOfIsReduced r hr y =
      ⟨ofAttribute r y, ((completeInfIrred_ofAttribute_iff r y).1 (hr.2 y)).1⟩ := rfl

@[simp, grind =]
theorem equivCompleteInfIrredOfIsReduced_apply (r : X → Y → Prop) (hr : IsReduced r) (y : Y) :
    (equivCompleteInfIrredOfIsReduced r hr y : Concept X Y r) = ofAttribute r y := rfl

end ReducedContext

/-! ### Wille's Fundamental Theorem of Formal Concept Analysis (Part II) -/

section WilleFundamentalTheorem

variable {L : Type*} [CompleteLattice L]

/-- **Wille's Fundamental Theorem of Formal Concept Analysis (Part II, reconstruction)**:
if the completely join-irreducible elements of `L` are join-dense and the completely
meet-irreducible elements are meet-dense, then `L` is canonically order-isomorphic to the
concept lattice of `({x : L // CompleteSupIrred x}, {y : L // CompleteInfIrred y}, ≤)`. -/
def orderIsoOfCompleteIrred
    (hJ : IsSupDense {x : L | CompleteSupIrred x})
    (hM : IsInfDense {y : L | CompleteInfIrred y}) :
    L ≃o Concept {x : L // CompleteSupIrred x} {y : L // CompleteInfIrred y}
      (fun x y ↦ (x : L) ≤ (y : L)) :=
  orderIsoOfSupDenseInfDense hJ hM

/-- Definitional unfolding of `Concept.orderIsoOfCompleteIrred`. -/
theorem orderIsoOfCompleteIrred_def
    (hJ : IsSupDense {x : L | CompleteSupIrred x})
    (hM : IsInfDense {y : L | CompleteInfIrred y}) :
    orderIsoOfCompleteIrred hJ hM = orderIsoOfSupDenseInfDense hJ hM := rfl

@[simp, grind =]
theorem orderIsoOfCompleteIrred_apply_extent
    (hJ : IsSupDense {x : L | CompleteSupIrred x})
    (hM : IsInfDense {y : L | CompleteInfIrred y}) (z : L) :
    (orderIsoOfCompleteIrred hJ hM z).extent = {x : {x : L // CompleteSupIrred x} | (x : L) ≤ z} :=
  rfl

@[simp, grind =]
theorem orderIsoOfCompleteIrred_apply_intent
    (hJ : IsSupDense {x : L | CompleteSupIrred x})
    (hM : IsInfDense {y : L | CompleteInfIrred y}) (z : L) :
    (orderIsoOfCompleteIrred hJ hM z).intent = {y : {y : L // CompleteInfIrred y} | z ≤ (y : L)} :=
  rfl

@[simp, grind =]
theorem orderIsoOfCompleteIrred_symm_apply
    (hJ : IsSupDense {x : L | CompleteSupIrred x})
    (hM : IsInfDense {y : L | CompleteInfIrred y})
    (c : Concept {x : L // CompleteSupIrred x} {y : L // CompleteInfIrred y}
      (fun x y ↦ (x : L) ≤ (y : L))) :
    (orderIsoOfCompleteIrred hJ hM).symm c =
      sSup ((Subtype.val : {x : L // CompleteSupIrred x} → L) '' c.extent) := rfl

/-- The inverse of `Concept.orderIsoOfCompleteIrred` also equals the infimum of the intent. -/
theorem orderIsoOfCompleteIrred_symm_apply_eq_sInf
    (hJ : IsSupDense {x : L | CompleteSupIrred x})
    (hM : IsInfDense {y : L | CompleteInfIrred y})
    (c : Concept {x : L // CompleteSupIrred x} {y : L // CompleteInfIrred y}
      (fun x y ↦ (x : L) ≤ (y : L))) :
    (orderIsoOfCompleteIrred hJ hM).symm c =
      sInf ((Subtype.val : {y : L // CompleteInfIrred y} → L) '' c.intent) :=
  orderIsoOfSupDenseInfDense_symm_apply_eq_sInf hJ hM c

/-- The canonical context `({x : L // CompleteSupIrred x}, {y : L // CompleteInfIrred y}, ≤)`
is reduced whenever the complete join-irreducibles are join-dense and the complete
meet-irreducibles are meet-dense. -/
theorem isReduced_completeIrred
    (hJ : IsSupDense {x : L | CompleteSupIrred x})
    (hM : IsInfDense {y : L | CompleteInfIrred y}) :
    IsReduced (fun (x : {x : L // CompleteSupIrred x}) (y : {y : L // CompleteInfIrred y}) ↦
      (x : L) ≤ (y : L)) := by
  let rIrred : {x : L // CompleteSupIrred x} → {y : L // CompleteInfIrred y} → Prop :=
    fun x y ↦ (x : L) ≤ (y : L)
  refine ⟨fun x ⟨S, hxS, hpol⟩ ↦ ?_, fun y ⟨T, hyT, hpol⟩ ↦ ?_⟩
  · have hEq : (x : L) = sSup ((Subtype.val : {a : L // CompleteSupIrred a} → L) '' S) := by
      refine le_antisymm ?_ ?_
      · refine (hM.le_iff).2 fun m hm hbound ↦ ?_
        have hm' : (⟨m, hm⟩ : {y : L // CompleteInfIrred y}) ∈ upperPolar rIrred S :=
          fun a ha ↦ (le_sSup (mem_image_of_mem Subtype.val ha)).trans hbound
        rw [← hpol, mem_upperPolar_singleton] at hm'
        exact hm'
      · refine sSup_le ?_
        rintro _ ⟨a, ha, rfl⟩
        refine (hM.le_iff).2 fun m hm hxm ↦ ?_
        have hm' : (⟨m, hm⟩ : {y : L // CompleteInfIrred y}) ∈ upperPolar rIrred {x} :=
          (mem_upperPolar_singleton rIrred).2 hxm
        rw [hpol] at hm'
        exact hm' ha
    have hmem : (x : L) ∈ (Subtype.val : {a : L // CompleteSupIrred a} → L) '' S :=
      x.property _ hEq
    rcases hmem with ⟨a, ha, hax⟩
    exact hxS (Subtype.ext hax ▸ ha)
  · have hEq : (y : L) = sInf ((Subtype.val : {b : L // CompleteInfIrred b} → L) '' T) := by
      refine le_antisymm ?_ ?_
      · refine le_sInf ?_
        rintro _ ⟨b, hb, rfl⟩
        refine (hJ.le_iff).2 fun j hj hjy ↦ ?_
        have hj' : (⟨j, hj⟩ : {x : L // CompleteSupIrred x}) ∈ lowerPolar rIrred {y} :=
          (mem_lowerPolar_singleton rIrred).2 hjy
        rw [hpol] at hj'
        exact hj' hb
      · refine (hJ.le_iff).2 fun j hj hbound ↦ ?_
        have hj' : (⟨j, hj⟩ : {x : L // CompleteSupIrred x}) ∈ lowerPolar rIrred T :=
          fun b hb ↦ hbound.trans (sInf_le (mem_image_of_mem Subtype.val hb))
        rw [← hpol, mem_lowerPolar_singleton] at hj'
        exact hj'
    have hmem : (y : L) ∈ (Subtype.val : {b : L // CompleteInfIrred b} → L) '' T :=
      y.property _ hEq
    rcases hmem with ⟨b, hb, hby⟩
    exact hyT (Subtype.ext hby ▸ hb)

/-- **Uniqueness of reduced formal contexts**: if two reduced contexts `r₁` and `r₂` have
order-isomorphic concept lattices, then they are isomorphic as formal contexts. -/
theorem exists_equiv_of_isReduced_orderIso {X₁ Y₁ X₂ Y₂ : Type*}
    {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop}
    (hr₁ : IsReduced r₁) (hr₂ : IsReduced r₂)
    (e : Concept X₁ Y₁ r₁ ≃o Concept X₂ Y₂ r₂) :
    ∃ (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂), ∀ x y, r₁ x y ↔ r₂ (eX x) (eY y) := by
  let eSup : {c : Concept X₁ Y₁ r₁ // CompleteSupIrred c} ≃
      {d : Concept X₂ Y₂ r₂ // CompleteSupIrred d} :=
    { toFun := fun c ↦ ⟨e c.val, e.completeSupIrred_iff.2 c.property⟩
      invFun := fun d ↦ ⟨e.symm d.val, (e.completeSupIrred_iff.1 (by simpa using d.property))⟩
      left_inv := fun c ↦ Subtype.ext (e.symm_apply_apply c.val)
      right_inv := fun d ↦ Subtype.ext (e.apply_symm_apply d.val) }
  let eInf : {c : Concept X₁ Y₁ r₁ // CompleteInfIrred c} ≃
      {d : Concept X₂ Y₂ r₂ // CompleteInfIrred d} :=
    { toFun := fun c ↦ ⟨e c.val, e.completeInfIrred_iff.2 c.property⟩
      invFun := fun d ↦ ⟨e.symm d.val, (e.completeInfIrred_iff.1 (by simpa using d.property))⟩
      left_inv := fun c ↦ Subtype.ext (e.symm_apply_apply c.val)
      right_inv := fun d ↦ Subtype.ext (e.apply_symm_apply d.val) }
  let eX : X₁ ≃ X₂ :=
    ((equivCompleteSupIrredOfIsReduced r₁ hr₁).trans eSup).trans
      (equivCompleteSupIrredOfIsReduced r₂ hr₂).symm
  let eY : Y₁ ≃ Y₂ :=
    ((equivCompleteInfIrredOfIsReduced r₁ hr₁).trans eInf).trans
      (equivCompleteInfIrredOfIsReduced r₂ hr₂).symm
  refine ⟨eX, eY, fun x y ↦ ?_⟩
  have hx : ofObject r₂ (eX x) = e (ofObject r₁ x) := by
    have h := (equivCompleteSupIrredOfIsReduced r₂ hr₂).apply_symm_apply
      (eSup (equivCompleteSupIrredOfIsReduced r₁ hr₁ x))
    exact congrArg Subtype.val h
  have hy : ofAttribute r₂ (eY y) = e (ofAttribute r₁ y) := by
    have h := (equivCompleteInfIrredOfIsReduced r₂ hr₂).apply_symm_apply
      (eInf (equivCompleteInfIrredOfIsReduced r₁ hr₁ y))
    exact congrArg Subtype.val h
  rw [← ofObject_le_ofAttribute_iff (r := r₁), ← ofObject_le_ofAttribute_iff (r := r₂),
    hx, hy, e.le_iff_le]

/-- Every reduced formal context whose concept lattice is order-isomorphic to a complete
lattice `L` (with join-dense complete join-irreducibles and meet-dense complete
meet-irreducibles) is isomorphic to the canonical irreducible context of `L`. -/
theorem exists_equiv_completeIrred_of_isReduced {X Y : Type*} {r : X → Y → Prop}
    (hJ : IsSupDense {x : L | CompleteSupIrred x})
    (hM : IsInfDense {y : L | CompleteInfIrred y})
    (hr : IsReduced r) (e : L ≃o Concept X Y r) :
    ∃ (eX : {x : L // CompleteSupIrred x} ≃ X) (eY : {y : L // CompleteInfIrred y} ≃ Y),
      ∀ (x : {x : L // CompleteSupIrred x}) (y : {y : L // CompleteInfIrred y}),
        (x : L) ≤ (y : L) ↔ r (eX x) (eY y) :=
  exists_equiv_of_isReduced_orderIso (isReduced_completeIrred hJ hM) hr
    ((orderIsoOfCompleteIrred hJ hM).symm.trans e)

end WilleFundamentalTheorem

end Concept

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive witness: `1 : Fin 2` is completely join-irreducible in `Fin 2`. -/
theorem completeSupIrred_fin2_one : CompleteSupIrred (1 : Fin 2) := by
  rw [completeSupIrred_iff_sSup_lt]
  have hset : {y : Fin 2 | y < 1} = {0} := by
    ext y
    match y with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
  rw [hset, sSup_singleton]
  decide

/-- Negative witness: `0 : Fin 2` is not completely join-irreducible in `Fin 2`. -/
theorem not_completeSupIrred_fin2_zero : ¬ CompleteSupIrred (0 : Fin 2) :=
  fun h ↦ h.ne_bot rfl

/-- Positive witness: `0 : Fin 2` is completely meet-irreducible in `Fin 2`. -/
theorem completeInfIrred_fin2_zero : CompleteInfIrred (0 : Fin 2) := by
  rw [completeInfIrred_iff_lt_sInf]
  have hset : {y : Fin 2 | 0 < y} = {1} := by
    ext y
    match y with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
  rw [hset, sInf_singleton]
  decide

/-- Negative witness: `1 : Fin 2` is not completely meet-irreducible in `Fin 2`. -/
theorem not_completeInfIrred_fin2_one : ¬ CompleteInfIrred (1 : Fin 2) :=
  fun h ↦ h.ne_top rfl

/-- Positive witness in a nontrivial non-linear Boolean lattice: `{0}` is completely
join-irreducible in `Set (Fin 2)`. -/
theorem completeSupIrred_set_fin2_singleton : CompleteSupIrred ({(0 : Fin 2)} : Set (Fin 2)) := by
  rw [completeSupIrred_iff_sSup_lt]
  have hset : {s : Set (Fin 2) | s < {0}} = {∅} := by
    ext s
    simp only [mem_ofPred_eq, mem_singleton_iff, lt_iff_le_not_ge]
    refine ⟨fun ⟨hsub, hnot⟩ ↦ ?_, fun hs ↦ hs ▸ ⟨empty_subset _, fun h ↦ h (mem_singleton 0)⟩⟩
    by_contra hne
    obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hne
    have hx0 : x = 0 := hsub hx
    exact hnot (singleton_subset_iff.2 (hx0 ▸ hx))
  rw [hset, sSup_singleton]
  exact ssubset_iff_subset_ne.2 ⟨empty_subset _, (singleton_nonempty (0 : Fin 2)).ne_empty.symm⟩

/-- Negative witness in `Set (Fin 2)`: `univ` is not completely join-irreducible in `Set (Fin 2)`
because `univ = {0} ∪ {1}`. -/
theorem not_completeSupIrred_set_fin2_univ : ¬ CompleteSupIrred (univ : Set (Fin 2)) := by
  intro h
  have hunion : (univ : Set (Fin 2)) = sSup {{(0 : Fin 2)}, {(1 : Fin 2)}} := by
    rw [sSup_pair]
    ext x
    match x with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
  have hmem := h _ hunion
  rcases hmem with h0 | h1
  · have h10 : (1 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2)) := h0 ▸ mem_univ 1
    exact absurd h10 (by decide)
  · have h01 : (0 : Fin 2) ∈ ({(1 : Fin 2)} : Set (Fin 2)) := h1 ▸ mem_univ 0
    exact absurd h01 (by decide)

/-- Positive witness in `Set (Fin 2)`: `{0}ᶜ` is completely meet-irreducible in `Set (Fin 2)`. -/
theorem completeInfIrred_set_fin2_compl_singleton :
    CompleteInfIrred (({(0 : Fin 2)} : Set (Fin 2))ᶜ) := by
  rw [completeInfIrred_iff_lt_sInf]
  have hset : {s : Set (Fin 2) | ({(0 : Fin 2)} : Set (Fin 2))ᶜ < s} = {univ} := by
    ext s
    simp only [mem_ofPred_eq, mem_singleton_iff, lt_iff_le_not_ge]
    refine ⟨fun ⟨hsub, hnot⟩ ↦ ?_, fun hs ↦ hs ▸ ⟨subset_univ _, fun h ↦ by
      have h0 : (0 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2))ᶜ := h (mem_univ 0)
      exact h0 rfl⟩⟩
    have h0 : (0 : Fin 2) ∈ s := by
      by_contra h0
      refine hnot fun x hx ↦ ?_
      intro hx0
      exact h0 (hx0 ▸ hx)
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx0 : x = 0
    · exact hx0 ▸ h0
    · exact hsub hx0
  rw [hset, sInf_singleton]
  exact ssubset_iff_subset_ne.2 ⟨subset_univ _, fun h ↦ by
    have h0 : (0 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2))ᶜ := h.symm ▸ mem_univ 0
    exact h0 rfl⟩

/-- Negative witness in `Set (Fin 2)`: `∅` is not completely meet-irreducible in `Set (Fin 2)`
because `∅ = {0}ᶜ ∩ {1}ᶜ`. -/
theorem not_completeInfIrred_set_fin2_empty : ¬ CompleteInfIrred (∅ : Set (Fin 2)) := by
  intro h
  have hinter : (∅ : Set (Fin 2)) =
      sInf {({(0 : Fin 2)} : Set (Fin 2))ᶜ, ({(1 : Fin 2)} : Set (Fin 2))ᶜ} := by
    rw [sInf_pair]
    ext x
    match x with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
  have hmem := h _ hinter
  rcases hmem with h0 | h1
  · have h10 : (1 : Fin 2) ∈ (∅ : Set (Fin 2)) := h0.symm ▸ (by decide : (1 : Fin 2) ≠ 0)
    exact h10
  · have h01 : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := h1.symm ▸ (by decide : (0 : Fin 2) ≠ 1)
    exact h01

/-- Positive witness: the contranominal scale `(· ≠ · : Fin 2 → Fin 2 → Prop)` is a
reduced formal context on a nontrivial carrier. -/
theorem Concept.isReduced_ne_fin2 : Concept.IsReduced (fun x y : Fin 2 ↦ x ≠ y) := by
  have hside : ∀ x : Fin 2, ¬ Concept.IsObjectReducible (fun a b : Fin 2 ↦ a ≠ b) x := by
    intro x ⟨S, hxS, hpol⟩
    have hxmem : x ∈ upperPolar (fun a b : Fin 2 ↦ a ≠ b) S := by
      intro a ha
      exact fun hax ↦ hxS (hax ▸ ha)
    rw [← hpol, mem_upperPolar_singleton] at hxmem
    exact hxmem rfl
  refine ⟨hside, fun y hy ↦ hside y ?_⟩
  rcases hy with ⟨T, hyT, hpol⟩
  refine ⟨T, hyT, ?_⟩
  ext x
  have h := eq_iff_iff.mp (congrArg (fun s ↦ x ∈ s) hpol)
  simpa only [mem_upperPolar_singleton, mem_lowerPolar_singleton, mem_upperPolar_iff,
    mem_lowerPolar_iff, ne_comm] using h

/-- Negative witness: the full relation `(fun _ _ : Fin 2 ↦ True)` is not reduced on `Fin 2`. -/
theorem Concept.not_isReduced_top_fin2 : ¬ Concept.IsReduced (fun _ _ : Fin 2 ↦ True) := by
  intro h
  refine h.1 0 ⟨∅, notMem_empty 0, ?_⟩
  ext y
  simp [mem_upperPolar_iff]

end Witnesses
