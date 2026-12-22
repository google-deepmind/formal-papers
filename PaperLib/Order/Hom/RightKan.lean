module

public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Limits.Preorder

/-!
# Pointwise Right Kan Extensions on Preorders

This module develops monotone rectification and pointwise right Kan extensions of functions from a
subset `A : Set P` of a preordered type `P` into a complete lattice `L`, together with the
categorical bridge identifying this formula with Mathlib's `CategoryTheory.Functor.KanExtension`:

1. **Monotone rectification (`OrderHom.rectify`)**: given any function `F : A → L`, its monotone
   rectification `OrderHom.rectify A F : A →o L` sends `a' : A` to
   `⨅ a : {a : A // a'.1 ≤ a.1}, F a.1`. It is pointwise bounded by `F`, fixes every bundled
   monotone map `F : A →o L`, and is idempotent.
2. **Preorder right Kan extension (`OrderHom.preorderRightKan`)**: sends `p : P` to
   `⨅ a : {a : A // p ≤ a.1}, F a.1`. It is invariant under replacing `F` by `OrderHom.rectify A F`,
   agrees with `OrderHom.rectify A F` on `A`, and satisfies the right-Kan universal property
   `E ≤ preorderRightKan A F ↔ ∀ a : A, E a.1 ≤ F a` for all monotone `E : P →o L`.
3. **Categorical bridge**: when `F : A →o L` is monotone, viewing
   `ι := (OrderHom.Subtype.val (· ∈ A)).toFunctor : ↥A ⥤ P` and `F.toFunctor : ↥A ⥤ L` as
   functors between preorder categories, `OrderHom.preorderRightKanCounit A F` makes
   `(OrderHom.preorderRightKan A F).toFunctor` a pointwise right Kan extension of `F.toFunctor`
   along `ι` (hence a right Kan extension, witnessing `HasPointwiseRightKanExtension` and a
   canonical natural isomorphism `(OrderHom.preorderRightKan A F).toFunctor ≅
   ι.pointwiseRightKanExtension F.toFunctor`).

## Main declarations

- `OrderHom.rectify`, `OrderHom.rectify_def`, `OrderHom.rectify_apply`, `OrderHom.rectify_le`,
  `OrderHom.le_rectify_iff`, `OrderHom.le_rectify_of_monotone`, `OrderHom.rectify_eq_self`,
  `OrderHom.rectify_idempotent`.
- `OrderHom.preorderRightKan`, `OrderHom.preorderRightKan_def`, `OrderHom.preorderRightKan_apply`,
  `OrderHom.preorderRightKan_le_of_le`, `OrderHom.le_preorderRightKan_iff`,
  `OrderHom.preorderRightKan_rectify`, `OrderHom.preorderRightKan_eq_rectify_on`,
  `OrderHom.preorderRightKan_le_on`, `OrderHom.preorderRightKan_comp_subtype_val`,
  `OrderHom.hom_le_preorderRightKan_iff`, `OrderHom.hom_le_preorderRightKan_iff_comp_le`.
- `OrderHom.preorderRightKanCounit`, `OrderHom.preorderRightKanIsPointwiseRightKanExtension`,
  `OrderHom.preorderRightKan_isRightKanExtension`,
  `OrderHom.preorderRightKan_hasPointwiseRightKanExtension`,
  `OrderHom.preorderRightKanIsoPointwiseRightKanExtension`.

## References

* David C. Norris, *Dose-Escalation Trial Protocols that Extend Naturally to Admit Titration*,
  arXiv:2507.01370 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace OrderHom

section PreorderKan

variable {P L : Type*} [Preorder P] [CompleteLattice L]

/-- Monotone rectification of an arbitrary map `F : A → L` on a subset `A : Set P` into a
complete lattice `L`, sending `a' : A` to `⨅ a : {a : A // a'.1 ≤ a.1}, F a.1`. -/
def rectify (A : Set P) (F : A → L) : A →o L where
  toFun a' := ⨅ a : {a : A // a'.val ≤ a.val}, F a.val
  monotone' _ _ h :=
    le_iInf fun a ↦ iInf_le (fun b : {b : A // _ ≤ b.val} ↦ F b.val) ⟨a.val, h.trans a.property⟩

/-- Definitional unfolding of `OrderHom.rectify`. -/
theorem rectify_def (A : Set P) (F : A → L) :
    ⇑(rectify A F) = fun a' ↦ ⨅ a : {a : A // a'.val ≤ a.val}, F a.val :=
  rfl

/-- Evaluation of `OrderHom.rectify` at a point `a' : A`. -/
@[simp, grind =]
theorem rectify_apply (A : Set P) (F : A → L) (a' : A) :
    rectify A F a' = ⨅ a : {a : A // a'.val ≤ a.val}, F a.val :=
  rfl

/-- Monotone rectification is pointwise bounded above by `F`. -/
theorem rectify_le (A : Set P) (F : A → L) (a : A) : rectify A F a ≤ F a :=
  iInf_le (fun b : {b : A // a.val ≤ b.val} ↦ F b.val) ⟨a, le_rfl⟩

/-- An element `y : L` lies below `OrderHom.rectify A F a'` if and only if it lies below `F a`
for every `a : A` with `a'.1 ≤ a.1`. -/
theorem le_rectify_iff (A : Set P) (F : A → L) {y : L} {a' : A} :
    y ≤ rectify A F a' ↔ ∀ a : A, a'.val ≤ a.val → y ≤ F a :=
  ⟨fun h a ha ↦ h.trans (iInf_le (fun b : {b : A // a'.val ≤ b.val} ↦ F b.val) ⟨a, ha⟩),
    fun h ↦ le_iInf fun a ↦ h a.val a.property⟩

/-- Any monotone function `F : A → L` satisfies `F a ≤ OrderHom.rectify A F a` for all `a : A`. -/
theorem le_rectify_of_monotone (A : Set P) {F : A → L} (hF : Monotone F) (a : A) :
    F a ≤ rectify A F a :=
  le_iInf fun b ↦ hF b.property

/-- Monotone rectification fixes every bundled monotone map `F : A →o L`. -/
@[simp]
theorem rectify_eq_self (A : Set P) (F : A →o L) : rectify A F = F := by
  ext a
  exact (rectify_le A F a).antisymm (le_rectify_of_monotone A F.monotone a)

/-- Monotone rectification is idempotent. -/
theorem rectify_idempotent (A : Set P) (F : A → L) : rectify A (rectify A F) = rectify A F :=
  rectify_eq_self A (rectify A F)

/-- Pointwise right Kan extension of `F : A → L` along the inclusion `A ↪ P`, sending `p : P`
to `⨅ a : {a : A // p ≤ a.1}, F a.1`. -/
def preorderRightKan (A : Set P) (F : A → L) : P →o L where
  toFun p := ⨅ a : {a : A // p ≤ a.val}, F a.val
  monotone' _ _ h :=
    le_iInf fun a ↦ iInf_le (fun b : {b : A // _ ≤ b.val} ↦ F b.val) ⟨a.val, h.trans a.property⟩

/-- Definitional unfolding of `OrderHom.preorderRightKan`. -/
theorem preorderRightKan_def (A : Set P) (F : A → L) :
    ⇑(preorderRightKan A F) = fun p ↦ ⨅ a : {a : A // p ≤ a.val}, F a.val :=
  rfl

/-- Evaluation of `OrderHom.preorderRightKan` at a point `p : P`. -/
@[simp, grind =]
theorem preorderRightKan_apply (A : Set P) (F : A → L) (p : P) :
    preorderRightKan A F p = ⨅ a : {a : A // p ≤ a.val}, F a.val :=
  rfl

/-- `OrderHom.preorderRightKan A F p` is bounded above by `F a` whenever `p ≤ a.1`. -/
theorem preorderRightKan_le_of_le (A : Set P) (F : A → L) {p : P} {a : A} (h : p ≤ a.val) :
    preorderRightKan A F p ≤ F a :=
  iInf_le (fun b : {b : A // p ≤ b.val} ↦ F b.val) ⟨a, h⟩

/-- Pointwise universal property of `OrderHom.preorderRightKan`: `y ≤ preorderRightKan A F p`
if and only if `y ≤ F a` for all `a : A` with `p ≤ a.1`. -/
theorem le_preorderRightKan_iff (A : Set P) (F : A → L) {y : L} {p : P} :
    y ≤ preorderRightKan A F p ↔ ∀ a : A, p ≤ a.val → y ≤ F a :=
  ⟨fun h _ ha ↦ h.trans (preorderRightKan_le_of_le A F ha),
    fun h ↦ le_iInf fun a ↦ h a.val a.property⟩

/-- Replacing `F` by its monotone rectification `OrderHom.rectify A F` leaves
`OrderHom.preorderRightKan` unchanged. -/
@[simp]
theorem preorderRightKan_rectify (A : Set P) (F : A → L) :
    preorderRightKan A (rectify A F) = preorderRightKan A F := by
  ext p
  refine le_antisymm ?_ ?_
  · rw [le_preorderRightKan_iff]
    intro a hpa
    exact (preorderRightKan_le_of_le A (rectify A F) hpa).trans (rectify_le A F a)
  · rw [le_preorderRightKan_iff]
    intro a' hpa'
    rw [le_rectify_iff]
    intro a ha'a
    exact preorderRightKan_le_of_le A F (hpa'.trans ha'a)

/-- On `A`, `OrderHom.preorderRightKan A F` agrees with `OrderHom.rectify A F`. -/
theorem preorderRightKan_eq_rectify_on (A : Set P) (F : A → L) (a : A) :
    preorderRightKan A F a.val = rectify A F a :=
  rfl

/-- On `A`, `OrderHom.preorderRightKan A F` is pointwise bounded above by `F`. -/
theorem preorderRightKan_le_on (A : Set P) (F : A → L) (a : A) :
    preorderRightKan A F a.val ≤ F a :=
  preorderRightKan_le_of_le A F le_rfl

/-- For a bundled monotone map `F : A →o L`, restricting `OrderHom.preorderRightKan A F` back to
`A` recovers `F` identically. -/
@[simp]
theorem preorderRightKan_comp_subtype_val (A : Set P) (F : A →o L) :
    (preorderRightKan A F).comp (Subtype.val (· ∈ A)) = F := by
  ext a
  change preorderRightKan A F a.val = F a
  rw [preorderRightKan_eq_rectify_on, rectify_eq_self]

/-- Universal property of `OrderHom.preorderRightKan` for bundled monotone maps `E : P →o L`:
`E ≤ preorderRightKan A F` if and only if `E a.1 ≤ F a` for all `a : A`. -/
theorem hom_le_preorderRightKan_iff (A : Set P) (F : A → L) (E : P →o L) :
    E ≤ preorderRightKan A F ↔ ∀ a : A, E a.val ≤ F a := by
  refine ⟨fun h a ↦ (h a.val).trans (preorderRightKan_le_on A F a), fun h p ↦ ?_⟩
  rw [le_preorderRightKan_iff]
  intro a hpa
  exact (E.monotone hpa).trans (h a)

/-- When `F : A →o L` is monotone, `E ≤ preorderRightKan A F` holds if and only if the
restriction of `E` to `A` is bounded above by `F`. -/
theorem hom_le_preorderRightKan_iff_comp_le (A : Set P) (F : A →o L) (E : P →o L) :
    E ≤ preorderRightKan A F ↔ E.comp (Subtype.val (· ∈ A)) ≤ F :=
  hom_le_preorderRightKan_iff A F E

end PreorderKan

section CategoricalBridge

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

variable {P L : Type*} [Preorder P] [CompleteLattice L]

/-- Counit natural transformation
`(Subtype.val (· ∈ A)).toFunctor ⋙ (preorderRightKan A F).toFunctor ⟶ F.toFunctor`
for a monotone map `F : A →o L`. -/
def preorderRightKanCounit (A : Set P) (F : A →o L) :
    (Subtype.val (· ∈ A)).toFunctor ⋙ (preorderRightKan A F).toFunctor ⟶ F.toFunctor where
  app a := homOfLE (preorderRightKan_le_on A F a)
  naturality _ _ _ := Subsingleton.elim _ _

/-- `(OrderHom.preorderRightKan A F).toFunctor` equipped with `OrderHom.preorderRightKanCounit A F`
is a pointwise right Kan extension of `F.toFunctor` along `(Subtype.val (· ∈ A)).toFunctor`. -/
def preorderRightKanIsPointwiseRightKanExtension (A : Set P) (F : A →o L) :
    (RightExtension.mk (preorderRightKan A F).toFunctor
      (preorderRightKanCounit A F)).IsPointwiseRightKanExtension := fun p ↦ by
  refine Preorder.isLimitOfIsGLB _ _ ?_
  dsimp [RightExtension.coneAt]
  have hrange :
      Set.range
          (StructuredArrow.proj p (Subtype.val (· ∈ A)).toFunctor ⋙ F.toFunctor).obj =
        Set.range (fun a : {a : A // p ≤ a.val} ↦ F a.val) := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g.right, g.hom.le⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨StructuredArrow.mk (homOfLE a.property), rfl⟩
  rw [hrange, ← preorderRightKan_apply A F p]
  exact isGLB_iInf

/-- `(OrderHom.preorderRightKan A F).toFunctor` is a right Kan extension of `F.toFunctor` along
`(Subtype.val (· ∈ A)).toFunctor` with counit `OrderHom.preorderRightKanCounit A F`. -/
@[instance]
theorem preorderRightKan_isRightKanExtension (A : Set P) (F : A →o L) :
    (preorderRightKan A F).toFunctor.IsRightKanExtension (preorderRightKanCounit A F) :=
  (preorderRightKanIsPointwiseRightKanExtension A F).isRightKanExtension

/-- For every subset `A : Set P` and monotone map `F : A →o L`, `F.toFunctor` admits a pointwise
right Kan extension along `(Subtype.val (· ∈ A)).toFunctor`. -/
@[scoped instance]
theorem preorderRightKan_hasPointwiseRightKanExtension (A : Set P) (F : A →o L) :
    (Subtype.val (· ∈ A)).toFunctor.HasPointwiseRightKanExtension F.toFunctor :=
  (preorderRightKanIsPointwiseRightKanExtension A F).hasPointwiseRightKanExtension

/-- Canonical natural isomorphism between `(OrderHom.preorderRightKan A F).toFunctor` and
Mathlib's `(Subtype.val (· ∈ A)).toFunctor.pointwiseRightKanExtension F.toFunctor`. -/
noncomputable def preorderRightKanIsoPointwiseRightKanExtension (A : Set P) (F : A →o L) :
    (preorderRightKan A F).toFunctor ≅
      (Subtype.val (· ∈ A)).toFunctor.pointwiseRightKanExtension F.toFunctor :=
  (preorderRightKan A F).toFunctor.rightKanExtensionUnique (preorderRightKanCounit A F)
    ((Subtype.val (· ∈ A)).toFunctor.pointwiseRightKanExtension F.toFunctor)
    ((Subtype.val (· ∈ A)).toFunctor.pointwiseRightKanExtensionCounit F.toFunctor)

/-- On objects `p : P`, the isomorphism `OrderHom.preorderRightKanIsoPointwiseRightKanExtension`
yields an equality `preorderRightKan A F p = (ι.pointwiseRightKanExtension F.toFunctor).obj p`. -/
theorem preorderRightKan_eq_pointwiseRightKanExtension_obj (A : Set P) (F : A →o L) (p : P) :
    preorderRightKan A F p =
      ((Subtype.val (· ∈ A)).toFunctor.pointwiseRightKanExtension F.toFunctor).obj p :=
  CategoryTheory.Iso.to_eq ((preorderRightKanIsoPointwiseRightKanExtension A F).app p)

end CategoricalBridge

end OrderHom
