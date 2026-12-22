module

public import PaperLib.CategoryTheory.NoetherianForm.Defs
public import Mathlib.Order.Interval.Set.Basic

/-!
# Noetherian Forms: Lattice Isomorphism, Modular Laws, Embeddings, and Relative Normality

This module develops the foundational structural theorems of a noetherian form `F : 𝒳 ⥤ 𝒞` from
the axioms in `PaperLib.CategoryTheory.NoetherianForm.Defs`:

1. **Lattice Isomorphism Theorem and Restricted Modular Law**:
   - `CategoryTheory.Functor.fiberIntervalOrderIso`: order isomorphism
     `Set.Icc (F.ker f) ⊤ ≃o Set.Icc (⊥ : Fiber F H) (F.im f)` induced by `F.dirImage f` and
     `F.invImage f` (the Lattice Isomorphism Theorem).
   - `CategoryTheory.Functor.dirImage_invImage_sup_of_isNormal`: dual Frobenius reciprocity
     `F.invImage f (F.dirImage f X ⊔ Y) = X ⊔ F.invImage f Y` when `F.IsNormal Y`.
   - `CategoryTheory.Functor.restrictedModularLaw_left` &
     `CategoryTheory.Functor.restrictedModularLaw_right`: both self-dual halves of the Restricted
     Modular Law, proved directly and via `F.op` duality.
2. **Characterization of embeddings and projections**:
   - `CategoryTheory.Functor.isEmbed_iff_ker_eq_bot`,
     `CategoryTheory.Functor.isEmbed_iff_dirImage_injective`,
     `CategoryTheory.Functor.isEmbed_iff_invImage_dirImage_eq`,
     `CategoryTheory.Functor.isEmbed_iff_invImage_surjective`, plus `IsEmbedAt` closure under
     isomorphisms and composition.
   - Dual results for `IsProj` (`isProj_iff_im_eq_top`, `isProj_iff_dirImage_surjective`,
     `isProj_iff_invImage_injective`, `isProj_iff_dirImage_invImage_eq`), and Axiom (B)
     equivalences (`IsConormal.invImage_of_isEmbed`, `IsNormal.dirImage_of_isProj`).
   - Canonical chosen embeddings and projections for conormal/normal subgroups (`embedObj`, `embed`,
     `projObj`, `proj`).
3. **Relative normality and Less Restricted Modular Law**:
   - `CategoryTheory.Functor.IsRelNormal` ($X \trianglelefteq Y$): `X ≤ Y ∧ F.IsConormal Y ∧
     F.IsNormal (F.invImage (F.embed hY) X)`.
   - `CategoryTheory.Functor.IsRelNormal.inf_left`: meet of a relative normal pair with a conormal
     subgroup.
   - `CategoryTheory.Functor.IsRelNormal.sup`: join of two relative normal pairs when `Y ◁ X ⊔ Y`.
   - `CategoryTheory.Functor.lessRestrictedModularLaw_left` &
     `CategoryTheory.Functor.lessRestrictedModularLaw_right`: the Less Restricted Modular Law.

## Main declarations

- `CategoryTheory.Functor.fiberIntervalOrderIso`,
  `CategoryTheory.Functor.restrictedModularLaw_left`,
  `CategoryTheory.Functor.restrictedModularLaw_right`.
- `CategoryTheory.Functor.isEmbed_iff_ker_eq_bot`,
  `CategoryTheory.Functor.isProj_iff_im_eq_top`,
  `CategoryTheory.Functor.IsConormal.invImage_of_isEmbed`,
  `CategoryTheory.Functor.IsNormal.dirImage_of_isProj`.
- `CategoryTheory.Functor.IsRelNormal`, `CategoryTheory.Functor.IsRelNormal.inf_left`,
  `CategoryTheory.Functor.IsRelNormal.sup`,
  `CategoryTheory.Functor.lessRestrictedModularLaw_left`,
  `CategoryTheory.Functor.lessRestrictedModularLaw_right`.

## References

* Kishan Dayaram, Amartya Goswami, Zurab Janelidze, *Isbell's subfactor projections in a
  noetherian form*, arXiv:2408.05731 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe v₁ u₁ v₂ u₂

namespace CategoryTheory

open CategoryTheory.Functor Category Opposite
open scoped CategoryTheory.NoetherianForm

namespace Functor

section ModularFormTheory

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]

lemma isEmbedAt_iff_of_iso {G D₁ D₂ : 𝒞} {X : Fiber F G} {ι : D₂ ⟶ G} (e : D₁ ≅ D₂) :
    F.IsEmbedAt X (e.hom ≫ ι) ↔ F.IsEmbedAt X ι := by
  constructor
  · rintro ⟨him, huniv⟩
    refine ⟨?_, fun H f hf ↦ ?_⟩
    · rw [← Iso.inv_hom_id_assoc e ι, F.im_comp]
      exact (F.dirImage_le_im _ _).trans him
    · obtain ⟨f', hf', hu⟩ := huniv f hf
      refine ⟨f' ≫ e.hom, by simpa only [Category.assoc] using hf', fun g hg ↦ ?_⟩
      have h' := hu (g ≫ e.inv) (by simp only [Category.assoc, Iso.inv_hom_id_assoc, hg])
      rw [← h', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rintro ⟨him, huniv⟩
    refine ⟨?_, fun H f hf ↦ ?_⟩
    · rw [F.im_comp]
      exact (F.dirImage_le_im _ _).trans him
    · obtain ⟨f', hf', hu⟩ := huniv f hf
      refine ⟨f' ≫ e.inv, by simp only [Category.assoc, Iso.inv_hom_id_assoc, hf'],
        fun g hg ↦ ?_⟩
      have h' := hu (g ≫ e.hom) (by simpa only [Category.assoc] using hg)
      rw [← h', Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma isProjAt_iff_of_iso {G Q₁ Q₂ : 𝒞} {X : Fiber F G} {π : G ⟶ Q₁} (e : Q₁ ≅ Q₂) :
    F.IsProjAt X (π ≫ e.hom) ↔ F.IsProjAt X π := by
  rw [← isEmbedAt_op_iff F X (π ≫ e.hom), ← isEmbedAt_op_iff F X π, op_comp]
  exact isEmbedAt_iff_of_iso F.op (X := fiberToOp X) (ι := π.op) e.op

lemma isEmbedAt_iff_of_comp_iso_eq {G D₁ D₂ : 𝒞} {X : Fiber F G}
    {ι₁ : D₁ ⟶ G} {ι₂ : D₂ ⟶ G} (e : D₁ ≅ D₂) (h : e.hom ≫ ι₂ = ι₁) :
    F.IsEmbedAt X ι₁ ↔ F.IsEmbedAt X ι₂ := by
  rw [← h]
  exact isEmbedAt_iff_of_iso F e

lemma isProjAt_iff_of_comp_iso_eq {G Q₁ Q₂ : 𝒞} {X : Fiber F G}
    {π₁ : G ⟶ Q₁} {π₂ : G ⟶ Q₂} (e : Q₁ ≅ Q₂) (h : π₁ ≫ e.hom = π₂) :
    F.IsProjAt X π₁ ↔ F.IsProjAt X π₂ := by
  rw [← h]
  exact (isProjAt_iff_of_iso F e).symm

lemma isEmbed_of_isIso {G D : 𝒞} (e : G ⟶ D) [IsIso e] : F.IsEmbed e := by
  rw [isEmbed_def]
  have h1 : F.im e = ⊤ := by
    apply le_antisymm le_top
    rw [im_def, ← F.dirImage_id (⊤ : Fiber F D), ← IsIso.inv_hom_id e, F.dirImage_comp]
    exact F.dirImage_mono e le_top
  rw [h1]
  have h2 : e = (asIso e).hom ≫ 𝟙 D := (Category.comp_id e).symm
  rw [h2, isEmbedAt_iff_of_iso F (asIso e)]
  exact F.isEmbedAt_id_top D

lemma isProj_of_isIso {G Q : 𝒞} (e : G ⟶ Q) [IsIso e] : F.IsProj e := by
  rw [← isEmbed_op_iff]
  exact isEmbed_of_isIso F.op e.op

lemma invImage_dirImage_of_mem {G H : 𝒞} (f : G ⟶ H) [F.IsModularForm]
    {X : Fiber F G} (hX : F.ker f ≤ X) :
    F.invImage f (F.dirImage f X) = X := by
  rw [invImage_dirImage, sup_eq_left.2 hX]

lemma dirImage_invImage_of_mem {G H : 𝒞} (f : G ⟶ H) [F.IsModularForm]
    {Y : Fiber F H} (hY : Y ≤ F.im f) :
    F.dirImage f (F.invImage f Y) = Y := by
  rw [dirImage_invImage, inf_eq_left.2 hY]

/-- Lattice Isomorphism Theorem: in a modular Galois form, `F.dirImage f`
and `F.invImage f` define an order isomorphism between the sublattices `[ker f, ⊤]` in `Fiber F G`
and `[⊥, im f]` in `Fiber F H`. -/
noncomputable def fiberIntervalOrderIso [F.IsModularForm] {G H : 𝒞} (f : G ⟶ H) :
    Set.Icc (F.ker f) ⊤ ≃o Set.Icc (⊥ : Fiber F H) (F.im f) where
  toFun X := ⟨F.dirImage f X.val, bot_le, F.dirImage_le_im f X.val⟩
  invFun Y := ⟨F.invImage f Y.val, F.ker_le_invImage f Y.val, le_top⟩
  left_inv X := Subtype.ext (F.invImage_dirImage_of_mem f X.property.1)
  right_inv Y := Subtype.ext (F.dirImage_invImage_of_mem f Y.property.2)
  map_rel_iff' {X₁ X₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ F.dirImage_mono f h⟩
    have h' : F.invImage f (F.dirImage f X₁.val) ≤ F.invImage f (F.dirImage f X₂.val) :=
      F.invImage_mono f h
    rwa [F.invImage_dirImage_of_mem f X₁.property.1, F.invImage_dirImage_of_mem f X₂.property.1]
        at h'

@[simp]
lemma fiberIntervalOrderIso_apply [F.IsModularForm] {G H : 𝒞} (f : G ⟶ H)
    (X : Set.Icc (F.ker f) ⊤) :
    (F.fiberIntervalOrderIso f X : Fiber F H) = F.dirImage f X.val := rfl

@[simp]
lemma fiberIntervalOrderIso_symm_apply [F.IsModularForm] {G H : 𝒞} (f : G ⟶ H)
    (Y : Set.Icc (⊥ : Fiber F H) (F.im f)) :
    ((F.fiberIntervalOrderIso f).symm Y : Fiber F G) = F.invImage f Y.val := rfl

/-- The interval `Set.Icc (F.ker f) ⊤` is closed under meets and joins, preserved by
`dirImage f`. -/
lemma dirImage_inf_of_ker_le [F.IsModularForm] {G H : 𝒞} (f : G ⟶ H) {X₁ X₂ : Fiber F G}
    (h₁ : F.ker f ≤ X₁) (h₂ : F.ker f ≤ X₂) :
    F.dirImage f (X₁ ⊓ X₂) = F.dirImage f X₁ ⊓ F.dirImage f X₂ := by
  have hx : F.invImage f (F.dirImage f X₁ ⊓ F.dirImage f X₂) = X₁ ⊓ X₂ := by
    rw [F.invImage_inf, F.invImage_dirImage_of_mem f h₁, F.invImage_dirImage_of_mem f h₂]
  have him : F.dirImage f X₁ ⊓ F.dirImage f X₂ ≤ F.im f :=
    inf_le_left.trans (F.dirImage_le_im f X₁)
  rw [← hx, F.dirImage_invImage_of_mem f him]

/-- The interval `Set.Icc ⊥ (F.im f)` is closed under joins, preserved by `invImage f`. -/
lemma invImage_sup_of_le_im [F.IsModularForm] {G H : 𝒞} (f : G ⟶ H) {Y₁ Y₂ : Fiber F H}
    (h₁ : Y₁ ≤ F.im f) (h₂ : Y₂ ≤ F.im f) :
    F.invImage f (Y₁ ⊔ Y₂) = F.invImage f Y₁ ⊔ F.invImage f Y₂ := by
  have hy : F.dirImage f (F.invImage f Y₁ ⊔ F.invImage f Y₂) = Y₁ ⊔ Y₂ := by
    rw [F.dirImage_sup, F.dirImage_invImage_of_mem f h₁, F.dirImage_invImage_of_mem f h₂]
  have hker : F.ker f ≤ F.invImage f Y₁ ⊔ F.invImage f Y₂ :=
    (F.ker_le_invImage f Y₁).trans le_sup_left
  rw [← hy, F.invImage_dirImage_of_mem f hker]

/-- Dual of Frobenius reciprocity (consequence of Axiom (A)) when `Y` is normal:
`f⁻¹(f(X) ⊔ Y) = X ⊔ f⁻¹(Y)`. -/
lemma invImage_dirImage_sup_of_isNormal [F.IsModularForm] {G H : 𝒞} (f : G ⟶ H)
    (X : Fiber F G) {Y : Fiber F H} (hY : F.IsNormal Y) :
    F.invImage f (F.dirImage f X ⊔ Y) = X ⊔ F.invImage f Y := by
  obtain ⟨E, g, rfl⟩ := hY
  have h1 : F.dirImage f X ⊔ F.ker g = F.invImage g (F.dirImage g (F.dirImage f X)) :=
    (F.invImage_dirImage g (F.dirImage f X)).symm
  rw [h1, ← F.dirImage_comp, ← F.invImage_comp, F.invImage_dirImage, F.ker_comp]

/-- First half of the Restricted Modular Law: if `Y` is normal and `Z` is conormal, then
`X ≤ Z → (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z)`. -/
theorem restrictedModularLaw_left [F.IsModularForm] {G : 𝒞} {X Y Z : Fiber F G}
    (hY : F.IsNormal Y) (hZ : F.IsConormal Z) (hXZ : X ≤ Z) :
    (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z) := by
  obtain ⟨D, f, rfl⟩ := hZ
  have hX' : F.dirImage f (F.invImage f X) = X := by
    rw [F.dirImage_invImage, inf_eq_left.2 hXZ]
  calc (X ⊔ Y) ⊓ F.im f
      = (Y ⊔ X) ⊓ F.im f := by rw [sup_comm]
    _ = F.dirImage f (F.invImage f (Y ⊔ X)) := (F.dirImage_invImage f (Y ⊔ X)).symm
    _ = F.dirImage f (F.invImage f (F.dirImage f (F.invImage f X) ⊔ Y)) := by
          rw [hX', sup_comm]
    _ = F.dirImage f (F.invImage f X ⊔ F.invImage f Y) := by
          rw [F.invImage_dirImage_sup_of_isNormal f _ hY]
    _ = F.dirImage f (F.invImage f X) ⊔ F.dirImage f (F.invImage f Y) := F.dirImage_sup _ _ _
    _ = X ⊔ (Y ⊓ F.im f) := by rw [hX', F.dirImage_invImage]

/-- Second half of the Restricted Modular Law, derived by functorial duality `F.op`: if `Y` is
conormal and `X` is normal, then `X ≤ Z → (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z)`. -/
theorem restrictedModularLaw_right [F.IsModularForm] {G : 𝒞} {X Y Z : Fiber F G}
    (hY : F.IsConormal Y) (hX : F.IsNormal X) (hXZ : X ≤ Z) :
    (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z) := by
  have hZX : fiberToOp Z ≤ fiberToOp X :=
    ((fiberOpOrderIso F G).le_iff_le (x := fiberToOp Z) (y := fiberToOp X)).1 hXZ
  have hdual := restrictedModularLaw_left F.op
    ((isNormal_op_iff F Y).2 hY) ((isConormal_op_iff F X).2 hX) hZX
  rw [← fiberToOp_inf, ← fiberToOp_sup, ← fiberToOp_sup, ← fiberToOp_inf] at hdual
  have h1 := (fiberToOp_injective hdual).symm
  simpa only [sup_comm, inf_comm] using h1

end ModularFormTheory

section NoetherianFormTheory

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]
  [F.IsModularForm] [F.IsNoetherianForm]

/-- Axiom (F) existence of an embedding associated to any conormal subgroup. -/
lemma exists_embedAt_of_isConormal {G : 𝒞} {X : Fiber F G} (hX : F.IsConormal X) :
    ∃ (D : 𝒞) (ι : D ⟶ G), F.IsEmbedAt X ι := by
  obtain ⟨D, f, rfl⟩ := hX
  obtain ⟨_, I, _, _, ι, _, hι, _⟩ := IsNoetherianForm.exists_factorization (F := F) f
  exact ⟨I, ι, hι⟩

/-- Axiom (F) existence of a projection associated to any normal subgroup. -/
lemma exists_projAt_of_isNormal {G : 𝒞} {X : Fiber F G} (hX : F.IsNormal X) :
    ∃ (Q : 𝒞) (π : G ⟶ Q), F.IsProjAt X π := by
  obtain ⟨Q, ι, hι⟩ := F.op.exists_embedAt_of_isConormal ((isConormal_op_iff F X).2 hX)
  exact ⟨Q.unop, ι.unop, (isEmbedAt_op_iff F X ι.unop).1 hι⟩

/-- Chosen domain object of an embedding associated to a conormal subgroup `X`. -/
noncomputable def embedObj {G : 𝒞} {X : Fiber F G} (hX : F.IsConormal X) : 𝒞 :=
  (F.exists_embedAt_of_isConormal hX).choose

/-- Chosen embedding morphism `F.embed hX : F.embedObj hX ⟶ G` associated to a conormal
subgroup `X`. -/
noncomputable def embed {G : 𝒞} {X : Fiber F G} (hX : F.IsConormal X) :
    F.embedObj hX ⟶ G :=
  (F.exists_embedAt_of_isConormal hX).choose_spec.choose

lemma isEmbedAt_embed {G : 𝒞} {X : Fiber F G} (hX : F.IsConormal X) :
    F.IsEmbedAt X (F.embed hX) :=
  (F.exists_embedAt_of_isConormal hX).choose_spec.choose_spec

lemma isEmbed_embed {G : 𝒞} {X : Fiber F G} (hX : F.IsConormal X) :
    F.IsEmbed (F.embed hX) :=
  (F.isEmbedAt_embed hX).isEmbed

@[simp]
lemma im_embed {G : 𝒞} {X : Fiber F G} (hX : F.IsConormal X) :
    F.im (F.embed hX) = X :=
  (F.isEmbedAt_embed hX).im_eq F hX

/-- Chosen quotient object of a projection associated to a normal subgroup `X`. -/
noncomputable def projObj {G : 𝒞} {X : Fiber F G} (hX : F.IsNormal X) : 𝒞 :=
  (F.exists_projAt_of_isNormal hX).choose

/-- Chosen projection morphism `F.proj hX : G ⟶ F.projObj hX` associated to a normal
subgroup `X`. -/
noncomputable def proj {G : 𝒞} {X : Fiber F G} (hX : F.IsNormal X) :
    G ⟶ F.projObj hX :=
  (F.exists_projAt_of_isNormal hX).choose_spec.choose

lemma isProjAt_proj {G : 𝒞} {X : Fiber F G} (hX : F.IsNormal X) :
    F.IsProjAt X (F.proj hX) :=
  (F.exists_projAt_of_isNormal hX).choose_spec.choose_spec

lemma isProj_proj {G : 𝒞} {X : Fiber F G} (hX : F.IsNormal X) :
    F.IsProj (F.proj hX) :=
  (F.isProjAt_proj hX).isProj

@[simp]
lemma ker_proj {G : 𝒞} {X : Fiber F G} (hX : F.IsNormal X) :
    F.ker (F.proj hX) = X :=
  (F.isProjAt_proj hX).ker_eq F hX

/-- Any embedding `ι : D ⟶ G` has `ker ι = ⊥` (derived via Axiom (F)). -/
lemma IsEmbedAt.ker_eq_bot {G D : 𝒞} {X : Fiber F G} {ι : D ⟶ G}
    (hι : F.IsEmbedAt X ι) : F.ker ι = ⊥ := by
  have : Mono ι := hι.mono
  obtain ⟨Q, I, π, h, m, hπ, hm, hfac⟩ := IsNoetherianForm.exists_factorization (F := F) ι
  have him_m : F.im m ≤ X := by
    have h1 : F.im m = F.im ι := hm.im_eq F (F.isConormal_im ι)
    rw [h1]
    exact hι.1
  obtain ⟨u, hu, _⟩ := hι.2 m him_m
  have hcomp : π ≫ h.hom ≫ u = 𝟙 D := by
    rw [← cancel_mono ι]
    simpa only [Category.assoc, hu, Category.id_comp] using hfac
  have hker_le : F.ker π ≤ F.ker (π ≫ h.hom ≫ u) := by
    rw [F.ker_comp]
    exact F.ker_le_invImage π _
  rw [hcomp, F.ker_id] at hker_le
  have hker_eq : F.ker π = F.ker ι := hπ.ker_eq F (F.isNormal_ker ι)
  rw [← hker_eq]
  exact le_bot_iff.1 hker_le

/-- Any projection `π : G ⟶ Q` has `im π = ⊤` (derived by functorial duality). -/
lemma IsProjAt.im_eq_top {G Q : 𝒞} {X : Fiber F G} {π : G ⟶ Q}
    (hπ : F.IsProjAt X π) : F.im π = ⊤ := by
  have hker : F.op.ker π.op = ⊥ :=
    IsEmbedAt.ker_eq_bot F.op ((isEmbedAt_op_iff F X π).2 hπ)
  rw [ker_op, ← fiberToOp_top] at hker
  exact fiberToOp_injective hker

/-- A morphism `f : D ⟶ G` is an embedding (`F.IsEmbed f`) if and only if `F.ker f = ⊥`. -/
theorem isEmbed_iff_ker_eq_bot {D G : 𝒞} (f : D ⟶ G) :
    F.IsEmbed f ↔ F.ker f = ⊥ := by
  refine ⟨fun hf ↦ hf.ker_eq_bot F, fun hker ↦ ?_⟩
  obtain ⟨Q, I, π, h, ι, hπ, hι, hfac⟩ := IsNoetherianForm.exists_factorization (F := F) f
  rw [hker] at hπ
  let e : D ≅ Q := IsProjAt.uniqueIso F (F.isProjAt_id_bot D) hπ
  have he : e.hom = π := by
    simpa only [Category.id_comp] using IsProjAt.comp_uniqueIso_hom F (F.isProjAt_id_bot D) hπ
  have hf_eq : (e ≪≫ h).hom ≫ ι = f := by
    simpa only [Iso.trans_hom, Category.assoc, he] using hfac
  rw [isEmbed_def]
  exact (F.isEmbedAt_iff_of_comp_iso_eq (e ≪≫ h) hf_eq).2 hι

/-- A morphism `f : G ⟶ Q` is a projection (`F.IsProj f`) if and only if `F.im f = ⊤`. -/
theorem isProj_iff_im_eq_top {G Q : 𝒞} (f : G ⟶ Q) :
    F.IsProj f ↔ F.im f = ⊤ := by
  rw [← isEmbed_op_iff, F.op.isEmbed_iff_ker_eq_bot, ker_op, ← fiberToOp_top]
  exact fiberToOp_injective.eq_iff

lemma IsEmbed.ker_eq_bot {D G : 𝒞} {ι : D ⟶ G} (hι : F.IsEmbed ι) : F.ker ι = ⊥ :=
  (F.isEmbed_iff_ker_eq_bot ι).1 hι

lemma IsProj.im_eq_top {G Q : 𝒞} {π : G ⟶ Q} (hπ : F.IsProj π) : F.im π = ⊤ :=
  (F.isProj_iff_im_eq_top π).1 hπ

lemma IsEmbed.invImage_dirImage_eq {D G : 𝒞} {ι : D ⟶ G} (hι : F.IsEmbed ι) (X : Fiber F D) :
    F.invImage ι (F.dirImage ι X) = X := by
  rw [F.invImage_dirImage, hι.ker_eq_bot, sup_bot_eq]

lemma IsProj.dirImage_invImage_eq {G Q : 𝒞} {π : G ⟶ Q} (hπ : F.IsProj π) (Y : Fiber F Q) :
    F.dirImage π (F.invImage π Y) = Y := by
  rw [F.dirImage_invImage, hπ.im_eq_top, inf_top_eq]

lemma isEmbed_iff_dirImage_injective {D G : 𝒞} (f : D ⟶ G) :
    F.IsEmbed f ↔ Function.Injective (F.dirImage f) := by
  rw [F.isEmbed_iff_ker_eq_bot]
  refine ⟨fun hker X₁ X₂ heq ↦ ?_, fun hinj ↦ ?_⟩
  · have h1 := congrArg (F.invImage f) heq
    simpa only [F.invImage_dirImage, hker, sup_bot_eq] using h1
  · apply hinj
    rw [F.dirImage_bot, F.ker_def, F.dirImage_invImage, bot_inf_eq]

lemma isProj_iff_invImage_injective {G Q : 𝒞} (f : G ⟶ Q) :
    F.IsProj f ↔ Function.Injective (F.invImage f) := by
  rw [F.isProj_iff_im_eq_top]
  refine ⟨fun him Y₁ Y₂ heq ↦ ?_, fun hinj ↦ ?_⟩
  · have h1 := congrArg (F.dirImage f) heq
    simpa only [F.dirImage_invImage, him, inf_top_eq] using h1
  · apply hinj
    rw [F.invImage_top, F.im_def, F.invImage_dirImage, top_sup_eq]

lemma isEmbed_iff_invImage_surjective {D G : 𝒞} (f : D ⟶ G) :
    F.IsEmbed f ↔ Function.Surjective (F.invImage f) := by
  rw [F.isEmbed_iff_ker_eq_bot]
  refine ⟨fun hker X ↦ ⟨F.dirImage f X, by rw [F.invImage_dirImage, hker, sup_bot_eq]⟩,
    fun hsurj ↦ ?_⟩
  obtain ⟨Y, hY⟩ := hsurj ⊥
  exact le_bot_iff.1 (hY ▸ F.ker_le_invImage f Y)

lemma isProj_iff_dirImage_surjective {G Q : 𝒞} (f : G ⟶ Q) :
    F.IsProj f ↔ Function.Surjective (F.dirImage f) := by
  rw [F.isProj_iff_im_eq_top]
  refine ⟨fun him Y ↦ ⟨F.invImage f Y, by rw [F.dirImage_invImage, him, inf_top_eq]⟩,
    fun hsurj ↦ ?_⟩
  obtain ⟨X, hX⟩ := hsurj ⊤
  exact top_le_iff.1 (hX ▸ F.dirImage_le_im f X)

omit [F.IsModularForm] [F.IsNoetherianForm] in
lemma IsEmbed.mono {D G : 𝒞} {ι : D ⟶ G} (hι : F.IsEmbed ι) : Mono ι :=
  IsEmbedAt.mono F hι

omit [F.IsModularForm] [F.IsNoetherianForm] in
lemma IsProj.epi {G Q : 𝒞} {π : G ⟶ Q} (hπ : F.IsProj π) : Epi π :=
  IsProjAt.epi F hπ

lemma IsEmbed.comp {E D G : 𝒞} {ι₁ : E ⟶ D} {ι₂ : D ⟶ G}
    (h₁ : F.IsEmbed ι₁) (h₂ : F.IsEmbed ι₂) : F.IsEmbed (ι₁ ≫ ι₂) := by
  rw [F.isEmbed_iff_ker_eq_bot, F.ker_comp, h₂.ker_eq_bot, ← F.ker_def, h₁.ker_eq_bot]

lemma IsProj.comp {G Q R : 𝒞} {π₁ : G ⟶ Q} {π₂ : Q ⟶ R}
    (h₁ : F.IsProj π₁) (h₂ : F.IsProj π₂) : F.IsProj (π₁ ≫ π₂) := by
  rw [F.isProj_iff_im_eq_top, F.im_comp, h₁.im_eq_top, ← F.im_def, h₂.im_eq_top]

/-- A morphism `f : G ⟶ H` is an isomorphism if and only if `F.ker f = ⊥` and `F.im f = ⊤`. -/
theorem isIso_iff_ker_eq_bot_and_im_eq_top {G H : 𝒞} (f : G ⟶ H) :
    IsIso f ↔ F.ker f = ⊥ ∧ F.im f = ⊤ := by
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun ⟨hker, him⟩ ↦ ?_⟩
  · exact (F.isEmbed_iff_ker_eq_bot f).1 (F.isEmbed_of_isIso f)
  · exact (F.isProj_iff_im_eq_top f).1 (F.isProj_of_isIso f)
  · obtain ⟨Q, I, π, h, ι, hπ, hι, hfac⟩ := IsNoetherianForm.exists_factorization (F := F) f
    rw [hker] at hπ
    rw [him] at hι
    let eQ : G ≅ Q := IsProjAt.uniqueIso F (F.isProjAt_id_bot G) hπ
    let eI : I ≅ H := IsEmbedAt.uniqueIso F hι (F.isEmbedAt_id_top H)
    have hπ_eq : eQ.hom = π := by
      simpa only [Category.id_comp] using IsProjAt.comp_uniqueIso_hom F (F.isProjAt_id_bot G) hπ
    have hι_eq : eI.hom = ι := by
      simpa only [Category.comp_id] using IsEmbedAt.uniqueIso_hom_comp F hι (F.isEmbedAt_id_top H)
    have hf_iso : f = (eQ ≪≫ h ≪≫ eI).hom := by
      simpa only [Iso.trans_hom, hπ_eq, hι_eq] using hfac.symm
    rw [hf_iso]
    infer_instance

theorem isIso_iff_isEmbed_and_isProj {G H : 𝒞} (f : G ⟶ H) :
    IsIso f ↔ F.IsEmbed f ∧ F.IsProj f := by
  rw [F.isIso_iff_ker_eq_bot_and_im_eq_top, F.isEmbed_iff_ker_eq_bot, F.isProj_iff_im_eq_top]

/-- Equivalence of Axiom (B) for conormal subgroups: the inverse image of
a conormal subgroup along an embedding is conormal. -/
theorem IsConormal.invImage_of_isEmbed {D G : 𝒞} {ι : D ⟶ G} (hι : F.IsEmbed ι)
    {Y : Fiber F G} (hY : F.IsConormal Y) : F.IsConormal (F.invImage ι Y) := by
  have hmeet : F.IsConormal (Y ⊓ F.im ι) :=
    IsNoetherianForm.isConormal_inf hY (F.isConormal_im ι)
  obtain ⟨H, f, hf⟩ := hmeet
  have hle : F.im f ≤ F.im ι := hf ▸ inf_le_right
  obtain ⟨f', hf', _⟩ := hι.2 f hle
  have him : F.dirImage ι (F.im f') = F.dirImage ι (F.invImage ι Y) := by
    rw [← F.im_comp, hf', hf, F.dirImage_invImage]
  have heq : F.im f' = F.invImage ι Y :=
    ((F.isEmbed_iff_dirImage_injective ι).1 hι) him
  exact heq ▸ F.isConormal_im f'

/-- Equivalence of Axiom (B) for normal subgroups: the direct image of
a normal subgroup along a projection is normal. -/
theorem IsNormal.dirImage_of_isProj {G Q : 𝒞} {π : G ⟶ Q} (hπ : F.IsProj π)
    {X : Fiber F G} (hX : F.IsNormal X) : F.IsNormal (F.dirImage π X) := by
  have hdual := IsConormal.invImage_of_isEmbed F.op ((isEmbed_op_iff F π).2 hπ)
    ((isConormal_op_iff F X).2 hX)
  rw [invImage_op, isConormal_op_iff] at hdual
  exact hdual

omit [F.IsNoetherianForm] in
/-- Frobenius reciprocity for a conormal subgroup:
`f(f⁻¹(Y) ⊓ X) = Y ⊓ f(X)` when `X` is conormal. -/
theorem dirImage_invImage_inf_of_isConormal {G H : 𝒞} (f : G ⟶ H)
    {X : Fiber F G} (hX : F.IsConormal X) (Y : Fiber F H) :
    F.dirImage f (F.invImage f Y ⊓ X) = Y ⊓ F.dirImage f X := by
  have hdual := F.op.invImage_dirImage_sup_of_isNormal f.op (fiberToOp Y)
    ((isNormal_op_iff F X).2 hX)
  rw [dirImage_op, ← fiberToOp_inf, invImage_op, invImage_op, ← fiberToOp_inf] at hdual
  exact fiberToOp_injective hdual

/-- Relative normality (`X ◁ Y`, written `F.IsRelNormal X Y`): `X ≤ Y`, `Y` is conormal, and for
every embedding `ι : D ⟶ G` associated to `Y`, `F.invImage ι X` is normal in `D`. -/
def IsRelNormal {G : 𝒞} (X Y : Fiber F G) : Prop :=
  X ≤ Y ∧ F.IsConormal Y ∧
    ∀ ⦃D : 𝒞⦄ (ι : D ⟶ G), F.IsEmbedAt Y ι → F.IsNormal (F.invImage ι X)

omit [F.IsModularForm] [F.IsNoetherianForm] in
lemma isRelNormal_def {G : 𝒞} (X Y : Fiber F G) :
    F.IsRelNormal X Y = (X ≤ Y ∧ F.IsConormal Y ∧
      ∀ ⦃D : 𝒞⦄ (ι : D ⟶ G), F.IsEmbedAt Y ι → F.IsNormal (F.invImage ι X)) := rfl

omit [F.IsModularForm] [F.IsNoetherianForm] in
lemma isRelNormal_of_isEmbedAt {G D : 𝒞} {X Y : Fiber F G} {ι : D ⟶ G}
    (hXY : X ≤ Y) (hY : F.IsConormal Y) (hι : F.IsEmbedAt Y ι)
    (hnorm : F.IsNormal (F.invImage ι X)) : F.IsRelNormal X Y := by
  refine ⟨hXY, hY, fun D' ι' hι' ↦ ?_⟩
  let e : D' ≅ D := IsEmbedAt.uniqueIso F hι' hι
  have he : e.hom ≫ ι = ι' := IsEmbedAt.uniqueIso_hom_comp F hι' hι
  rw [← he, F.invImage_comp]
  exact hnorm.invImage F e.hom

omit [F.IsModularForm] [F.IsNoetherianForm] in
lemma IsRelNormal.le {G : 𝒞} {X Y : Fiber F G} (h : F.IsRelNormal X Y) : X ≤ Y := h.1

omit [F.IsModularForm] [F.IsNoetherianForm] in
lemma IsRelNormal.isConormal {G : 𝒞} {X Y : Fiber F G} (h : F.IsRelNormal X Y) : F.IsConormal Y :=
  h.2.1

omit [F.IsModularForm] [F.IsNoetherianForm] in
lemma IsRelNormal.invImage_isNormal {G D : 𝒞} {X Y : Fiber F G} (h : F.IsRelNormal X Y)
    {ι : D ⟶ G} (hι : F.IsEmbedAt Y ι) : F.IsNormal (F.invImage ι X) :=
  h.2.2 ι hι

/-- `⊥` is normal to every conormal subgroup. -/
lemma isRelNormal_bot {G : 𝒞} {Y : Fiber F G} (hY : F.IsConormal Y) :
    F.IsRelNormal ⊥ Y := by
  refine F.isRelNormal_of_isEmbedAt bot_le hY (F.isEmbedAt_embed hY) ?_
  rw [← F.ker_def, (F.isEmbed_embed hY).ker_eq_bot F]
  exact F.isNormal_bot _

/-- Meet with a conormal subgroup preserves relative normality:
if `W ◁ X` and `Y` is conormal, then `W ⊓ Y ◁ X ⊓ Y`. -/
theorem IsRelNormal.inf_left {G : 𝒞} {W X Y : Fiber F G}
    (hWX : F.IsRelNormal W X) (hY : F.IsConormal Y) :
    F.IsRelNormal (W ⊓ Y) (X ⊓ Y) := by
  have hcon : F.IsConormal (X ⊓ Y) := IsNoetherianForm.isConormal_inf hWX.isConormal hY
  refine F.isRelNormal_of_isEmbedAt (inf_le_inf_right Y hWX.le) hcon (F.isEmbedAt_embed hcon) ?_
  have hleX : F.im (F.embed hcon) ≤ X := (F.im_embed hcon).symm ▸ inf_le_left
  obtain ⟨u, hu, _⟩ := (F.isEmbedAt_embed hWX.isConormal).2 (F.embed hcon) hleX
  have himY : F.invImage (F.embed hcon) Y = ⊤ :=
    (F.im_le_iff_invImage_eq_top (F.embed hcon) Y).1 ((F.im_embed hcon).symm ▸ inf_le_right)
  rw [F.invImage_inf, himY, inf_top_eq, ← hu, F.invImage_comp]
  exact (hWX.invImage_isNormal F (F.isEmbedAt_embed hWX.isConormal)).invImage F u

/-- Restriction of relative normality: if `W ◁ X`, `W ≤ Y ≤ X`, and `Y` is conormal, then
`W ◁ Y`. -/
theorem IsRelNormal.of_le {G : 𝒞} {W X Y : Fiber F G}
    (hWX : F.IsRelNormal W X) (hWY : W ≤ Y) (hYX : Y ≤ X) (hY : F.IsConormal Y) :
    F.IsRelNormal W Y := by
  have h1 := hWX.inf_left F hY
  rwa [inf_eq_left.2 hWY, inf_eq_right.2 hYX] at h1

/-- Join preserves relative normality:
if `W ◁ X` and `Y ◁ X ⊔ Y`, then `W ⊔ Y ◁ X ⊔ Y`. -/
theorem IsRelNormal.sup {G : 𝒞} {W X Y : Fiber F G}
    (hWX : F.IsRelNormal W X) (hY : F.IsRelNormal Y (X ⊔ Y)) :
    F.IsRelNormal (W ⊔ Y) (X ⊔ Y) := by
  have hS : F.IsConormal (X ⊔ Y) := hY.isConormal
  refine F.isRelNormal_of_isEmbedAt (sup_le_sup_right hWX.le Y) hS (F.isEmbedAt_embed hS) ?_
  let ιS := F.embed hS
  let ιX := F.embed hWX.isConormal
  have hleX : F.im ιX ≤ X ⊔ Y := (F.im_embed hWX.isConormal).symm ▸ le_sup_left
  obtain ⟨u, hu, _⟩ := (F.isEmbedAt_embed hS).2 ιX hleX
  have hιS_emb : F.IsEmbed ιS := F.isEmbed_embed hS
  let W' := F.invImage ιS W
  let X' := F.invImage ιS X
  let Y' := F.invImage ιS Y
  have hW_dir : F.dirImage ιS W' = W := by
    rw [F.dirImage_invImage, F.im_embed, inf_eq_left.2 (hWX.le.trans le_sup_left)]
  have hX_dir : F.dirImage ιS X' = X := by
    rw [F.dirImage_invImage, F.im_embed, inf_eq_left.2 le_sup_left]
  have hY_dir : F.dirImage ιS Y' = Y := by
    rw [F.dirImage_invImage, F.im_embed, inf_eq_left.2 hY.le]
  have hWY_inv : F.invImage ιS (W ⊔ Y) = W' ⊔ Y' := by
    have heq : F.dirImage ιS (W' ⊔ Y') = F.dirImage ιS (F.invImage ιS (W ⊔ Y)) := by
      rw [F.dirImage_sup, hW_dir, hY_dir, F.dirImage_invImage, F.im_embed,
        inf_eq_left.2 (sup_le (hWX.le.trans le_sup_left) hY.le)]
    exact ((F.isEmbed_iff_dirImage_injective ιS).1 hιS_emb heq).symm
  have him_u : F.im u = X' := by
    apply (F.isEmbed_iff_dirImage_injective ιS).1 hιS_emb
    rw [← F.im_comp, hu, F.im_embed, hX_dir]
  have hXY'_top : X' ⊔ Y' = ⊤ := by
    apply (F.isEmbed_iff_dirImage_injective ιS).1 hιS_emb
    rw [F.dirImage_sup, hX_dir, hY_dir, ← F.im_def, F.im_embed]
  have hY'_norm : F.IsNormal Y' := hY.invImage_isNormal F (F.isEmbedAt_embed hS)
  let π := F.proj hY'_norm
  have hπ_proj : F.IsProj π := F.isProj_proj hY'_norm
  have hY'_bot : F.dirImage π Y' = ⊥ :=
    (F.dirImage_eq_bot_iff_le_ker π Y').2 (by rw [F.ker_proj hY'_norm])
  have huπ_proj : F.IsProj (u ≫ π) := by
    rw [F.isProj_iff_im_eq_top, F.im_comp, him_u]
    apply le_antisymm le_top
    have htop : (⊤ : Fiber F _) = F.dirImage π X' := by
      calc ⊤ = F.im π := (hπ_proj.im_eq_top F).symm
        _ = F.dirImage π (X' ⊔ Y') := by rw [im_def, hXY'_top]
        _ = F.dirImage π X' ⊔ F.dirImage π Y' := F.dirImage_sup _ _ _
        _ = F.dirImage π X' ⊔ ⊥ := by rw [hY'_bot]
        _ = F.dirImage π X' := sup_bot_eq _
    exact htop.le
  have hW_dir_norm : F.IsNormal (F.dirImage π W') := by
    have hinv_u : F.invImage u W' = F.invImage ιX W := by
      rw [← F.invImage_comp, hu]
    have hW_u : F.dirImage u (F.invImage u W') = W' := by
      rw [F.dirImage_invImage, him_u]
      exact inf_eq_left.2 (F.invImage_mono ιS hWX.le)
    have hnorm_in_X : F.IsNormal (F.invImage ιX W) :=
      hWX.invImage_isNormal F (F.isEmbedAt_embed hWX.isConormal)
    have hdir := IsNormal.dirImage_of_isProj F huπ_proj (hinv_u ▸ hnorm_in_X)
    rwa [F.dirImage_comp, hW_u] at hdir
  have hπ_inv : F.invImage π (F.dirImage π W') = W' ⊔ Y' := by
    rw [F.invImage_dirImage, F.ker_proj hY'_norm]
  rw [hWY_inv, ← hπ_inv]
  exact hW_dir_norm.invImage F π

/-- Join of two subgroups normal in a common conormal subgroup:
if `W ◁ X` and `Y ◁ X`, then `W ⊔ Y ◁ X`. -/
theorem IsRelNormal.sup_of_le {G : 𝒞} {W X Y : Fiber F G}
    (hWX : F.IsRelNormal W X) (hYX : F.IsRelNormal Y X) :
    F.IsRelNormal (W ⊔ Y) X := by
  have h1 := hWX.sup F (by rwa [sup_eq_left.2 hYX.le])
  rwa [sup_eq_left.2 hYX.le] at h1

/-- First half of the Less Restricted Modular Law:
if `Y ◁ S`, `Z ≤ S`, and `Z` is conormal, then `X ≤ Z → (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z)`. -/
theorem lessRestrictedModularLaw_left {G : 𝒞} {X Y Z S : Fiber F G}
    (hYS : F.IsRelNormal Y S) (hZS : Z ≤ S) (hZ : F.IsConormal Z) (hXZ : X ≤ Z) :
    (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z) := by
  let ι := F.embed hYS.isConormal
  have hι_emb : F.IsEmbed ι := F.isEmbed_embed hYS.isConormal
  have hX_le : X ≤ F.im ι := (F.im_embed hYS.isConormal).symm ▸ hXZ.trans hZS
  have hY_le : Y ≤ F.im ι := (F.im_embed hYS.isConormal).symm ▸ hYS.le
  have hZ_le : Z ≤ F.im ι := (F.im_embed hYS.isConormal).symm ▸ hZS
  have h1 : F.invImage ι (X ⊔ Y) = F.invImage ι X ⊔ F.invImage ι Y :=
    F.invImage_sup_of_le_im ι hX_le hY_le
  have h2 : F.invImage ι (Y ⊓ Z) = F.invImage ι Y ⊓ F.invImage ι Z := F.invImage_inf _ _ _
  have hrml : (F.invImage ι X ⊔ F.invImage ι Y) ⊓ F.invImage ι Z =
      F.invImage ι X ⊔ (F.invImage ι Y ⊓ F.invImage ι Z) :=
    F.restrictedModularLaw_left
      (hYS.invImage_isNormal F (F.isEmbedAt_embed hYS.isConormal))
      (hZ.invImage_of_isEmbed F hι_emb)
      (F.invImage_mono ι hXZ)
  have hdir_lhs : F.dirImage ι (F.invImage ι ((X ⊔ Y) ⊓ Z)) = (X ⊔ Y) ⊓ Z := by
    rw [F.dirImage_invImage, inf_eq_left.2 (inf_le_right.trans hZ_le)]
  have hdir_rhs : F.dirImage ι (F.invImage ι (X ⊔ (Y ⊓ Z))) = X ⊔ (Y ⊓ Z) := by
    rw [F.dirImage_invImage, inf_eq_left.2 (sup_le hX_le (inf_le_right.trans hZ_le))]
  rw [← hdir_lhs, ← hdir_rhs, F.invImage_inf, h1, hrml, ← h2,
    ← F.invImage_sup_of_le_im ι hX_le (inf_le_right.trans hZ_le)]

/-- Second half of the Less Restricted Modular Law:
if `Y` is conormal, `Y ≤ S`, `Z ≤ S`, and `X ◁ S`, then `X ≤ Z → (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z)`. -/
theorem lessRestrictedModularLaw_right {G : 𝒞} {X Y Z S : Fiber F G}
    (hY : F.IsConormal Y) (hYS : Y ≤ S) (hZS : Z ≤ S) (hXS : F.IsRelNormal X S)
    (hXZ : X ≤ Z) : (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z) := by
  let ι := F.embed hXS.isConormal
  have hι_emb : F.IsEmbed ι := F.isEmbed_embed hXS.isConormal
  have hX_le : X ≤ F.im ι := (F.im_embed hXS.isConormal).symm ▸ hXS.le
  have hY_le : Y ≤ F.im ι := (F.im_embed hXS.isConormal).symm ▸ hYS
  have hZ_le : Z ≤ F.im ι := (F.im_embed hXS.isConormal).symm ▸ hZS
  have h1 : F.invImage ι (X ⊔ Y) = F.invImage ι X ⊔ F.invImage ι Y :=
    F.invImage_sup_of_le_im ι hX_le hY_le
  have h2 : F.invImage ι (Y ⊓ Z) = F.invImage ι Y ⊓ F.invImage ι Z := F.invImage_inf _ _ _
  have hrml : (F.invImage ι X ⊔ F.invImage ι Y) ⊓ F.invImage ι Z =
      F.invImage ι X ⊔ (F.invImage ι Y ⊓ F.invImage ι Z) :=
    F.restrictedModularLaw_right
      (hY.invImage_of_isEmbed F hι_emb)
      (hXS.invImage_isNormal F (F.isEmbedAt_embed hXS.isConormal))
      (F.invImage_mono ι hXZ)
  have hdir_lhs : F.dirImage ι (F.invImage ι ((X ⊔ Y) ⊓ Z)) = (X ⊔ Y) ⊓ Z := by
    rw [F.dirImage_invImage, inf_eq_left.2 (inf_le_right.trans hZ_le)]
  have hdir_rhs : F.dirImage ι (F.invImage ι (X ⊔ (Y ⊓ Z))) = X ⊔ (Y ⊓ Z) := by
    rw [F.dirImage_invImage, inf_eq_left.2 (sup_le hX_le (inf_le_right.trans hZ_le))]
  rw [← hdir_lhs, ← hdir_rhs, F.invImage_inf, h1, hrml, ← h2,
    ← F.invImage_sup_of_le_im ι hX_le (inf_le_right.trans hZ_le)]

end NoetherianFormTheory

end Functor

end CategoryTheory
