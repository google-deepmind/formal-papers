module

public import PaperLib.CategoryTheory.NoetherianForm.Zigzag

import PaperLib.CategoryTheory.NoetherianForm.BasicExt

/-!
# Noetherian Forms: Homomorphism Induction and Universal Isomorphism Theorems

This module proves the **Homomorphism Induction Theorem** and **Universal Isomorphism Theorem**
for zigzags in a noetherian form `F : 𝒳 ⥤ 𝒞`:

- `Zigzag.induces_unique`: every zigzag induces at most one morphism.
- `Zigzag.exists_induces_iff`, `Zigzag.homomorphismInduction`: `z : Zigzag 𝒞 G H` induces a
  (unique) morphism `φ : G ⟶ H` iff `chaseFwd F z ⊥ = ⊥` and `chaseBwd F z ⊤ = ⊤`, in which
  case `chaseFwd F z = F.dirImage φ` and `chaseBwd F z = F.invImage φ`.
- `Zigzag.inducesIso_unique`, `Zigzag.inducesIso_iff_chase_endpoints`,
  `Zigzag.exists_inducesIso_iff`, `Zigzag.universalIsomorphism`: `z` induces a (unique)
  isomorphism `e : G ≅ H` iff forward and backward chasing preserve both `⊥` and `⊤`.

## References

* Kishan Dayaram, Amartya Goswami, Zurab Janelidze, *Isbell's subfactor projections in a
  noetherian form*, arXiv:2408.05731 (2024) (source licensed under CC BY 4.0).
-/

public section

universe v₁ u₁ v₂ u₂

namespace CategoryTheory

open CategoryTheory.Functor Category Opposite
open scoped CategoryTheory.NoetherianForm

namespace Functor.Zigzag

section PrivateMachinery

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]

/-! ### 1. Private Projection-Embedding Zigzag Representation and Rewriting System -/

private def IsKind (proj : Bool) {X Y : 𝒞} (f : X ⟶ Y) : Prop :=
  if proj then F.IsProj f else F.IsEmbed f
private lemma isKind_of_isIso {X Y : 𝒞} (b : Bool) (e : X ⟶ Y) [CategoryTheory.IsIso e] :
    IsKind F b e := by cases b <;> [exact F.isEmbed_of_isIso e; exact F.isProj_of_isIso e]
private inductive PEStep (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm]
    [F.IsBoundedLatticeFibers] : 𝒞 → 𝒞 → Type v₂ where
  | fwd {A B : 𝒞} (proj : Bool) (f : A ⟶ B) (hf : IsKind F proj f) : PEStep F A B
  | bwd {A B : 𝒞} (proj : Bool) (f : B ⟶ A) (hf : IsKind F proj f) : PEStep F A B
private def PEStep.isProj {A B : 𝒞} : PEStep F A B → Bool | .fwd b _ _ | .bwd b _ _ => b
private def PEStep.isFwd {A B : 𝒞} : PEStep F A B → Bool
  | .fwd _ _ _ => true | .bwd _ _ _ => false
private def PEStep.isClassB {A B : 𝒞} : PEStep F A B → Bool
  | .fwd b _ _ => !b | .bwd b _ _ => b
private def PEStep.IsIso {A B : 𝒞} : PEStep F A B → Prop
  | .fwd _ f _ | .bwd _ f _ => CategoryTheory.IsIso f
private noncomputable def PEStep.toIso {A B : 𝒞} : ∀ (s : PEStep F A B), s.IsIso F → (A ≅ B)
  | .fwd _ f _, h => @asIso _ _ _ _ f h | .bwd _ f _, h => (@asIso _ _ _ _ f h).symm
private lemma PEStep.fwd_ext {A B : 𝒞} {b : Bool} {f₁ f₂ : A ⟶ B} (h : f₁ = f₂)
    (h₁ : IsKind F b f₁) (h₂ : IsKind F b f₂) : PEStep.fwd b f₁ h₁ = .fwd b f₂ h₂ := by
  subst h; rfl
private lemma PEStep.bwd_ext {A B : 𝒞} {b : Bool} {f₁ f₂ : B ⟶ A} (h : f₁ = f₂)
    (h₁ : IsKind F b f₁) (h₂ : IsKind F b f₂) : PEStep.bwd b f₁ h₁ = .bwd b f₂ h₂ := by
  subst h; rfl
private def PEStep.fwdHom {A B : 𝒞} : ∀ (s : PEStep F A B), s.isFwd F = true → (A ⟶ B)
  | .fwd _ f _, _ => f | .bwd _ _ _, h => False.elim (Bool.noConfusion h)
private lemma PEStep.toIso_hom_eq_fwdHom {A B : 𝒞} {s : PEStep F A B} (hiso : s.IsIso F)
    (hfwd : s.isFwd F = true) : (s.toIso F hiso).hom = s.fwdHom F hfwd := by
  cases s with | fwd => rfl | bwd => cases hfwd
private def PEStep.toZigzag {A B : 𝒞} : PEStep F A B → Zigzag 𝒞 A B
  | .fwd _ f _ => singleFwd f | .bwd _ f _ => singleBwd f
private noncomputable def PEStep.stepFwd {A B : 𝒞} : PEStep F A B → Fiber F A → Fiber F B
  | .fwd _ f _, X => F.dirImage f X | .bwd _ f _, X => F.invImage f X
private noncomputable def PEStep.stepBwd {A B : 𝒞} : PEStep F A B → Fiber F B → Fiber F A
  | .fwd _ f _, Y => F.invImage f Y | .bwd _ f _, Y => F.dirImage f Y

private inductive PEZigzag (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm]
    [F.IsBoundedLatticeFibers] : 𝒞 → 𝒞 → Type (max u₂ v₂) where
  | nil (G : 𝒞) : PEZigzag F G G
  | cons {A B C : 𝒞} (s : PEStep F A B) (rest : PEZigzag F B C) : PEZigzag F A C
private def PEZigzag.append {A B C : 𝒞} : PEZigzag F A B → PEZigzag F B C → PEZigzag F A C
  | .nil _, w => w | .cons s rest, w => .cons s (rest.append w)
@[simp] private lemma PEZigzag.nil_append {A B : 𝒞} (w : PEZigzag F A B) :
    (PEZigzag.nil A).append F w = w := rfl
@[simp] private lemma PEZigzag.cons_append {A B C D : 𝒞} (s : PEStep F A B)
    (r : PEZigzag F B C) (w : PEZigzag F C D) :
    (PEZigzag.cons s r).append F w = .cons s (r.append F w) := rfl
private lemma PEZigzag.append_assoc {A B C D : 𝒞} (w₁ : PEZigzag F A B) (w₂ : PEZigzag F B C)
    (w₃ : PEZigzag F C D) : (w₁.append F w₂).append F w₃ = w₁.append F (w₂.append F w₃) := by
  induction w₁ with | nil => rfl | cons _ _ ih => simp only [cons_append, ih]
private def PEZigzag.length {A B : 𝒞} : PEZigzag F A B → ℕ
  | .nil _ => 0 | .cons _ rest => rest.length + 1
private def PEZigzag.classACount {A B : 𝒞} : PEZigzag F A B → ℕ
  | .nil _ => 0 | .cons s rest => (if s.isClassB F then 0 else 1) + rest.classACount
private def PEZigzag.inversions {A B : 𝒞} : PEZigzag F A B → ℕ
  | .nil _ => 0 | .cons s rest => (if s.isClassB F then rest.classACount else 0) + rest.inversions
private def PEZigzag.bwdCount {A B : 𝒞} : PEZigzag F A B → ℕ
  | .nil _ => 0 | .cons s rest => (if s.isFwd F then 0 else 1) + rest.bwdCount
private def PEZigzag.measure {A B : 𝒞} (w : PEZigzag F A B) : ℕ × ℕ × ℕ :=
  (w.length F, w.inversions F, w.bwdCount F)
private abbrev LexRel : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
private lemma lexRel_wf : WellFounded LexRel :=
  WellFounded.prod_lex Nat.lt_wfRel.wf (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
private def PEZigzag.IsPureFwd {A B : 𝒞} : PEZigzag F A B → Prop
  | .nil _ => True | .cons s rest => s.isFwd F = true ∧ rest.IsPureFwd
private def PEZigzag.evalFwd : ∀ {A B : 𝒞} (w : PEZigzag F A B), w.IsPureFwd F → (A ⟶ B)
  | G, _, .nil _, _ => 𝟙 G | _, _, .cons s rest, h => s.fwdHom F h.1 ≫ rest.evalFwd h.2
private lemma PEZigzag.isPureFwd_append {A B C : 𝒞} {w₁ : PEZigzag F A B} {w₂ : PEZigzag F B C} :
    (w₁.append F w₂).IsPureFwd F ↔ w₁.IsPureFwd F ∧ w₂.IsPureFwd F := by
  induction w₁ with | nil => simp [IsPureFwd] | cons _ _ ih => simp [IsPureFwd, ih, and_assoc]
private lemma PEZigzag.evalFwd_append {A B C : 𝒞} (w₁ : PEZigzag F A B) (w₂ : PEZigzag F B C)
    (h₁ : w₁.IsPureFwd F) (h₂ : w₂.IsPureFwd F) :
    (w₁.append F w₂).evalFwd F ((PEZigzag.isPureFwd_append F).2 ⟨h₁, h₂⟩) =
      w₁.evalFwd F h₁ ≫ w₂.evalFwd F h₂ := by
  induction w₁ with | nil => simp [evalFwd] | cons _ _ ih => simp [evalFwd, ih w₂ h₁.2 h₂]
private def PEZigzag.toZigzag {A B : 𝒞} : PEZigzag F A B → Zigzag 𝒞 A B
  | .nil G => .nil G | .cons s rest => (s.toZigzag F).append rest.toZigzag
private lemma PEZigzag.toZigzag_append {A B C : 𝒞} (w₁ : PEZigzag F A B) (w₂ : PEZigzag F B C) :
    (w₁.append F w₂).toZigzag F = (w₁.toZigzag F).append (w₂.toZigzag F) := by induction w₁ with
  | nil => simp [toZigzag]
  | cons _ _ ih => simp only [cons_append, toZigzag, ih, Zigzag.append_assoc]
private noncomputable def PEZigzag.chaseFwd {A B : 𝒞} : PEZigzag F A B → Fiber F A → Fiber F B
  | .nil _, X => X | .cons s rest, X => rest.chaseFwd (s.stepFwd F X)
private noncomputable def PEZigzag.chaseBwd {A B : 𝒞} : PEZigzag F A B → Fiber F B → Fiber F A
  | .nil _, Y => Y | .cons s rest, Y => s.stepBwd F (rest.chaseBwd Y)
private lemma PEZigzag.chaseFwd_eq_toZigzag {A B : 𝒞} (w : PEZigzag F A B) (X : Fiber F A) :
    w.chaseFwd F X = Zigzag.chaseFwd F (w.toZigzag F) X := by induction w with
  | nil => simp [chaseFwd, toZigzag]
  | cons s _ ih => cases s <;> simp [chaseFwd, toZigzag, PEStep.toZigzag, PEStep.stepFwd, ih]
private lemma PEZigzag.chaseBwd_eq_toZigzag {A B : 𝒞} (w : PEZigzag F A B) (Y : Fiber F B) :
    w.chaseBwd F Y = Zigzag.chaseBwd F (w.toZigzag F) Y := by induction w with
  | nil => simp [chaseBwd, toZigzag]
  | cons s _ ih => cases s <;> simp [chaseBwd, toZigzag, PEStep.toZigzag, PEStep.stepBwd, ih]
private def PEZigzag.AllClassB {A B : 𝒞} : PEZigzag F A B → Prop
  | .nil _ => True | .cons s rest => s.isClassB F = true ∧ rest.AllClassB
private def PEZigzag.NoBwdProj {A B : 𝒞} : PEZigzag F A B → Prop
  | .nil _ => True | .cons s rest => (s.isFwd F = false → s.isProj F = false) ∧ rest.NoBwdProj
private def PEZigzag.NoBwdEmbed {A B : 𝒞} : PEZigzag F A B → Prop
  | .nil _ => True | .cons s rest => (s.isFwd F = false → s.isProj F = true) ∧ rest.NoBwdEmbed
private lemma PEZigzag.AllClassB.noBwdEmbed {A B : 𝒞} {w : PEZigzag F A B} (hw : w.AllClassB F) :
    w.NoBwdEmbed F := by induction w with
  | nil => trivial
  | cons s _ ih =>
      refine ⟨fun hs ↦ ?_, ih hw.2⟩; cases s with | fwd => cases hs | bwd => exact hw.1
private lemma isPureFwd_of_no_bwd {A B : 𝒞} {w : PEZigzag F A B}
    (h1 : w.NoBwdProj F) (h2 : w.NoBwdEmbed F) : w.IsPureFwd F := by induction w with
  | nil => trivial
  | cons s _ ih =>
      refine ⟨?_, ih h1.2 h2.2⟩
      cases s with | fwd => rfl | bwd => cases (h1.1 rfl).symm.trans (h2.1 rfl)
private lemma PEZigzag.toZigzag_equiv_evalFwd {A B : 𝒞} (w : PEZigzag F A B)
    (hw : w.IsPureFwd F) : Zigzag.Equiv F (w.toZigzag F) (singleFwd (w.evalFwd F hw)) := by
  induction w with
  | nil G => exact Equiv.of_step F (.nil_singleFwd G)
  | cons s rest ih => cases s with
      | bwd => exact False.elim (Bool.noConfusion hw.1)
      | fwd _ p _ =>
          have h1 := Equiv.congr_append_right F (singleFwd p) (ih hw.2)
          simp only [Zigzag.singleFwd_append] at h1; simp only [Zigzag.singleFwd_def] at h1
          rw [toZigzag, PEStep.toZigzag, Zigzag.singleFwd_append, evalFwd, PEStep.fwdHom,
            Zigzag.singleFwd_def]
          exact h1.trans (Equiv.of_step F (.compFwd p (rest.evalFwd F hw.2) (.nil _)))

/-! ### 2. Shifting, Confluence, and Equivalence Soundness in Noetherian Forms -/

section NoetherianSection

variable [F.IsModularForm] [F.IsNoetherianForm]

private lemma IsKind.comp_kind {X Y Z : 𝒞} {b : Bool} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsKind F b f) (hg : IsKind F b g) : IsKind F b (f ≫ g) := by
  cases b <;> [exact IsEmbed.comp F hf hg; exact IsProj.comp F hf hg]
private def PEStep.shiftLeft {A B C : 𝒞} (e : A ≅ B) : PEStep F B C → PEStep F A C
  | .fwd b f hf => .fwd b (e.hom ≫ f) ((isKind_of_isIso F b e.hom).comp_kind F hf)
  | .bwd b f hf => .bwd b (f ≫ e.inv) (hf.comp_kind F (isKind_of_isIso F b e.inv))
private def PEStep.shiftRight {A B C : 𝒞} : PEStep F A B → (B ≅ C) → PEStep F A C
  | .fwd b f hf, e => .fwd b (f ≫ e.hom) (hf.comp_kind F (isKind_of_isIso F b e.hom))
  | .bwd b f hf, e => .bwd b (e.inv ≫ f) ((isKind_of_isIso F b e.inv).comp_kind F hf)
@[simp] private lemma PEStep.shiftLeft_isFwd {A B C : 𝒞} (e : A ≅ B) (s : PEStep F B C) :
    (s.shiftLeft F e).isFwd F = s.isFwd F := by cases s <;> rfl
@[simp] private lemma PEStep.shiftRight_isFwd {A B C : 𝒞} (s : PEStep F A B) (e : B ≅ C) :
    (s.shiftRight F e).isFwd F = s.isFwd F := by cases s <;> rfl
private lemma PEStep.shiftLeft_isIso_iff {A B C : 𝒞} (e : A ≅ B) (s : PEStep F B C) :
    (s.shiftLeft F e).IsIso F ↔ s.IsIso F := by cases s with
  | fwd _ p _ => exact ⟨fun (_ : CategoryTheory.IsIso (e.hom ≫ p)) ↦
      IsIso.of_isIso_comp_left e.hom p, fun (_ : CategoryTheory.IsIso p) ↦ IsIso.comp_isIso⟩
  | bwd _ π _ => exact ⟨fun (_ : CategoryTheory.IsIso (π ≫ e.inv)) ↦
      IsIso.of_isIso_comp_right π e.inv, fun (_ : CategoryTheory.IsIso π) ↦ IsIso.comp_isIso⟩
private lemma PEStep.shiftRight_isIso_iff {A B C : 𝒞} (s : PEStep F A B) (e : B ≅ C) :
    (s.shiftRight F e).IsIso F ↔ s.IsIso F := by cases s with
  | fwd _ p _ => exact ⟨fun (_ : CategoryTheory.IsIso (p ≫ e.hom)) ↦
      IsIso.of_isIso_comp_right p e.hom, fun (_ : CategoryTheory.IsIso p) ↦ IsIso.comp_isIso⟩
  | bwd _ π _ => exact ⟨fun (_ : CategoryTheory.IsIso (e.inv ≫ π)) ↦
      IsIso.of_isIso_comp_left e.inv π, fun (_ : CategoryTheory.IsIso π) ↦ IsIso.comp_isIso⟩
private lemma PEStep.shiftLeft_trans {A B C D : 𝒞} (e₁ : A ≅ B) (e₂ : B ≅ C) (s : PEStep F C D) :
    s.shiftLeft F (e₁ ≪≫ e₂) = (s.shiftLeft F e₂).shiftLeft F e₁ := by
  cases s <;> [exact fwd_ext F (by simp) _ _; exact bwd_ext F (by simp) _ _]
private lemma PEStep.shiftRight_trans {A B C D : 𝒞} (s : PEStep F A B) (e₁ : B ≅ C) (e₂ : C ≅ D) :
    s.shiftRight F (e₁ ≪≫ e₂) = (s.shiftRight F e₁).shiftRight F e₂ := by
  cases s <;> [exact fwd_ext F (by simp) _ _; exact bwd_ext F (by simp) _ _]
private lemma PEStep.shiftLeft_shiftRight {A B C D : 𝒞} (e₁ : A ≅ B) (s : PEStep F B C)
    (e₂ : C ≅ D) : (s.shiftRight F e₂).shiftLeft F e₁ = (s.shiftLeft F e₁).shiftRight F e₂ := by
  cases s <;> [exact fwd_ext F (by simp) _ _; exact bwd_ext F (by simp) _ _]
private lemma PEStep.shiftLeft_refl {A B : 𝒞} (s : PEStep F A B) :
    s.shiftLeft F (Iso.refl A) = s := by
  cases s <;> [exact fwd_ext F (by simp) _ _; exact bwd_ext F (by simp) _ _]
private lemma PEStep.shiftRight_refl {A B : 𝒞} (s : PEStep F A B) :
    s.shiftRight F (Iso.refl B) = s := by
  cases s <;> [exact fwd_ext F (by simp) _ _; exact bwd_ext F (by simp) _ _]
private lemma asIso_inv_eq {A B : 𝒞} (f : A ⟶ B) (h : CategoryTheory.IsIso f) {g : B ⟶ A}
    (hg : f ≫ g = 𝟙 A) : (@asIso _ _ _ _ f h).inv = g := by
  have : CategoryTheory.IsIso f := h; rw [← cancel_epi f, hg]; exact @IsIso.hom_inv_id _ _ _ _ f h
private lemma PEStep.shiftLeft_toIso {A B C : 𝒞} (e : A ≅ B) {s : PEStep F B C} (hs : s.IsIso F) :
    (s.shiftLeft F e).toIso F ((s.shiftLeft_isIso_iff F e).2 hs) = e ≪≫ s.toIso F hs := by
  cases s with
  | fwd => exact Iso.ext rfl
  | bwd _ f _ =>
      apply Iso.ext; dsimp [shiftLeft, toIso]; exact asIso_inv_eq _ _
        (by rw [Category.assoc, Iso.inv_hom_id_assoc]; exact (@asIso _ _ _ _ f hs).hom_inv_id)
private lemma PEStep.shiftRight_toIso {A B C : 𝒞} {s : PEStep F A B} (hs : s.IsIso F)
    (e : B ≅ C) :
    (s.shiftRight F e).toIso F ((s.shiftRight_isIso_iff F e).2 hs) = s.toIso F hs ≪≫ e := by
  cases s with
  | fwd => exact Iso.ext rfl
  | bwd _ f _ =>
      apply Iso.ext; dsimp [shiftRight, toIso]
      have hfi : f ≫ (@asIso _ _ _ _ f hs).inv = 𝟙 _ := (@asIso _ _ _ _ f hs).hom_inv_id
      exact asIso_inv_eq _ _
        (by rw [Category.assoc, ← Category.assoc f, hfi, Category.id_comp, Iso.inv_hom_id])
private lemma PEStep.fwdHom_shiftLeft {A B C : 𝒞} (e : A ≅ B) {s : PEStep F B C}
    (hs : s.isFwd F = true) :
    (s.shiftLeft F e).fwdHom F (by simpa using hs) = e.hom ≫ s.fwdHom F hs := by
  cases s with | fwd => rfl | bwd => cases hs
private lemma PEStep.fwdHom_shiftRight {A B C : 𝒞} {s : PEStep F A B} (hs : s.isFwd F = true)
    (e : B ≅ C) : (s.shiftRight F e).fwdHom F (by simpa using hs) = s.fwdHom F hs ≫ e.hom := by
  cases s with | fwd => rfl | bwd => cases hs

private inductive MidIsoStep : ∀ {A B : 𝒞}, PEZigzag F A B → PEZigzag F A B → Prop where
  | nodeIso {A B B' C D : 𝒞} (s₁ : PEStep F A B) (s₂ : PEStep F B C) (e : B ≅ B')
      (rest : PEZigzag F C D) : MidIsoStep (.cons s₁ (.cons s₂ rest))
        (.cons (s₁.shiftRight F e) (.cons (s₂.shiftLeft F e.symm) rest))
  | tail {A B C : 𝒞} (s : PEStep F A B) {w₁ w₂ : PEZigzag F B C} (h : MidIsoStep w₁ w₂) :
      MidIsoStep (.cons s w₁) (.cons s w₂)
private lemma MidIsoStep.symm {A B : 𝒞} {w₁ w₂ : PEZigzag F A B} (h : MidIsoStep F w₁ w₂) :
    MidIsoStep F w₂ w₁ := by induction h with
  | nodeIso s₁ s₂ e rest =>
      have h1 := MidIsoStep.nodeIso (s₁.shiftRight F e) (s₂.shiftLeft F e.symm) e.symm rest
      rwa [← PEStep.shiftRight_trans, Iso.self_symm_id, PEStep.shiftRight_refl,
        ← PEStep.shiftLeft_trans, Iso.symm_self_id, PEStep.shiftLeft_refl] at h1
  | tail s _ ih => exact .tail s ih
private abbrev MidIsoChain {A B : 𝒞} (w₁ w₂ : PEZigzag F A B) : Prop :=
  Relation.ReflTransGen (MidIsoStep F) w₁ w₂
private lemma MidIsoChain.symm {A B : 𝒞} {w₁ w₂ : PEZigzag F A B} (h : MidIsoChain F w₁ w₂) :
    MidIsoChain F w₂ w₁ := by
  induction h with | refl => exact .refl | tail _ hb ih => exact .trans (.single hb.symm) ih
private inductive IsoBaseStep : ∀ {A B : 𝒞}, PEZigzag F A B → PEZigzag F A B → Prop where
  | mid {A B : 𝒞} {w₁ w₂ : PEZigzag F A B} (h : MidIsoStep F w₁ w₂) : IsoBaseStep w₁ w₂
  | singleFwdIso {A B : 𝒞} (p : A ⟶ B) (hp : F.IsProj p) (hι : F.IsEmbed p) :
      IsoBaseStep (.cons (.fwd true p hp) (.nil B)) (.cons (.fwd false p hι) (.nil B))
  | singleFwdIsoSymm {A B : 𝒞} (p : A ⟶ B) (hp : F.IsProj p) (hι : F.IsEmbed p) :
      IsoBaseStep (.cons (.fwd false p hι) (.nil B)) (.cons (.fwd true p hp) (.nil B))
private lemma IsoBaseStep.symm {A B : 𝒞} {w₁ w₂ : PEZigzag F A B} (h : IsoBaseStep F w₁ w₂) :
    IsoBaseStep F w₂ w₁ := by cases h with
  | mid h => exact .mid h.symm | singleFwdIso p hp hι => exact .singleFwdIsoSymm p hp hι
  | singleFwdIsoSymm p hp hι => exact .singleFwdIso p hp hι
private abbrev IsoChain {A B : 𝒞} (w₁ w₂ : PEZigzag F A B) : Prop :=
  Relation.ReflTransGen (IsoBaseStep F) w₁ w₂
private lemma IsoChain.symm {A B : 𝒞} {w₁ w₂ : PEZigzag F A B} (h : IsoChain F w₁ w₂) :
    IsoChain F w₂ w₁ := by
  induction h with | refl => exact .refl | tail _ hb ih => exact .trans (.single hb.symm) ih
private lemma IsoBaseStep.isPureFwd_iff {A B : 𝒞} {w₁ w₂ : PEZigzag F A B}
    (h : IsoBaseStep F w₁ w₂) : w₁.IsPureFwd F ↔ w₂.IsPureFwd F := by cases h with
  | mid h =>
      induction h with
      | nodeIso => simp [PEZigzag.IsPureFwd] | tail _ _ ih => simp [PEZigzag.IsPureFwd, ih]
  | singleFwdIso | singleFwdIsoSymm => simp [PEZigzag.IsPureFwd, PEStep.isFwd]
private lemma IsoBaseStep.evalFwd_eq {A B : 𝒞} {w₁ w₂ : PEZigzag F A B}
    (h : IsoBaseStep F w₁ w₂) (h₁ : w₁.IsPureFwd F) (h₂ : w₂.IsPureFwd F) :
    w₁.evalFwd F h₁ = w₂.evalFwd F h₂ := by cases h with
  | mid h =>
      induction h with
      | nodeIso _ _ e _ => simp only [PEZigzag.evalFwd, PEStep.fwdHom_shiftRight F h₁.1 e,
          PEStep.fwdHom_shiftLeft F e.symm h₁.2.1, Category.assoc, Iso.symm_hom,
          Iso.hom_inv_id_assoc]
      | tail _ _ ih => simp only [PEZigzag.evalFwd, ih h₁.2 h₂.2]
  | singleFwdIso | singleFwdIsoSymm => simp [PEZigzag.evalFwd, PEStep.fwdHom]
private lemma IsoChain.isPureFwd_iff {A B : 𝒞} {w₁ w₂ : PEZigzag F A B} (h : IsoChain F w₁ w₂) :
    w₁.IsPureFwd F ↔ w₂.IsPureFwd F := by
  induction h with | refl => rfl | tail _ hb ih => exact ih.trans hb.isPureFwd_iff
private lemma IsoChain.evalFwd_eq {A B : 𝒞} {w₁ w₂ : PEZigzag F A B} (h : IsoChain F w₁ w₂)
    (h₁ : w₁.IsPureFwd F) (h₂ : w₂.IsPureFwd F) : w₁.evalFwd F h₁ = w₂.evalFwd F h₂ := by
  induction h with
  | refl => rfl
  | tail hab hb ih =>
      have hm := (IsoChain.isPureFwd_iff F hab).1 h₁; exact (ih hm).trans (hb.evalFwd_eq F hm h₂)

private inductive LocalPairStep :
    ∀ {A B C : 𝒞}, PEStep F A B → PEStep F B C → PEZigzag F A C → Prop where
  | compFwd {A B C : 𝒞} (b : Bool) (p₁ : A ⟶ B) (hp₁ : IsKind F b p₁) (p₂ : B ⟶ C)
      (hp₂ : IsKind F b p₂) : LocalPairStep (.fwd b p₁ hp₁) (.fwd b p₂ hp₂)
        (.cons (.fwd b (p₁ ≫ p₂) (hp₁.comp_kind F hp₂)) (.nil C))
  | compBwd {A B C : 𝒞} (b : Bool) (π₁ : B ⟶ A) (hπ₁ : IsKind F b π₁) (π₂ : C ⟶ B)
      (hπ₂ : IsKind F b π₂) : LocalPairStep (.bwd b π₁ hπ₁) (.bwd b π₂ hπ₂)
        (.cons (.bwd b (π₂ ≫ π₁) (hπ₂.comp_kind F hπ₁)) (.nil C))
  | swapFwd {A B C I : 𝒞} (ι : A ⟶ B) (hι : F.IsEmbed ι) (π : B ⟶ C) (hπ : F.IsProj π)
      (p' : A ⟶ I) (hp' : F.IsProj p') (ι' : I ⟶ C) (hι' : F.IsEmbed ι')
      (hfac : ι ≫ π = p' ≫ ι') : LocalPairStep (.fwd false ι hι) (.fwd true π hπ)
        (.cons (.fwd true p' hp') (.cons (.fwd false ι' hι') (.nil C)))
  | swapBwd {A B C I : 𝒞} (π : B ⟶ A) (hπ : F.IsProj π) (ι : C ⟶ B) (hι : F.IsEmbed ι)
      (p' : C ⟶ I) (hp' : F.IsProj p') (ι' : I ⟶ A) (hι' : F.IsEmbed ι')
      (hfac : ι ≫ π = p' ≫ ι') : LocalPairStep (.bwd true π hπ) (.bwd false ι hι)
        (.cons (.bwd false ι' hι') (.cons (.bwd true p' hp') (.nil C)))
  | swapPullback {A B C M : 𝒞} (ι₁ : A ⟶ B) (ι₂ : C ⟶ B) (u : M ⟶ A) (v : M ⟶ C)
      (sq : PullbackEmbedSquare F ι₁ ι₂ u v) :
      LocalPairStep (.fwd false ι₁ sq.isEmbed_left) (.bwd false ι₂ sq.isEmbed_right)
        (.cons (.bwd false u sq.isEmbed_fst) (.cons (.fwd false v sq.isEmbed_snd) (.nil C)))
  | swapPushout {A B C Q : 𝒞} (π₁ : B ⟶ A) (π₂ : B ⟶ C) (p : A ⟶ Q) (q : C ⟶ Q)
      (sq : PushoutProjSquare F π₁ π₂ p q) :
      LocalPairStep (.bwd true π₁ sq.isProj_left) (.fwd true π₂ sq.isProj_right)
        (.cons (.fwd true p sq.isProj_fst) (.cons (.bwd true q sq.isProj_snd) (.nil C)))
  | absorbLeft {A B C : 𝒞} (s₁ : PEStep F A B) (hs₁ : s₁.IsIso F) (s₂ : PEStep F B C) :
      LocalPairStep s₁ s₂ (.cons (s₂.shiftLeft F (s₁.toIso F hs₁)) (.nil C))
  | absorbRight {A B C : 𝒞} (s₁ : PEStep F A B) (s₂ : PEStep F B C) (hs₂ : s₂.IsIso F) :
      LocalPairStep s₁ s₂ (.cons (s₁.shiftRight F (s₂.toIso F hs₂)) (.nil C))

private inductive RedexStep : ∀ {A B : 𝒞}, PEZigzag F A B → PEZigzag F A B → Prop where
  | head {A B C D : 𝒞} (s₁ : PEStep F A B) (s₂ : PEStep F B C) (rest : PEZigzag F C D)
      {rhs : PEZigzag F A C} (h : LocalPairStep F s₁ s₂ rhs) :
      RedexStep (.cons s₁ (.cons s₂ rest)) (rhs.append F rest)
  | tail {A B C : 𝒞} (s : PEStep F A B) {w₁ w₂ : PEZigzag F B C} (h : RedexStep w₁ w₂) :
      RedexStep (.cons s w₁) (.cons s w₂)
private abbrev RedexStar {A B : 𝒞} (w₁ w₂ : PEZigzag F A B) : Prop :=
  Relation.ReflTransGen (RedexStep F) w₁ w₂
private lemma RedexStep.append_left {A B C : 𝒞} {w₁ w₂ : PEZigzag F A B}
    (h : RedexStep F w₁ w₂) (r : PEZigzag F B C) :
    RedexStep F (w₁.append F r) (w₂.append F r) := by induction h with
  | head s₁ s₂ rest hloc =>
      rw [PEZigzag.cons_append, PEZigzag.cons_append, PEZigzag.append_assoc]
      exact RedexStep.head s₁ s₂ (rest.append F r) hloc
  | tail s _ ih => exact .tail s (ih r)
private lemma RedexStep.append_right {A B C : 𝒞} (w : PEZigzag F A B) {r₁ r₂ : PEZigzag F B C}
    (h : RedexStep F r₁ r₂) : RedexStep F (w.append F r₁) (w.append F r₂) := by
  induction w with | nil => exact h | cons s _ ih => exact .tail s (ih h)
private lemma RedexStar.append_left {A B C : 𝒞} {w₁ w₂ : PEZigzag F A B}
    (h : RedexStar F w₁ w₂) (r : PEZigzag F B C) :
    RedexStar F (w₁.append F r) (w₂.append F r) := by
  induction h with | refl => exact .refl | tail _ hb ih => exact .tail ih (hb.append_left F r)
private lemma RedexStar.cons {A B C : 𝒞} (s : PEStep F A B) {w₁ w₂ : PEZigzag F B C}
    (h : RedexStar F w₁ w₂) : RedexStar F (.cons s w₁) (.cons s w₂) := by
  induction h with | refl => exact .refl | tail _ hb ih => exact .tail ih (.tail s hb)
private lemma RedexStar.three {A B : 𝒞} {a b c d : PEZigzag F A B}
    (h1 : RedexStep F a b) (h2 : RedexStep F b c) (h3 : RedexStep F c d) : RedexStar F a d :=
  .head h1 (.head h2 (.single h3))
private inductive Step : ∀ {A B : 𝒞}, PEZigzag F A B → PEZigzag F A B → Prop where
  | redex {A B : 𝒞} {w₁ w₂ : PEZigzag F A B} (h : RedexStep F w₁ w₂) : Step w₁ w₂
  | idFwd {A : 𝒞} (b : Bool) (h : IsKind F b (𝟙 A)) :
      Step (.cons (.fwd b (𝟙 A) h) (.nil A)) (.nil A)
  | flipBwd {A B : 𝒞} (b : Bool) (π : B ⟶ A) (hπ : IsKind F b π) (hiso : CategoryTheory.IsIso π) :
      Step (.cons (.bwd b π hπ) (.nil B))
        (.cons (.fwd b (@CategoryTheory.inv _ _ _ _ π hiso) (isKind_of_isIso F b _)) (.nil B))
private abbrev StepStar {A B : 𝒞} (w₁ w₂ : PEZigzag F A B) : Prop :=
  Relation.ReflTransGen (Step F) w₁ w₂
private def JoinMod {A B : 𝒞} (w₁ w₂ : PEZigzag F A B) : Prop :=
  ∃ x y, StepStar F w₁ x ∧ StepStar F w₂ y ∧ IsoChain F x y
private lemma JoinMod.symm {A B : 𝒞} {w₁ w₂ : PEZigzag F A B} (h : JoinMod F w₁ w₂) :
    JoinMod F w₂ w₁ := let ⟨x, y, hx, hy, hxy⟩ := h; ⟨y, x, hy, hx, hxy.symm⟩
private lemma RedexStep.measure_lt {A B : 𝒞} {w₁ w₂ : PEZigzag F A B} (h : RedexStep F w₁ w₂) :
    w₂.length F < w₁.length F ∨ (w₂.length F = w₁.length F ∧
      w₂.classACount F = w₁.classACount F ∧ w₂.inversions F < w₁.inversions F) := by
  induction h with
  | head _ _ _ hloc => cases hloc with
      | compFwd | compBwd | absorbLeft | absorbRight =>
          left; dsimp only [PEZigzag.append, PEZigzag.length]; omega
      | swapFwd | swapBwd | swapPullback | swapPushout =>
          right; simp only [PEZigzag.cons_append, PEZigzag.nil_append, PEZigzag.length,
            PEZigzag.classACount, PEZigzag.inversions, PEStep.isClassB, Bool.not_true,
            Bool.not_false, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, by omega, by omega⟩
  | tail _ _ ih =>
      rcases ih with hl | ⟨hl, ha, hi⟩
      · left; dsimp only [PEZigzag.length]; omega
      · right; dsimp only [PEZigzag.length, PEZigzag.classACount, PEZigzag.inversions]
        rw [hl, ha]; exact ⟨rfl, rfl, Nat.add_lt_add_left hi _⟩
private lemma Step.measure_lt {A B : 𝒞} {w₁ w₂ : PEZigzag F A B} (h : Step F w₁ w₂) :
    LexRel (w₂.measure F) (w₁.measure F) := by cases h with
  | redex hr =>
      rcases hr.measure_lt with hl | ⟨hl, _, hi⟩
      · exact Prod.Lex.left _ _ hl
      · dsimp [PEZigzag.measure]; rw [hl]; exact Prod.Lex.right _ (Prod.Lex.left _ _ hi)
  | idFwd => exact Prod.Lex.left _ _ (by dsimp [PEZigzag.measure, PEZigzag.length]; omega)
  | flipBwd b => cases b <;> exact Prod.Lex.right _ (Prod.Lex.right _ Nat.zero_lt_one)
private lemma LocalPairStep.isPureFwd {A B C : 𝒞} {s₁ : PEStep F A B} {s₂ : PEStep F B C}
    {rhs : PEZigzag F A C} (h : LocalPairStep F s₁ s₂ rhs)
    (hs₁ : s₁.isFwd F = true) (hs₂ : s₂.isFwd F = true) : rhs.IsPureFwd F ∧
      ∀ (h' : rhs.IsPureFwd F), rhs.evalFwd F h' = s₁.fwdHom F hs₁ ≫ s₂.fwdHom F hs₂ := by
  cases h with
  | compFwd => exact ⟨⟨rfl, trivial⟩, fun _ ↦ by simp [PEZigzag.evalFwd, PEStep.fwdHom]⟩
  | swapFwd _ _ _ _ _ _ _ _ hfac =>
      exact ⟨⟨rfl, rfl, trivial⟩, fun _ ↦ by simp [PEZigzag.evalFwd, PEStep.fwdHom, hfac]⟩
  | absorbLeft s₁ hs₁' s₂ =>
      refine ⟨⟨by simpa using hs₂, trivial⟩, fun _ ↦ ?_⟩
      rw [PEZigzag.evalFwd, PEZigzag.evalFwd, Category.comp_id,
        PEStep.fwdHom_shiftLeft F (s₁.toIso F hs₁') hs₂, PEStep.toIso_hom_eq_fwdHom F hs₁' hs₁]
  | absorbRight s₁ s₂ hs₂' =>
      refine ⟨⟨by simpa using hs₁, trivial⟩, fun _ ↦ ?_⟩
      rw [PEZigzag.evalFwd, PEZigzag.evalFwd, Category.comp_id,
        PEStep.fwdHom_shiftRight F hs₁ (s₂.toIso F hs₂'), PEStep.toIso_hom_eq_fwdHom F hs₂' hs₂]
  | _ => simp [PEStep.isFwd] at hs₁ hs₂
private lemma Step.isPureFwd {A B : 𝒞} {w₁ w₂ : PEZigzag F A B}
    (h : Step F w₁ w₂) (h₁ : w₁.IsPureFwd F) :
    w₂.IsPureFwd F ∧ ∀ (h₂ : w₂.IsPureFwd F), w₁.evalFwd F h₁ = w₂.evalFwd F h₂ := by cases h with
  | redex hr => induction hr with
      | head _ _ rest hloc =>
          obtain ⟨hpr, hev⟩ := hloc.isPureFwd F h₁.1 h₁.2.1
          refine ⟨(PEZigzag.isPureFwd_append F).2 ⟨hpr, h₁.2.2⟩, fun _ ↦ ?_⟩
          rw [PEZigzag.evalFwd_append F _ rest hpr h₁.2.2, hev hpr]
          simp [PEZigzag.evalFwd, Category.assoc]
      | tail _ _ ih =>
          obtain ⟨h2, hev⟩ := ih h₁.2
          exact ⟨⟨h₁.1, h2⟩, fun _ ↦ by simp [PEZigzag.evalFwd, hev h2]⟩
  | idFwd => exact ⟨trivial, fun _ ↦ by simp [PEZigzag.evalFwd, PEStep.fwdHom]⟩
  | flipBwd => exact False.elim (Bool.noConfusion h₁.1)
private lemma StepStar.isPureFwd {A B : 𝒞} {w₁ w₂ : PEZigzag F A B}
    (h : StepStar F w₁ w₂) (h₁ : w₁.IsPureFwd F) :
    w₂.IsPureFwd F ∧ ∀ (h₂ : w₂.IsPureFwd F), w₁.evalFwd F h₁ = w₂.evalFwd F h₂ := by
  induction h with
  | refl => exact ⟨h₁, fun _ ↦ rfl⟩
  | tail _ hb ih =>
      obtain ⟨hm, hev₁⟩ := ih; obtain ⟨h2, hev₂⟩ := hb.isPureFwd F hm
      exact ⟨h2, fun _ ↦ (hev₁ hm).trans (hev₂ h2)⟩
private lemma redex_absorbRight_eq {A B C D : 𝒞} (s₁ : PEStep F A B) (s₂ : PEStep F B C)
    (hs₂ : s₂.IsIso F) (rest : PEZigzag F C D) {s₁' : PEStep F A C}
    (h : s₁.shiftRight F (s₂.toIso F hs₂) = s₁') :
    RedexStep F (.cons s₁ (.cons s₂ rest)) (.cons s₁' rest) :=
  h ▸ .head _ _ _ (.absorbRight s₁ s₂ hs₂)
private lemma redex_absorbLeft_eq {A B C D : 𝒞} (s₁ : PEStep F A B) (hs₁ : s₁.IsIso F)
    (s₂ : PEStep F B C) (rest : PEZigzag F C D) {s₂' : PEStep F A C}
    (h : s₂.shiftLeft F (s₁.toIso F hs₁) = s₂') :
    RedexStep F (.cons s₁ (.cons s₂ rest)) (.cons s₂' rest) :=
  h ▸ .head _ _ _ (.absorbLeft s₁ hs₁ s₂)
private lemma midIso_nodeIso_eq {A B B' C D : 𝒞} {s₁ : PEStep F A B} (s₂ : PEStep F B C)
    (e : B ≅ B') (rest : PEZigzag F C D) {s₁' : PEStep F A B'} (h : s₁.shiftRight F e = s₁') :
    MidIsoStep F (.cons s₁ (.cons s₂ rest)) (.cons s₁' (.cons (s₂.shiftLeft F e.symm) rest)) :=
  h ▸ .nodeIso s₁ s₂ e rest
private lemma midIso_nodeIso_right_eq {A B B' C D : 𝒞} (s₀ : PEStep F A B) {s₁ : PEStep F B C}
    (e : B ≅ B') (rest : PEZigzag F C D) {s₁' : PEStep F B' C} (h : s₁.shiftLeft F e.symm = s₁') :
    MidIsoStep F (.cons s₀ (.cons s₁ rest)) (.cons (s₀.shiftRight F e) (.cons s₁' rest)) :=
  h ▸ .nodeIso s₀ s₁ e rest
private lemma midIso_nodeIso_symm {A B B' C D : 𝒞} (s₁ : PEStep F A B) (e : B ≅ B')
    (s₃ : PEStep F B' C) (rest : PEZigzag F C D) : MidIsoStep F
      (.cons (s₁.shiftRight F e) (.cons s₃ rest)) (.cons s₁ (.cons (s₃.shiftLeft F e) rest)) := by
  have h1 := (MidIsoStep.nodeIso s₁ (s₃.shiftLeft F e) e rest).symm
  rwa [← PEStep.shiftLeft_trans, Iso.symm_self_id, PEStep.shiftLeft_refl] at h1
private lemma redex_tail_absR {A B C D E : 𝒞} (s₀ : PEStep F A B) (s₁ : PEStep F B C)
    {s₂ : PEStep F C D} (hs₂ : s₂.IsIso F) {e : C ≅ D} (he : s₂.toIso F hs₂ = e)
    (r : PEZigzag F D E) :
    RedexStep F (.cons s₀ (.cons s₁ (.cons s₂ r))) (.cons s₀ (.cons (s₁.shiftRight F e) r)) :=
  he ▸ .tail s₀ (.head s₁ s₂ r (.absorbRight s₁ s₂ hs₂))
private lemma redex_head_absL {A' A B C D : 𝒞} {s₀ : PEStep F A' A} (hs₀ : s₀.IsIso F)
    {e : A' ≅ A} (he : s₀.toIso F hs₀ = e) (s₁ : PEStep F A B) (s₂ : PEStep F B C)
    (r : PEZigzag F C D) :
    RedexStep F (.cons s₀ (.cons s₁ (.cons s₂ r))) (.cons (s₁.shiftLeft F e) (.cons s₂ r)) :=
  he ▸ .head s₀ s₁ (.cons s₂ r) (.absorbLeft s₀ hs₀ s₁)
private lemma localPairStep_append_midIso {A B C D : 𝒞} {s₀ : PEStep F A B} {s₁ : PEStep F B C}
    {rhs : PEZigzag F A C} (h : LocalPairStep F s₀ s₁ rhs) {r₁ r₂ : PEZigzag F C D}
    (hm : MidIsoStep F r₁ r₂) : MidIsoStep F (rhs.append F r₁) (rhs.append F r₂) := by
  cases h <;> simp only [PEZigzag.cons_append, PEZigzag.nil_append] <;>
    first | exact .tail _ hm | exact .tail _ (.tail _ hm)
private def RedexJoin {A B : 𝒞} (w₁ w₂ : PEZigzag F A B) : Prop :=
  (∃ x y, RedexStar F w₁ x ∧ RedexStar F w₂ y ∧ MidIsoChain F x y) ∨
  (∃ (s₁ s₂ : PEStep F A B) (h₁ : s₁.IsIso F) (h₂ : s₂.IsIso F),
    w₁ = .cons s₁ (.nil B) ∧ w₂ = .cons s₂ (.nil B) ∧ s₁.toIso F h₁ = s₂.toIso F h₂)
private lemma RedexJoin.join {A B : 𝒞} {w₁ w₂ m : PEZigzag F A B}
    (h₁ : RedexStar F w₁ m) (h₂ : RedexStar F w₂ m) : RedexJoin F w₁ w₂ :=
  Or.inl ⟨m, m, h₁, h₂, .refl⟩
private lemma RedexJoin.single_both {A B : 𝒞} {w₁ w₂ m : PEZigzag F A B}
    (h₁ : RedexStep F w₁ m) (h₂ : RedexStep F w₂ m) : RedexJoin F w₁ w₂ :=
  Or.inl ⟨m, m, .single h₁, .single h₂, .refl⟩
private lemma RedexJoin.join₂₁ {A B : 𝒞} {w₁ w₂ a m : PEZigzag F A B} (h1a : RedexStep F w₁ a)
    (h1b : RedexStep F a m) (h2 : RedexStep F w₂ m) : RedexJoin F w₁ w₂ :=
  Or.inl ⟨m, m, .head h1a (.single h1b), .single h2, .refl⟩
private lemma RedexJoin.mid_nodeIso {A B B' C D : 𝒞} {s₁ : PEStep F A B} {s₂ : PEStep F B C}
    (e : B ≅ B') {t₁ : PEStep F A B'} {t₂ : PEStep F B' C} (rest : PEZigzag F C D)
    (h1 : s₁.shiftRight F e = t₁) (h2 : s₂.shiftLeft F e.symm = t₂) :
    RedexJoin F (.cons s₁ (.cons s₂ rest)) (.cons t₁ (.cons t₂ rest)) :=
  Or.inl ⟨_, _, .refl, .refl, .single (h1 ▸ h2 ▸ .nodeIso s₁ s₂ e rest)⟩
private lemma RedexJoin.symm {A B : 𝒞} {w₁ w₂ : PEZigzag F A B} (h : RedexJoin F w₁ w₂) :
    RedexJoin F w₂ w₁ := by
  rcases h with ⟨x, y, hx, hy, hm⟩ | ⟨s₁, s₂, h₁, h₂, rfl, rfl, heq⟩
  · exact Or.inl ⟨y, x, hy, hx, MidIsoChain.symm F hm⟩
  · exact Or.inr ⟨s₂, s₁, h₂, h₁, rfl, rfl, heq.symm⟩
private lemma RedexJoin.cons {A B C : 𝒞} (s : PEStep F A B) {w₁ w₂ : PEZigzag F B C}
    (h : RedexJoin F w₁ w₂) : RedexJoin F (.cons s w₁) (.cons s w₂) := by
  have hm_cons {x y : PEZigzag F B C} (hm : MidIsoChain F x y) :
      MidIsoChain F (.cons s x) (.cons s y) := by
    induction hm with | refl => exact .refl | tail _ hb ih => exact .tail ih (.tail s hb)
  rcases h with ⟨x, y, hx, hy, hm⟩ | ⟨s₁, s₂, h₁, h₂, rfl, rfl, heq⟩
  · exact Or.inl ⟨_, _, RedexStar.cons F s hx, RedexStar.cons F s hy, hm_cons hm⟩
  · exact RedexJoin.single_both F (.head s s₁ (.nil C) (.absorbRight s s₁ h₁))
      (heq ▸ .head s s₂ (.nil C) (.absorbRight s s₂ h₂))
private lemma length_one_isIso_joinMod {A B : 𝒞} (s₁ s₂ : PEStep F A B) (h₁ : s₁.IsIso F)
    (h₂ : s₂.IsIso F) (heq : s₁.toIso F h₁ = s₂.toIso F h₂) :
    JoinMod F (.cons s₁ (.nil B)) (.cons s₂ (.nil B)) := by
  have to_fwd (s : PEStep F A B) (hs : s.IsIso F) :
      ∃ t : PEStep F A B, StepStar F (.cons s (.nil B)) (.cons t (.nil B)) ∧
        ∃ ht : t.IsIso F, t.isFwd F = true ∧ t.toIso F ht = s.toIso F hs := by cases s with
    | fwd b p hp => exact ⟨.fwd b p hp, .refl, hs, rfl, rfl⟩
    | bwd b π hπ =>
        have : CategoryTheory.IsIso π := hs; exact ⟨_, .single (.flipBwd b π hπ this),
          inferInstanceAs (CategoryTheory.IsIso (CategoryTheory.inv π)), rfl, Iso.ext rfl⟩
  obtain ⟨t₁, ht₁, h₁', hf₁, he₁⟩ := to_fwd s₁ h₁; obtain ⟨t₂, ht₂, h₂', hf₂, he₂⟩ := to_fwd s₂ h₂
  have hhom : t₁.fwdHom F hf₁ = t₂.fwdHom F hf₂ := by
    rw [← PEStep.toIso_hom_eq_fwdHom F h₁' hf₁, ← PEStep.toIso_hom_eq_fwdHom F h₂' hf₂,
      he₁, he₂, heq]
  refine ⟨.cons t₁ (.nil B), .cons t₂ (.nil B), ht₁, ht₂, ?_⟩
  cases t₁ with
  | bwd => cases hf₁
  | fwd b₁ p₁ hp₁ => cases t₂ with
      | bwd => cases hf₂
      | fwd b₂ p₂ hp₂ =>
          have hpeq : p₁ = p₂ := hhom; subst hpeq; cases b₁ <;> cases b₂ <;> first
            | exact .refl | exact .single (.singleFwdIsoSymm p₁ hp₂ hp₁)
            | exact .single (.singleFwdIso p₁ hp₁ hp₂)
private lemma RedexJoin.to_joinMod {A B : 𝒞} {w₁ w₂ : PEZigzag F A B} (h : RedexJoin F w₁ w₂) :
    JoinMod F w₁ w₂ := by
  rcases h with ⟨x, y, hx, hy, hm⟩ | ⟨s₁, s₂, h₁, h₂, rfl, rfl, heq⟩
  · exact ⟨x, y, Relation.ReflTransGen.mono (fun _ _ h ↦ .redex h) _ _ hx,
      Relation.ReflTransGen.mono (fun _ _ h ↦ .redex h) _ _ hy,
      Relation.ReflTransGen.mono (fun _ _ h ↦ .mid h) _ _ hm⟩
  · exact length_one_isIso_joinMod F s₁ s₂ h₁ h₂ heq
private lemma JoinMod.of_redexStar {A B : 𝒞} {w₁ w₂ m : PEZigzag F A B}
    (h₁ : RedexStar F w₁ m) (h₂ : RedexStar F w₂ m) : JoinMod F w₁ w₂ :=
  (RedexJoin.join F h₁ h₂).to_joinMod F
private lemma JoinMod.of_redexStar_mid {A B : 𝒞} {w₁ w₂ x y : PEZigzag F A B}
    (h₁ : RedexStar F w₁ x) (h₂ : RedexStar F w₂ y) (hm : MidIsoStep F x y) : JoinMod F w₁ w₂ :=
  RedexJoin.to_joinMod F (Or.inl ⟨x, y, h₁, h₂, .single hm⟩)
private lemma JoinMod.cons_single_iso {A B C : 𝒞} (s : PEStep F A B) {t₁ t₂ : PEStep F B C}
    (h₁ : t₁.IsIso F) (h₂ : t₂.IsIso F) (he : t₁.toIso F h₁ = t₂.toIso F h₂) :
    JoinMod F (.cons s (.cons t₁ (.nil C))) (.cons s (.cons t₂ (.nil C))) :=
  ⟨_, _, .single (.redex (redex_absorbRight_eq F s t₁ h₁ (.nil C) rfl)),
    .single (.redex (redex_absorbRight_eq F s t₂ h₂ (.nil C)
      (congrArg (s.shiftRight F) he.symm))), .refl⟩
private lemma Step.cons_joinMod {A B C : 𝒞} (s : PEStep F A B) {w₁ w₂ : PEZigzag F B C}
    (h : Step F w₁ w₂) : JoinMod F (.cons s w₁) (.cons s w₂) := by cases h with
  | redex hr => exact ⟨_, _, .single (.redex (.tail s hr)), .refl, .refl⟩
  | idFwd =>
      exact ⟨_, _, .single (.redex (redex_absorbRight_eq F s _
        (inferInstanceAs (CategoryTheory.IsIso (𝟙 B))) (.nil B)
        (by cases s <;> simp [PEStep.shiftRight, PEStep.toIso]))), .refl, .refl⟩
  | flipBwd b π hπ hiso =>
      have : CategoryTheory.IsIso π := hiso
      exact JoinMod.cons_single_iso F s (show PEStep.IsIso F (.bwd b π hπ) from hiso)
        (inferInstanceAs (CategoryTheory.IsIso (CategoryTheory.inv π))) (Iso.ext rfl)
private def StepNormal {A B : 𝒞} (w : PEZigzag F A B) : Prop := ∀ w', ¬ Step F w w'
private lemma exists_stepNormal {A B : 𝒞} (w : PEZigzag F A B) :
    ∃ w', StepStar F w w' ∧ StepNormal F w' := by
  suffices ∀ (m : ℕ × ℕ × ℕ) (w : PEZigzag F A B), w.measure F = m →
      ∃ w', StepStar F w w' ∧ StepNormal F w' from this _ w rfl
  intro m; induction m using lexRel_wf.induction with | h m ih =>
    intro w hm
    classical
    by_cases h : ∃ w₁, Step F w w₁
    · obtain ⟨w₁, hw₁⟩ := h; obtain ⟨w', hstar, hnorm⟩ := ih _ (hm ▸ hw₁.measure_lt F) w₁ rfl
      exact ⟨w', Relation.ReflTransGen.head hw₁ hstar, hnorm⟩
    · exact ⟨w, .refl, fun w₁ hw₁ ↦ h ⟨w₁, hw₁⟩⟩
private lemma StepNormal.tail {A B C : 𝒞} {s : PEStep F A B} {rest : PEZigzag F B C}
    (hn : StepNormal F (.cons s rest)) : StepNormal F rest := fun r' hr' ↦ by cases hr' with
  | redex hred => exact hn _ (.redex (.tail s hred))
  | idFwd =>
      exact hn _ (.redex (.head s _ (.nil B)
        (.absorbRight s _ (inferInstanceAs (CategoryTheory.IsIso (𝟙 B))))))
  | flipBwd b π hπ hiso =>
      exact hn _ (.redex (.head s (.bwd b π hπ) (.nil _)
        (.absorbRight s _ (show PEStep.IsIso F (.bwd b π hπ) from hiso))))
private def PEZigzag.NoBwdIso {A B : 𝒞} : PEZigzag F A B → Prop
  | .nil _ => True | .cons s rest => (s.isFwd F = false → ¬ s.IsIso F) ∧ rest.NoBwdIso
private lemma StepNormal.noBwdIso {A B : 𝒞} {w : PEZigzag F A B} (hn : StepNormal F w) :
    w.NoBwdIso F := by induction w with
  | nil => trivial
  | cons s rest ih =>
      refine ⟨fun hsb hiso ↦ ?_, ih hn.tail⟩; cases rest with
      | nil => cases s with | fwd => cases hsb | bwd b π hπ => exact hn _ (.flipBwd b π hπ hiso)
      | cons s₂ r' => exact hn _ (.redex (.head s s₂ r' (.absorbLeft s hiso s₂)))
private lemma join_absorbLeft_right {A B C D : 𝒞} {s₁ : PEStep F A B} {s₂ : PEStep F B C}
    (rest : PEZigzag F C D) (hs₁ : s₁.IsIso F) (hs₂ : s₂.IsIso F) : RedexJoin F
      (.cons (s₂.shiftLeft F (s₁.toIso F hs₁)) rest)
      (.cons (s₁.shiftRight F (s₂.toIso F hs₂)) rest) := by cases rest with
  | nil => exact Or.inr ⟨_, _, (s₂.shiftLeft_isIso_iff F _).2 hs₂,
      (s₁.shiftRight_isIso_iff F _).2 hs₁, rfl, rfl,
      by rw [PEStep.shiftLeft_toIso, PEStep.shiftRight_toIso]⟩
  | cons s₃ r' =>
      refine RedexJoin.join F
        (m := .cons (s₃.shiftLeft F (s₁.toIso F hs₁ ≪≫ s₂.toIso F hs₂)) r')
        (.single ?_) (.single ?_)
      · simpa only [PEZigzag.cons_append, PEZigzag.nil_append, PEStep.shiftLeft_toIso F _ hs₂]
          using RedexStep.head _ s₃ r' (.absorbLeft _ ((s₂.shiftLeft_isIso_iff F _).2 hs₂) s₃)
      · simpa only [PEZigzag.cons_append, PEZigzag.nil_append, PEStep.shiftRight_toIso F hs₁ _]
          using RedexStep.head _ s₃ r' (.absorbLeft _ ((s₁.shiftRight_isIso_iff F _).2 hs₁) s₃)
private lemma PEStep.toZigzag_equiv_toIso {A B : 𝒞} (s : PEStep F A B) (hs : s.IsIso F) :
    Zigzag.Equiv F (s.toZigzag F) (singleFwd (s.toIso F hs).hom) := by
  cases s with | fwd => exact Equiv.refl F _ | bwd _ π _ =>
    have : CategoryTheory.IsIso π := hs
    rw [toZigzag, singleBwd_def, singleFwd_def]; exact Equiv.consBwd_of_isIso F π (.nil B)
private lemma PEStep.toZigzag_shiftLeft {A B C : 𝒞} (e : A ≅ B) (s : PEStep F B C) :
    Zigzag.Equiv F ((singleFwd e.hom).append (s.toZigzag F)) ((s.shiftLeft F e).toZigzag F) := by
  cases s with
  | fwd _ p _ =>
      simp only [toZigzag, singleFwd_append, shiftLeft]; simp only [singleFwd_def]
      exact Equiv.of_step F (.compFwd e.hom p (.nil C))
  | bwd _ π _ =>
      simp only [toZigzag, singleFwd_append, singleBwd_def, shiftLeft]
      refine (Equiv.consFwd_of_isIso F e.hom (.consBwd π (.nil C))).trans ?_
      rw [IsIso.Iso.inv_hom]; exact Equiv.of_step F (.compBwd e.inv π (.nil C))
private lemma PEStep.toZigzag_shiftRight {A B C : 𝒞} (s : PEStep F A B) (e : B ≅ C) :
    Zigzag.Equiv F ((s.toZigzag F).append (singleFwd e.hom)) ((s.shiftRight F e).toZigzag F) := by
  cases s with
  | fwd _ p _ =>
      simp only [toZigzag, singleFwd_append, shiftRight]; simp only [singleFwd_def]
      exact Equiv.of_step F (.compFwd p e.hom (.nil C))
  | bwd _ π _ =>
      have h1 := Equiv.consFwd_of_isIso F e.hom (.nil C); rw [IsIso.Iso.inv_hom] at h1
      simp only [toZigzag, singleBwd_append, shiftRight]; simp only [singleFwd_def, singleBwd_def]
      exact (Equiv.congr_consBwd F π h1).trans (Equiv.of_step F (.compBwd π e.inv (.nil C)))
private lemma PEStep.stepFwd_eq_bot_of_classA {A B : 𝒞} {s : PEStep F A B}
    (hs : s.isClassB F = false) : s.stepFwd F ⊥ = ⊥ := by cases s with
  | fwd b p _ => cases b <;> [cases hs; exact F.dirImage_bot p]
  | bwd b ι hι => cases b <;> [exact (show F.IsEmbed ι from hι).ker_eq_bot F; cases hs]
private lemma PEStep.eq_bot_of_stepFwd_classB {A B : 𝒞} {s : PEStep F A B}
    (hs : s.isClassB F = true) {X : Fiber F A} (hX : s.stepFwd F X = ⊥) : X = ⊥ := by
  cases s with
  | fwd b ι hι => cases b with | true => cases hs | false =>
      have hι' : F.IsEmbed ι := hι
      rw [← hι'.invImage_dirImage_eq F X, show F.dirImage ι X = ⊥ from hX, ← F.ker_def,
        hι'.ker_eq_bot F]
  | bwd b π hπ => cases b with | false => cases hs | true =>
      rw [← (show F.IsProj π from hπ).dirImage_invImage_eq F X,
        show F.invImage π X = ⊥ from hX, F.dirImage_bot]
private lemma PEStep.eq_top_of_stepBwd_classA {A B : 𝒞} {s : PEStep F A B}
    (hs : s.isClassB F = false) {Y : Fiber F B} (hY : s.stepBwd F Y = ⊤) : Y = ⊤ := by
  cases s with
  | fwd b p hp => cases b with | false => cases hs | true =>
      have hp' : F.IsProj p := hp
      rw [← hp'.dirImage_invImage_eq F Y, show F.invImage p Y = ⊤ from hY, ← F.im_def,
        hp'.im_eq_top F]
  | bwd b ι hι => cases b with | true => cases hs | false =>
      rw [← (show F.IsEmbed ι from hι).invImage_dirImage_eq F Y,
        show F.dirImage ι Y = ⊤ from hY, F.invImage_top]
private lemma exists_proj_embed_factorization {G H : 𝒞} (f : G ⟶ H) :
    ∃ (I : 𝒞) (p : G ⟶ I) (ι : I ⟶ H), F.IsProj p ∧ F.IsEmbed ι ∧ p ≫ ι = f := by
  obtain ⟨Q, I, π, h, ι, hπ, hι, hfac⟩ := IsNoetherianForm.exists_factorization (F := F) f
  exact ⟨I, π ≫ h.hom, ι, ((F.isProjAt_iff_of_iso h).2 hπ).isProj, hι.isEmbed,
    by simpa only [Category.assoc] using hfac⟩
private noncomputable def toPE : ∀ {A B : 𝒞}, Zigzag 𝒞 A B → PEZigzag F A B
  | _, _, .nil G => .nil G
  | _, _, .consFwd f rest =>
      let h := exists_proj_embed_factorization F f
      let hs := h.choose_spec.choose_spec.choose_spec
      .cons (.fwd true h.choose_spec.choose hs.1)
        (.cons (.fwd false h.choose_spec.choose_spec.choose hs.2.1) (toPE rest))
  | _, _, .consBwd f rest =>
      let h := exists_proj_embed_factorization F f
      let hs := h.choose_spec.choose_spec.choose_spec
      .cons (.bwd false h.choose_spec.choose_spec.choose hs.2.1)
        (.cons (.bwd true h.choose_spec.choose hs.1) (toPE rest))
private lemma toPE_consFwd_eq {A B C : 𝒞} (f : A ⟶ B) (rest : Zigzag 𝒞 B C) :
    ∃ (I : 𝒞) (p : A ⟶ I) (ι : I ⟶ B) (hp : F.IsProj p) (hι : F.IsEmbed ι), p ≫ ι = f ∧
      toPE F (.consFwd f rest) = .cons (.fwd true p hp) (.cons (.fwd false ι hι) (toPE F rest)) :=
  let hs := (exists_proj_embed_factorization F f).choose_spec.choose_spec.choose_spec
  ⟨_, _, _, hs.1, hs.2.1, hs.2.2, rfl⟩
private lemma toPE_consBwd_eq {A B C : 𝒞} (f : B ⟶ A) (rest : Zigzag 𝒞 B C) :
    ∃ (I : 𝒞) (p : B ⟶ I) (ι : I ⟶ A) (hp : F.IsProj p) (hι : F.IsEmbed ι), p ≫ ι = f ∧
      toPE F (.consBwd f rest) = .cons (.bwd false ι hι) (.cons (.bwd true p hp) (toPE F rest)) :=
  let hs := (exists_proj_embed_factorization F f).choose_spec.choose_spec.choose_spec
  ⟨_, _, _, hs.1, hs.2.1, hs.2.2, rfl⟩
private lemma toPE_toZigzag_equiv {A B : 𝒞} (z : Zigzag 𝒞 A B) :
    Zigzag.Equiv F ((toPE F z).toZigzag F) z := by induction z with
  | nil => rfl
  | consFwd f rest ih =>
      obtain ⟨_, p, ι, _, _, hfac, heq⟩ := toPE_consFwd_eq F f rest
      simpa [heq, PEZigzag.toZigzag, PEStep.toZigzag] using
        (Equiv.of_step F (.compFwd p ι _)).trans (hfac ▸ Equiv.congr_consFwd F f ih)
  | consBwd f rest ih =>
      obtain ⟨_, p, ι, _, _, hfac, heq⟩ := toPE_consBwd_eq F f rest
      simpa [heq, PEZigzag.toZigzag, PEStep.toZigzag] using
        (Equiv.of_step F (.compBwd ι p _)).trans (hfac ▸ Equiv.congr_consBwd F f ih)
private lemma factorization_unique_iso {A I₁ I₂ C : 𝒞}
    {p₁ : A ⟶ I₁} {ι₁ : I₁ ⟶ C} {p₂ : A ⟶ I₂} {ι₂ : I₂ ⟶ C}
    (hp₁ : F.IsProj p₁) (hι₁ : F.IsEmbed ι₁) (hp₂ : F.IsProj p₂) (hι₂ : F.IsEmbed ι₂)
    (h : p₁ ≫ ι₁ = p₂ ≫ ι₂) : ∃ e : I₁ ≅ I₂, p₁ ≫ e.hom = p₂ ∧ e.hom ≫ ι₂ = ι₁ := by
  have hker : F.ker p₁ = F.ker p₂ := by
    rw [← (by rw [F.ker_comp, hι₁.ker_eq_bot F, ← F.ker_def] : F.ker (p₁ ≫ ι₁) = F.ker p₁), h,
      F.ker_comp, hι₂.ker_eq_bot F, ← F.ker_def]
  have hp₂' : F.IsProjAt (F.ker p₁) p₂ := hker ▸ hp₂
  let e : I₁ ≅ I₂ := IsProjAt.uniqueIso F hp₁ hp₂'
  have hp : p₁ ≫ e.hom = p₂ := IsProjAt.comp_uniqueIso_hom F hp₁ hp₂'
  have : Epi p₁ := hp₁.epi F; exact ⟨e, hp, by rw [← cancel_epi p₁, ← Category.assoc, hp, h]⟩
private lemma isIso_right_of_isProj_comp {A I C : 𝒞} {p : A ⟶ I} {ι : I ⟶ C}
    (_hp : F.IsProj p) (hι : F.IsEmbed ι) (hcomp : F.IsProj (p ≫ ι)) :
    CategoryTheory.IsIso ι := by
  rw [F.isIso_iff_isEmbed_and_isProj]; refine ⟨hι, (F.isProj_iff_im_eq_top ι).2 (le_antisymm
    le_top (by rw [← hcomp.im_eq_top F, F.im_comp]; exact F.dirImage_le_im ι _))⟩
private lemma isIso_left_of_isEmbed_comp {A I C : 𝒞} {p : A ⟶ I} {ι : I ⟶ C}
    (hp : F.IsProj p) (_hι : F.IsEmbed ι) (hcomp : F.IsEmbed (p ≫ ι)) :
    CategoryTheory.IsIso p := by
  rw [F.isIso_iff_isEmbed_and_isProj]; refine ⟨(F.isEmbed_iff_ker_eq_bot p).2 (le_bot_iff.1
    (by rw [← hcomp.ker_eq_bot F, F.ker_comp]; exact F.ker_le_invImage p _)), hp⟩
private lemma pbCompIsoRight {A B B' C M : 𝒞} {ι₁ : A ⟶ B} {ι₂ : C ⟶ B}
    {u : M ⟶ A} {v : M ⟶ C} (sq : PullbackEmbedSquare F ι₁ ι₂ u v) (e : B ≅ B') :
    PullbackEmbedSquare F (ι₁ ≫ e.hom) (ι₂ ≫ e.hom) u v where
  isEmbed_left := sq.isEmbed_left.comp F (F.isEmbed_of_isIso e.hom)
  isEmbed_right := sq.isEmbed_right.comp F (F.isEmbed_of_isIso e.hom)
  isEmbed_fst := sq.isEmbed_fst; isEmbed_snd := sq.isEmbed_snd
  comm := by rw [← Category.assoc, sq.comm, Category.assoc]
  im_eq := by
    have hbot : F.ker e.hom = ⊥ := (F.isEmbed_of_isIso e.hom).ker_eq_bot F
    rw [← Category.assoc, F.im_comp, sq.im_eq,
      F.dirImage_inf_of_ker_le e.hom (hbot ▸ bot_le) (hbot ▸ bot_le), ← F.im_comp, ← F.im_comp]
private lemma pbCompIsoSnd {A B C C' M : 𝒞} {ι₁ : A ⟶ B} {ι₂ : C ⟶ B}
    {u : M ⟶ A} {v : M ⟶ C} (sq : PullbackEmbedSquare F ι₁ ι₂ u v) (e : C ≅ C') :
    PullbackEmbedSquare F ι₁ (e.inv ≫ ι₂) u (v ≫ e.hom) where
  isEmbed_left := sq.isEmbed_left
  isEmbed_right := (F.isEmbed_of_isIso e.inv).comp F sq.isEmbed_right
  isEmbed_fst := sq.isEmbed_fst; isEmbed_snd := sq.isEmbed_snd.comp F (F.isEmbed_of_isIso e.hom)
  comm := by rw [sq.comm, Category.assoc, Iso.hom_inv_id_assoc]
  im_eq := by rw [sq.im_eq, F.im_comp, (F.isProj_of_isIso e.inv).im_eq_top F, ← F.im_def]
private lemma poIsoCompLeft {A B B' C Q : 𝒞} {π₁ : B ⟶ A} {π₂ : B ⟶ C}
    {p : A ⟶ Q} {q : C ⟶ Q} (sq : PushoutProjSquare F π₁ π₂ p q) (e : B ≅ B') :
    PushoutProjSquare F (e.inv ≫ π₁) (e.inv ≫ π₂) p q := by
  rw [← pullbackEmbedSquare_op_iff, op_comp, op_comp]
  exact pbCompIsoRight F.op ((pullbackEmbedSquare_op_iff F π₁ π₂ p q).2 sq) e.symm.op
private lemma poIsoCompSnd {A B C C' Q : 𝒞} {π₁ : B ⟶ A} {π₂ : B ⟶ C}
    {p : A ⟶ Q} {q : C ⟶ Q} (sq : PushoutProjSquare F π₁ π₂ p q) (e : C ≅ C') :
    PushoutProjSquare F π₁ (π₂ ≫ e.hom) p (e.inv ≫ q) := by
  rw [← pullbackEmbedSquare_op_iff, op_comp, op_comp]
  exact pbCompIsoSnd F.op ((pullbackEmbedSquare_op_iff F π₁ π₂ p q).2 sq) e.symm.op
private lemma pbIsIsoSnd {A B C M : 𝒞} {ι₁ : A ⟶ B} {ι₂ : C ⟶ B} {u : M ⟶ A} {v : M ⟶ C}
    (sq : PullbackEmbedSquare F ι₁ ι₂ u v) (h : CategoryTheory.IsIso ι₁) :
    CategoryTheory.IsIso v := by
  rw [F.isIso_iff_isEmbed_and_isProj, F.isProj_iff_im_eq_top]
  exact ⟨sq.isEmbed_snd,
    by rw [sq.im_snd_eq F, (F.isProj_of_isIso ι₁).im_eq_top F, F.invImage_top]⟩
private lemma poIsIsoSnd {A B C Q : 𝒞} {π₁ : B ⟶ A} {π₂ : B ⟶ C} {p : A ⟶ Q} {q : C ⟶ Q}
    (sq : PushoutProjSquare F π₁ π₂ p q) (h : CategoryTheory.IsIso π₁) :
    CategoryTheory.IsIso q := by
  rw [F.isIso_iff_isEmbed_and_isProj, F.isEmbed_iff_ker_eq_bot]
  have hq : F.ker q = F.dirImage π₂ (F.ker π₁) := by
    simpa only [F.ker_def, F.dirImage_bot] using sq.invImage_dirImage_eq F ⊥
  exact ⟨by rw [hq, (F.isEmbed_of_isIso π₁).ker_eq_bot F, F.dirImage_bot], sq.isProj_snd⟩
private lemma pb_isIso_left_hom {A B C M : 𝒞} {ι₁ : A ⟶ B} {ι₂ : C ⟶ B} {u : M ⟶ A} {v : M ⟶ C}
    (sq : PullbackEmbedSquare F ι₁ ι₂ u v) (h : CategoryTheory.IsIso ι₁) :
    (@asIso _ _ _ _ v (pbIsIsoSnd F sq h)).inv ≫ u = ι₂ ≫ (@asIso _ _ _ _ ι₁ h).inv := by
  have : CategoryTheory.IsIso v := pbIsIsoSnd F sq h; have : CategoryTheory.IsIso ι₁ := h
  have : Mono ι₁ := sq.isEmbed_left.mono F; simp only [asIso_inv]
  rw [← cancel_mono ι₁, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
    sq.comm, IsIso.inv_hom_id_assoc]
private lemma po_isIso_left_hom {A B C Q : 𝒞} {π₁ : B ⟶ A} {π₂ : B ⟶ C} {p : A ⟶ Q} {q : C ⟶ Q}
    (sq : PushoutProjSquare F π₁ π₂ p q) (h : CategoryTheory.IsIso π₁) :
    p ≫ (@asIso _ _ _ _ q (poIsIsoSnd F sq h)).inv = (@asIso _ _ _ _ π₁ h).inv ≫ π₂ := by
  have : CategoryTheory.IsIso q := poIsIsoSnd F sq h; have : CategoryTheory.IsIso π₁ := h
  have : Epi π₁ := sq.isProj_left.epi F; simp only [asIso_inv]
  rw [← cancel_epi π₁, ← Category.assoc, sq.comm, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id, IsIso.hom_inv_id_assoc]
private lemma Step.toZigzag_equiv {A B : 𝒞} {w₁ w₂ : PEZigzag F A B} (h : Step F w₁ w₂) :
    Zigzag.Equiv F (w₁.toZigzag F) (w₂.toZigzag F) := by cases h with
  | redex hr => induction hr with
      | head s₁ s₂ rest hloc =>
          suffices Zigzag.Equiv F ((s₁.toZigzag F).append (s₂.toZigzag F)) _ by
            simpa only [PEZigzag.toZigzag, PEZigzag.toZigzag_append, Zigzag.append_assoc] using
              Equiv.congr_append_left F this (rest.toZigzag F)
          cases hloc with
          | compFwd _ p₁ _ p₂ _ =>
              simpa [PEZigzag.toZigzag, PEStep.toZigzag, singleFwd_def] using
                Equiv.of_step F (.compFwd p₁ p₂ (.nil _))
          | compBwd _ π₁ _ π₂ _ =>
              simpa [PEZigzag.toZigzag, PEStep.toZigzag, singleBwd_def] using
                Equiv.of_step F (.compBwd π₁ π₂ (.nil _))
          | swapFwd ι _ π _ p' _ ι' _ hfac =>
              simpa [PEZigzag.toZigzag, PEStep.toZigzag, singleFwd_def] using
                (Equiv.of_step F (.compFwd ι π (.nil _))).trans
                  (hfac ▸ (Equiv.of_step F (.compFwd p' ι' (.nil _))).symm)
          | swapBwd π _ ι _ p' _ ι' _ hfac =>
              simpa [PEZigzag.toZigzag, PEStep.toZigzag, singleBwd_def] using
                (Equiv.of_step F (.compBwd π ι (.nil _))).trans
                  (hfac ▸ (Equiv.of_step F (.compBwd ι' p' (.nil _))).symm)
          | swapPullback _ _ _ _ sq =>
              simpa [PEZigzag.toZigzag, PEStep.toZigzag, singleFwd_def, singleBwd_def] using
                Equiv.of_step F (.pullbackEmbed sq (.nil _))
          | swapPushout _ _ _ _ sq =>
              simpa [PEZigzag.toZigzag, PEStep.toZigzag, singleBwd_def, singleFwd_def] using
                Equiv.of_step F (.pushoutProj sq (.nil _))
          | absorbLeft s₁ hs₁ s₂ =>
              exact (Equiv.congr_append_left F (s₁.toZigzag_equiv_toIso F hs₁) _).trans
                (by simpa [PEZigzag.toZigzag] using s₂.toZigzag_shiftLeft F (s₁.toIso F hs₁))
          | absorbRight s₁ s₂ hs₂ =>
              exact (Equiv.congr_append_right F _ (s₂.toZigzag_equiv_toIso F hs₂)).trans
                (by simpa [PEZigzag.toZigzag] using s₁.toZigzag_shiftRight F (s₂.toIso F hs₂))
      | tail _ _ ih => simp only [PEZigzag.toZigzag]; exact Equiv.congr_append_right F _ ih
  | idFwd =>
      simpa [PEZigzag.toZigzag, PEStep.toZigzag, singleFwd_def] using Equiv.consFwd_id F (.nil _)
  | flipBwd _ π _ hiso =>
      have : CategoryTheory.IsIso π := hiso
      simpa [PEZigzag.toZigzag, PEStep.toZigzag, singleBwd_def, singleFwd_def] using
        Equiv.consBwd_of_isIso F π (.nil B)
private lemma StepStar.toZigzag_equiv {A B : 𝒞} {w₁ w₂ : PEZigzag F A B}
    (h : StepStar F w₁ w₂) : Zigzag.Equiv F (w₁.toZigzag F) (w₂.toZigzag F) := by
  induction h with | refl => rfl | tail _ hb ih => exact ih.trans (hb.toZigzag_equiv F)
private lemma localPairStep_nodeIso_same {A B B' C : 𝒞} {s₁ : PEStep F A B}
    {s₂ : PEStep F B C} {rhs : PEZigzag F A C} (h : LocalPairStep F s₁ s₂ rhs) (e : B ≅ B') :
    LocalPairStep F (s₁.shiftRight F e) (s₂.shiftLeft F e.symm) rhs := by cases h with
  | compFwd b p₁ hp₁ p₂ hp₂ =>
      simpa only [PEStep.shiftRight, PEStep.shiftLeft, Iso.symm_hom, Category.assoc,
        Iso.hom_inv_id_assoc] using LocalPairStep.compFwd (F := F) b (p₁ ≫ e.hom)
        (hp₁.comp_kind F (isKind_of_isIso F b e.hom)) (e.symm.hom ≫ p₂)
        ((isKind_of_isIso F b e.symm.hom).comp_kind F hp₂)
  | compBwd b π₁ hπ₁ π₂ hπ₂ =>
      simpa only [PEStep.shiftRight, PEStep.shiftLeft, Iso.symm_inv, Category.assoc,
        Iso.hom_inv_id_assoc] using LocalPairStep.compBwd (F := F) b (e.inv ≫ π₁)
        ((isKind_of_isIso F b e.inv).comp_kind F hπ₁) (π₂ ≫ e.symm.inv)
        (hπ₂.comp_kind F (isKind_of_isIso F b e.symm.inv))
  | swapFwd ι _ π _ p' hp' ι' hι' hfac =>
      exact .swapFwd (ι ≫ e.hom) _ (e.inv ≫ π) _ p' hp' ι' hι' (by simp [Category.assoc, hfac])
  | swapBwd π _ ι _ p' hp' ι' hι' hfac =>
      exact .swapBwd (e.inv ≫ π) _ (ι ≫ e.hom) _ p' hp' ι' hι' (by simp [Category.assoc, hfac])
  | swapPullback ι₁ ι₂ u v sq =>
      simpa only [PEStep.shiftRight, PEStep.shiftLeft, Iso.symm_inv] using
        LocalPairStep.swapPullback (ι₁ ≫ e.hom) (ι₂ ≫ e.hom) u v (pbCompIsoRight F sq e)
  | swapPushout π₁ π₂ p q sq =>
      simpa only [PEStep.shiftRight, PEStep.shiftLeft, Iso.symm_hom] using
        LocalPairStep.swapPushout (e.inv ≫ π₁) (e.inv ≫ π₂) p q (poIsoCompLeft F sq e)
  | absorbLeft s₁ hs₁ s₂ =>
      have hloc := LocalPairStep.absorbLeft (s₁.shiftRight F e)
        ((s₁.shiftRight_isIso_iff F e).2 hs₁) (s₂.shiftLeft F e.symm)
      rwa [PEStep.shiftRight_toIso F hs₁ e, PEStep.shiftLeft_trans,
        ← PEStep.shiftLeft_trans F e e.symm s₂, Iso.self_symm_id, PEStep.shiftLeft_refl] at hloc
  | absorbRight s₁ s₂ hs₂ =>
      have hloc := LocalPairStep.absorbRight (s₁.shiftRight F e) (s₂.shiftLeft F e.symm)
        ((s₂.shiftLeft_isIso_iff F e.symm).2 hs₂)
      rwa [PEStep.shiftLeft_toIso F e.symm hs₂, ← PEStep.shiftRight_trans, ← Iso.trans_assoc,
        Iso.self_symm_id, Iso.refl_trans] at hloc
private lemma localPairStep_shiftRight {A B C C' : 𝒞} {s₀ : PEStep F A B}
    {s₁ : PEStep F B C} {rhs : PEZigzag F A C} (h : LocalPairStep F s₀ s₁ rhs) (e : C ≅ C') :
    ∃ rhs', LocalPairStep F s₀ (s₁.shiftRight F e) rhs' ∧
      (∀ (s₂ : PEStep F C C') (hs₂ : s₂.IsIso), s₂.toIso F hs₂ = e →
        ∀ {E : 𝒞} (rest : PEZigzag F C' E),
        RedexStep F (rhs.append F (.cons s₂ rest)) (rhs'.append F rest)) ∧
      (∀ {D E : 𝒞} (s₂ : PEStep F C D) (rest : PEZigzag F D E), MidIsoStep F
        (rhs.append F (.cons s₂ rest)) (rhs'.append F (.cons (s₂.shiftLeft F e.symm) rest))) := by
  cases h with
  | compFwd b p₁ hp₁ p₂ _ => exact ⟨_, .compFwd b p₁ hp₁ (p₂ ≫ e.hom) _,
      fun _ hs₂ he _ r ↦ redex_absorbRight_eq F _ _ hs₂ r
        (PEStep.fwd_ext F (by rw [he, Category.assoc]) _ _),
      fun s₂ r ↦ midIso_nodeIso_eq F s₂ e r (PEStep.fwd_ext F (Category.assoc _ _ _) _ _)⟩
  | compBwd b π₁ hπ₁ π₂ _ => exact ⟨_, .compBwd b π₁ hπ₁ (e.inv ≫ π₂) _,
      fun _ hs₂ he _ r ↦ redex_absorbRight_eq F _ _ hs₂ r
        (PEStep.bwd_ext F (by rw [he, Category.assoc]) _ _),
      fun s₂ r ↦ midIso_nodeIso_eq F s₂ e r (PEStep.bwd_ext F (Category.assoc _ _ _).symm _ _)⟩
  | swapFwd ι hι π _ p' hp' ι' hι' hfac => exact ⟨_, .swapFwd ι hι (π ≫ e.hom) _ p' hp'
      (ι' ≫ e.hom) (hι'.comp F (F.isEmbed_of_isIso e.hom)) (by simp [← hfac]),
      fun _ hs₂ he _ r ↦ redex_tail_absR F _ _ hs₂ he r, fun s₂ r ↦ .tail _ (.nodeIso _ s₂ e r)⟩
  | swapBwd π hπ ι _ p' hp' ι' hι' hfac => exact ⟨_, .swapBwd π hπ (e.inv ≫ ι) _ (e.inv ≫ p')
      ((F.isProj_of_isIso e.inv).comp F hp') ι' hι' (by simp [Category.assoc, ← hfac]),
      fun _ hs₂ he _ r ↦ redex_tail_absR F _ _ hs₂ he r, fun s₂ r ↦ .tail _ (.nodeIso _ s₂ e r)⟩
  | swapPullback ι₁ ι₂ u v sq => exact ⟨_, .swapPullback ι₁ (e.inv ≫ ι₂) u (v ≫ e.hom)
      (pbCompIsoSnd F sq e), fun _ hs₂ he _ r ↦ redex_tail_absR F _ _ hs₂ he r,
      fun s₂ r ↦ .tail _ (.nodeIso _ s₂ e r)⟩
  | swapPushout π₁ π₂ p q sq => exact ⟨_, .swapPushout π₁ (π₂ ≫ e.hom) p (e.inv ≫ q)
      (poIsoCompSnd F sq e), fun _ hs₂ he _ r ↦ redex_tail_absR F _ _ hs₂ he r,
      fun s₂ r ↦ .tail _ (.nodeIso _ s₂ e r)⟩
  | absorbLeft s₀ hs₀ s₁ => exact ⟨_, .absorbLeft s₀ hs₀ (s₁.shiftRight F e),
      fun s₂ hs₂ he _ r ↦ by subst he; rw [PEStep.shiftLeft_shiftRight]
                             exact .head _ s₂ r (.absorbRight _ s₂ hs₂),
      fun s₂ r ↦ by rw [PEStep.shiftLeft_shiftRight]; exact .nodeIso _ s₂ e r⟩
  | absorbRight s₀ s₁ hs₁ => exact ⟨_, .absorbRight s₀ _ ((s₁.shiftRight_isIso_iff F e).2 hs₁),
      fun s₂ hs₂ he _ r ↦ by
        subst he; rw [PEStep.shiftRight_toIso F hs₁ _, PEStep.shiftRight_trans]
        exact .head _ s₂ r (.absorbRight _ s₂ hs₂),
      fun s₂ r ↦ by rw [PEStep.shiftRight_toIso F hs₁ e, PEStep.shiftRight_trans]
                    exact .nodeIso _ s₂ e r⟩
private lemma localPairStep_shiftLeft {A' A B C : 𝒞} (e : A' ≅ A) {s₁ : PEStep F A B}
    {s₂ : PEStep F B C} {rhs : PEZigzag F A C} (h : LocalPairStep F s₁ s₂ rhs) :
    ∃ rhs', LocalPairStep F (s₁.shiftLeft F e) s₂ rhs' ∧
      (∀ (s₀ : PEStep F A' A) (hs₀ : s₀.IsIso), s₀.toIso F hs₀ = e →
        ∀ {D : 𝒞} (rest : PEZigzag F C D),
        RedexStep F (.cons s₀ (rhs.append F rest)) (rhs'.append F rest)) ∧
      (∀ {A₀ : 𝒞} (s₀ : PEStep F A₀ A) {D : 𝒞} (rest : PEZigzag F C D), MidIsoStep F
        (.cons s₀ (rhs.append F rest))
        (.cons (s₀.shiftRight F e.symm) (rhs'.append F rest))) := by cases h with
  | compFwd b p₁ _ p₂ hp₂ => exact ⟨_, .compFwd b (e.hom ≫ p₁) _ p₂ hp₂,
      fun _ hs₀ he _ r ↦ redex_absorbLeft_eq F _ hs₀ _ r
        (PEStep.fwd_ext F (by rw [he, Category.assoc]) _ _),
      fun {_} s₀ {_} r ↦ midIso_nodeIso_right_eq F s₀ e.symm r
        (PEStep.fwd_ext F (Category.assoc _ _ _).symm _ _)⟩
  | compBwd b π₁ _ π₂ hπ₂ => exact ⟨_, .compBwd b (π₁ ≫ e.inv) _ π₂ hπ₂,
      fun _ hs₀ he _ r ↦ redex_absorbLeft_eq F _ hs₀ _ r
        (PEStep.bwd_ext F (by rw [he, Category.assoc]) _ _),
      fun {_} s₀ {_} r ↦ midIso_nodeIso_right_eq F s₀ e.symm r
        (PEStep.bwd_ext F (Category.assoc _ _ _) _ _)⟩
  | swapFwd ι _ π hπ p' hp' ι' hι' hfac => exact ⟨_, .swapFwd (e.hom ≫ ι) _ π hπ (e.hom ≫ p')
      ((F.isProj_of_isIso e.hom).comp F hp') ι' hι' (by simp [Category.assoc, hfac]),
      fun _ hs₀ he _ r ↦ redex_head_absL F hs₀ he _ _ r,
      fun {_} s₀ {_} r ↦ .nodeIso s₀ _ e.symm (.cons _ r)⟩
  | swapBwd π _ ι hι p' hp' ι' hι' hfac => exact ⟨_, .swapBwd (π ≫ e.inv) _ ι hι p' hp'
      (ι' ≫ e.inv) (hι'.comp F (F.isEmbed_of_isIso e.inv)) (by simp [← hfac]),
      fun _ hs₀ he _ r ↦ redex_head_absL F hs₀ he _ _ r,
      fun {_} s₀ {_} r ↦ .nodeIso s₀ _ e.symm (.cons _ r)⟩
  | swapPullback ι₁ ι₂ u v sq => exact ⟨_, .swapPullback (e.hom ≫ ι₁) ι₂ (u ≫ e.inv) v
      (pbCompIsoSnd F sq.symm e.symm).symm, fun _ hs₀ he _ r ↦ redex_head_absL F hs₀ he _ _ r,
      fun {_} s₀ {_} r ↦ .nodeIso s₀ _ e.symm (.cons _ r)⟩
  | swapPushout π₁ π₂ p q sq => exact ⟨_, .swapPushout (π₁ ≫ e.inv) π₂ (e.hom ≫ p) q
      (poIsoCompSnd F sq.symm e.symm).symm, fun _ hs₀ he _ r ↦ redex_head_absL F hs₀ he _ _ r,
      fun {_} s₀ {_} r ↦ .nodeIso s₀ _ e.symm (.cons _ r)⟩
  | absorbLeft s₁ hs₁ s₂ => exact ⟨_, .absorbLeft _ ((s₁.shiftLeft_isIso_iff F e).2 hs₁) s₂,
      fun s₀ hs₀ he _ r ↦ by subst he; rw [PEStep.shiftLeft_toIso F _ hs₁, PEStep.shiftLeft_trans]
                             exact .head s₀ _ r (.absorbLeft s₀ hs₀ _),
      fun {_} s₀ {_} r ↦ by rw [PEStep.shiftLeft_toIso F e hs₁, PEStep.shiftLeft_trans]
                            exact .nodeIso s₀ _ e.symm r⟩
  | absorbRight s₁ s₂ hs₂ => exact ⟨_, .absorbRight (s₁.shiftLeft F e) s₂ hs₂,
      fun s₀ hs₀ he _ r ↦ by subst he; rw [← PEStep.shiftLeft_shiftRight]
                             exact .head s₀ _ r (.absorbLeft s₀ hs₀ _),
      fun {_} s₀ {_} r ↦ midIso_nodeIso_right_eq F s₀ e.symm r
        (by rw [show e.symm.symm = e from Iso.ext rfl, PEStep.shiftLeft_shiftRight])⟩
private lemma midIsoStep_redexStep_comm {A B : 𝒞} {x y x' : PEZigzag F A B}
    (hiso : MidIsoStep F x y) (hred : RedexStep F x x') :
    ∃ y', RedexStep F y y' ∧ (x' = y' ∨ MidIsoStep F x' y') := by induction hiso with
  | nodeIso s₁ s₂ e rest => cases hred with
      | head _ _ _ hloc =>
          exact ⟨_, .head _ _ rest (localPairStep_nodeIso_same F hloc e), .inl rfl⟩
      | tail _ hr => cases hr with
          | head _ s₃ rest' hloc₂ =>
              obtain ⟨_, hloc', _, hmid⟩ := localPairStep_shiftLeft F e.symm hloc₂
              exact ⟨_, .tail _ (.head _ s₃ rest' hloc'),
                .inr ((show e.symm.symm = e from Iso.ext rfl) ▸ hmid s₁ rest')⟩
          | tail _ hr₂ => exact ⟨_, .tail _ (.tail _ hr₂), .inr (.nodeIso s₁ s₂ e _)⟩
  | tail s₀ hiso₁ ih => cases hred with
      | tail _ hr₁ =>
          obtain ⟨y', hy', hrel⟩ := ih hr₁; exact ⟨.cons s₀ y', .tail s₀ hy',
            hrel.elim (fun h ↦ .inl (congrArg _ h)) fun h ↦ .inr (.tail s₀ h)⟩
      | head _ s₁ rest hloc => cases hiso₁ with
          | nodeIso _ s₂ e rest' =>
              obtain ⟨_, hloc', _, hmid⟩ := localPairStep_shiftRight F hloc e
              exact ⟨_, .head s₀ _ (.cons _ rest') hloc', .inr (hmid s₂ rest')⟩
          | tail _ hiso₂ =>
              exact ⟨_, .head s₀ s₁ _ hloc, .inr (localPairStep_append_midIso F hloc hiso₂)⟩
private lemma isoBaseStep_step_comm {A B : 𝒞} {x y x' : PEZigzag F A B}
    (hiso : IsoBaseStep F x y) (hstep : Step F x x') : ∃ y', Step F y y' ∧ IsoChain F x' y' := by
  cases hiso with
  | mid hmid => cases hstep with
      | redex hred =>
          obtain ⟨y', hy', hrel⟩ := midIsoStep_redexStep_comm F hmid hred
          exact ⟨y', .redex hy',
            by cases hrel with | inl h => exact h ▸ .refl | inr hm => exact .single (.mid hm)⟩
      | _ => cases hmid with | tail _ h => cases h
  | singleFwdIso | singleFwdIsoSymm => cases hstep with
      | redex hr => cases hr with | tail _ hr => cases hr
      | idFwd => exact ⟨_, .idFwd _ _, .refl⟩
private lemma isoChain_star_comm {A B : 𝒞} {x y x' : PEZigzag F A B}
    (hiso : IsoChain F x y) (hstar : StepStar F x x') :
    ∃ y', StepStar F y y' ∧ IsoChain F x' y' := by
  have step_comm {x y x' : PEZigzag F A B} (hi : IsoChain F x y) (hs : Step F x x') :
      ∃ y', Step F y y' ∧ IsoChain F x' y' := by induction hi with
    | refl => exact ⟨_, hs, .refl⟩
    | tail _ hb ih =>
        obtain ⟨z', hz', hxz⟩ := ih
        obtain ⟨y', hy', hzy⟩ := isoBaseStep_step_comm F hb hz'; exact ⟨y', hy', .trans hxz hzy⟩
  induction hstar generalizing y with
  | refl => exact ⟨y, .refl, hiso⟩
  | tail _ hb ih =>
      obtain ⟨z', hyz, hxz⟩ := ih hiso; obtain ⟨y', hzy, hxy⟩ := step_comm hxz hb
      exact ⟨y', .tail hyz hzy, hxy⟩
private lemma localPairStep_of_isIso_left_or {A B C : 𝒞} {s₁ : PEStep F A B}
    {s₂ : PEStep F B C} {rhs : PEZigzag F A C} (h : LocalPairStep F s₁ s₂ rhs)
    (hs₁ : s₁.IsIso F) : RedexStar F rhs (.cons (s₂.shiftLeft F (s₁.toIso F hs₁)) (.nil C)) ∨
      ∃ hs₂ : s₂.IsIso F, rhs = .cons (s₁.shiftRight F (s₂.toIso F hs₂)) (.nil C) := by
  cases h with
  | compFwd | absorbLeft => exact Or.inl .refl
  | compBwd _ π₁ _ _ _ =>
      have : CategoryTheory.IsIso π₁ := hs₁; exact Or.inl
        (by simpa only [PEStep.shiftLeft, PEStep.toIso, Iso.symm_inv, asIso_hom] using .refl)
  | absorbRight _ _ hs₂ => exact Or.inr ⟨hs₂, rfl⟩
  | swapFwd ι _ π hπ p' hp' ι' hι' hfac =>
      have : CategoryTheory.IsIso ι := hs₁; exact Or.inl (.single (redex_absorbRight_eq F
        (.fwd true p' hp') (.fwd false ι' hι') (isIso_right_of_isProj_comp F hp' hι'
          (hfac ▸ (F.isProj_of_isIso ι).comp F hπ)) (.nil C) (PEStep.fwd_ext F hfac.symm _ _)))
  | swapBwd π _ ι hι p' hp' ι' hι' hfac =>
      have : CategoryTheory.IsIso π := hs₁; exact Or.inl (.single (redex_absorbRight_eq F
        (.bwd false ι' hι') (.bwd true p' hp') (isIso_left_of_isEmbed_comp F hp' hι'
          (hfac ▸ hι.comp F (F.isEmbed_of_isIso π))) (.nil C) (PEStep.bwd_ext F hfac.symm _ _)))
  | swapPullback _ _ u v sq =>
      exact Or.inl (.single (redex_absorbRight_eq F (.bwd false u sq.isEmbed_fst)
        (.fwd false v sq.isEmbed_snd) (pbIsIsoSnd F sq hs₁) (.nil C)
        (PEStep.bwd_ext F (pb_isIso_left_hom F sq hs₁) _ _)))
  | swapPushout _ _ p q sq =>
      exact Or.inl (.single (redex_absorbRight_eq F (.fwd true p sq.isProj_fst)
        (.bwd true q sq.isProj_snd) (poIsIsoSnd F sq hs₁) (.nil C)
        (PEStep.fwd_ext F (po_isIso_left_hom F sq hs₁) _ _)))
private lemma localPairStep_of_isIso_right_or {A B C : 𝒞} {s₁ : PEStep F A B}
    {s₂ : PEStep F B C} {rhs : PEZigzag F A C} (h : LocalPairStep F s₁ s₂ rhs)
    (hs₂ : s₂.IsIso F) : RedexStar F rhs (.cons (s₁.shiftRight F (s₂.toIso F hs₂)) (.nil C)) ∨
      ∃ hs₁ : s₁.IsIso F, rhs = .cons (s₂.shiftLeft F (s₁.toIso F hs₁)) (.nil C) := by
  cases h with
  | compFwd | absorbRight => exact Or.inl .refl
  | compBwd _ _ _ π₂ _ =>
      have : CategoryTheory.IsIso π₂ := hs₂; exact Or.inl
        (by simpa only [PEStep.shiftRight, PEStep.toIso, Iso.symm_hom, asIso_inv] using .refl)
  | absorbLeft _ hs₁ _ => exact Or.inr ⟨hs₁, rfl⟩
  | swapFwd ι hι π _ p' hp' ι' hι' hfac =>
      have : CategoryTheory.IsIso π := hs₂; exact Or.inl (.single (redex_absorbLeft_eq F
        (.fwd true p' hp') (isIso_left_of_isEmbed_comp F hp' hι'
          (hfac ▸ hι.comp F (F.isEmbed_of_isIso π)))
        (.fwd false ι' hι') (.nil C) (PEStep.fwd_ext F hfac.symm _ _)))
  | swapBwd π hπ ι _ p' hp' ι' hι' hfac =>
      have : CategoryTheory.IsIso ι := hs₂; exact Or.inl (.single (redex_absorbLeft_eq F
        (.bwd false ι' hι') (isIso_right_of_isProj_comp F hp' hι'
          (hfac ▸ (F.isProj_of_isIso ι).comp F hπ))
        (.bwd true p' hp') (.nil C) (PEStep.bwd_ext F hfac.symm _ _)))
  | swapPullback _ _ u v sq =>
      exact Or.inl (.single (redex_absorbLeft_eq F (.bwd false u sq.isEmbed_fst)
        (pbIsIsoSnd F sq.symm hs₂) (.fwd false v sq.isEmbed_snd) (.nil C)
        (PEStep.fwd_ext F (pb_isIso_left_hom F sq.symm hs₂) _ _)))
  | swapPushout _ _ p q sq =>
      exact Or.inl (.single (redex_absorbLeft_eq F (.fwd true p sq.isProj_fst)
        (poIsIsoSnd F sq.symm hs₂) (.bwd true q sq.isProj_snd) (.nil C)
        (PEStep.bwd_ext F (po_isIso_left_hom F sq.symm hs₂) _ _)))
private lemma localPairStep_confluent_same {A B C D : 𝒞} (s₁ : PEStep F A B)
    (s₂ : PEStep F B C) (rest : PEZigzag F C D) {r₁ r₂ : PEZigzag F A C}
    (h₁ : LocalPairStep F s₁ s₂ r₁) (h₂ : LocalPairStep F s₁ s₂ r₂) :
    RedexJoin F (r₁.append F rest) (r₂.append F rest) := by
  have from_left {s₁ : PEStep F A B} {s₂ : PEStep F B C} (hs₁ : s₁.IsIso F)
      {r : PEZigzag F A C} (h : LocalPairStep F s₁ s₂ r) :
      RedexJoin F (.cons (s₂.shiftLeft F (s₁.toIso F hs₁)) rest) (r.append F rest) :=
    match localPairStep_of_isIso_left_or F h hs₁ with
    | .inl hst => RedexJoin.join F .refl (hst.append_left F rest)
    | .inr ⟨hs₂, heq⟩ => heq ▸ join_absorbLeft_right F rest hs₁ hs₂
  have from_right {s₁ : PEStep F A B} {s₂ : PEStep F B C} (hs₂ : s₂.IsIso F)
      {r : PEZigzag F A C} (h : LocalPairStep F s₁ s₂ r) :
      RedexJoin F (.cons (s₁.shiftRight F (s₂.toIso F hs₂)) rest) (r.append F rest) :=
    match localPairStep_of_isIso_right_or F h hs₂ with
    | .inl hst => RedexJoin.join F .refl (hst.append_left F rest)
    | .inr ⟨hs₁, heq⟩ => heq ▸ (join_absorbLeft_right F rest hs₁ hs₂).symm
  match s₁, s₂, r₁, r₂, h₁, h₂ with
  | _, _, _, _, .absorbLeft _ hs₁ _, h₂ => exact from_left hs₁ h₂
  | _, _, _, _, .absorbRight _ _ hs₂, h₂ => exact from_right hs₂ h₂
  | _, _, _, _, h₁, .absorbLeft _ hs₁ _ => exact (from_left hs₁ h₁).symm
  | _, _, _, _, h₁, .absorbRight _ _ hs₂ => exact (from_right hs₂ h₁).symm
  | _, _, _, _, .compFwd .., .compFwd .. => exact Or.inl ⟨_, _, .refl, .refl, .refl⟩
  | _, _, _, _, .compBwd .., .compBwd .. => exact Or.inl ⟨_, _, .refl, .refl, .refl⟩
  | _, _, _, _, .swapFwd _ _ _ _ p₁ hp₁ ι₁ hι₁ hfac₁,
      .swapFwd _ _ _ _ p₂ hp₂ ι₂ hι₂ hfac₂ =>
      obtain ⟨e, hp, hιeq⟩ :=
        factorization_unique_iso F hp₁ hι₁ hp₂ hι₂ (hfac₁.symm.trans hfac₂)
      exact RedexJoin.mid_nodeIso F e rest (PEStep.fwd_ext F hp _ _)
        (PEStep.fwd_ext F (by rw [Iso.symm_hom, Iso.inv_comp_eq]; exact hιeq.symm) _ _)
  | _, _, _, _, .swapBwd _ _ _ _ p₁ hp₁ ι₁ hι₁ hfac₁,
      .swapBwd _ _ _ _ p₂ hp₂ ι₂ hι₂ hfac₂ =>
      obtain ⟨e, hp, hιeq⟩ :=
        factorization_unique_iso F hp₂ hι₂ hp₁ hι₁ (hfac₂.symm.trans hfac₁)
      exact RedexJoin.mid_nodeIso F e.symm rest (PEStep.bwd_ext F hιeq _ _)
        (PEStep.bwd_ext F (by dsimp; rw [Iso.comp_inv_eq]; exact hp.symm) _ _)
  | _, _, _, _, .swapPullback _ _ u₁ v₁ sq₁, .swapPullback _ _ u₂ v₂ sq₂ =>
      exact RedexJoin.mid_nodeIso F (sq₁.uniqueIso F sq₂) rest
        (PEStep.bwd_ext F (by rw [Iso.inv_comp_eq]; exact (sq₁.uniqueIso_hom_fst F sq₂).symm) _ _)
        (PEStep.fwd_ext F
          (by rw [Iso.symm_hom, Iso.inv_comp_eq]; exact (sq₁.uniqueIso_hom_snd F sq₂).symm) _ _)
  | _, _, _, _, .swapPushout _ _ p₁ q₁ sq₁, .swapPushout _ _ p₂ q₂ sq₂ =>
      exact RedexJoin.mid_nodeIso F (sq₁.uniqueIso F sq₂) rest
        (PEStep.fwd_ext F (sq₁.uniqueIso_hom_fst F sq₂) _ _)
        (PEStep.bwd_ext F (sq₁.uniqueIso_hom_snd F sq₂) _ _)
private lemma adjacent_overlap {A B C D E : 𝒞} (s₁ : PEStep F A B) (s₂ : PEStep F B C)
    (s₃ : PEStep F C D) (rest : PEZigzag F D E) {r₁ : PEZigzag F A C} {r₂ : PEZigzag F B D}
    (h₁ : LocalPairStep F s₁ s₂ r₁) (h₂ : LocalPairStep F s₂ s₃ r₂) :
    RedexJoin F (r₁.append F (.cons s₃ rest)) (.cons s₁ (r₂.append F rest)) := by
  have from_absL {s₁ : PEStep F A B} (hs₁ : s₁.IsIso F) {s₂ : PEStep F B C} {s₃ : PEStep F C D}
      {r₂ : PEZigzag F B D} (h₂' : LocalPairStep F s₂ s₃ r₂) : RedexJoin F
        (.cons (s₂.shiftLeft F (s₁.toIso F hs₁)) (.cons s₃ rest))
        (.cons s₁ (r₂.append F rest)) := by
    obtain ⟨_, hloc', hred, _⟩ := localPairStep_shiftLeft F (s₁.toIso F hs₁) h₂'
    exact RedexJoin.single_both F (.head _ s₃ rest hloc') (hred _ hs₁ rfl rest)
  have from_absR {s₁ : PEStep F A B} {s₂ : PEStep F B C} {s₃ : PEStep F C D}
      {r₁ : PEZigzag F A C} (hs₃ : s₃.IsIso F) (h₁' : LocalPairStep F s₁ s₂ r₁) :
      RedexJoin F (r₁.append F (.cons s₃ rest))
        (.cons s₁ (.cons (s₂.shiftRight F (s₃.toIso F hs₃)) rest)) := by
    obtain ⟨_, hloc', hred, _⟩ := localPairStep_shiftRight F h₁' (s₃.toIso F hs₃)
    exact RedexJoin.single_both F (hred _ hs₃ rfl rest) (.head s₁ _ rest hloc')
  have from_midR {s₁ : PEStep F A B} {s₂ : PEStep F B C} {s₃ : PEStep F C D}
      (hs₂ : s₂.IsIso F) {r₂ : PEZigzag F B D} (h₂' : LocalPairStep F s₂ s₃ r₂) : RedexJoin F
        (.cons (s₁.shiftRight F (s₂.toIso F hs₂)) (.cons s₃ rest))
        (.cons s₁ (r₂.append F rest)) := by
    rcases localPairStep_of_isIso_left_or F h₂' hs₂ with hst | ⟨hs₃, rfl⟩
    · exact Or.inl ⟨_, _, .refl, RedexStar.cons F s₁ (hst.append_left F rest),
        .single (midIso_nodeIso_symm F s₁ (s₂.toIso F hs₂) s₃ rest)⟩
    · exact from_absR hs₃ (.absorbRight s₁ _ hs₂)
  have from_midL {s₁ : PEStep F A B} {s₂ : PEStep F B C} {s₃ : PEStep F C D}
      (hs₂ : s₂.IsIso F) {r₁ : PEZigzag F A C} (h₁' : LocalPairStep F s₁ s₂ r₁) :
      RedexJoin F (r₁.append F (.cons s₃ rest))
        (.cons s₁ (.cons (s₃.shiftLeft F (s₂.toIso F hs₂)) rest)) := by
    rcases localPairStep_of_isIso_right_or F h₁' hs₂ with hst | ⟨hs₁, rfl⟩
    · exact Or.inl ⟨_, _, hst.append_left F (.cons s₃ rest), .refl,
        .single (midIso_nodeIso_symm F s₁ (s₂.toIso F hs₂) s₃ rest)⟩
    · exact from_absL hs₁ (.absorbLeft _ hs₂ s₃)
  match s₁, s₂, s₃, r₁, r₂, h₁, h₂ with
  | _, _, _, _, _, .absorbLeft _ hs₁ _, h₂ => exact from_absL hs₁ h₂
  | _, _, _, _, _, .absorbRight _ _ hs₂, h₂ => exact from_midR hs₂ h₂
  | _, _, _, _, _, h₁, .absorbRight _ _ hs₃ => exact from_absR hs₃ h₁
  | _, _, _, _, _, h₁, .absorbLeft _ hs₂ _ => exact from_midL hs₂ h₁
  | _, _, _, _, _, .compFwd b p₁ hp₁ p₂ _, .compFwd _ _ _ p₃ hp₃ =>
      exact RedexJoin.single_both F (.head _ _ rest (.compFwd b (p₁ ≫ p₂) _ p₃ hp₃))
        (PEStep.fwd_ext F (Category.assoc p₁ p₂ p₃) _ _ ▸
          .head _ _ rest (.compFwd b p₁ hp₁ (p₂ ≫ p₃) _))
  | _, _, _, _, _, .compFwd _ p₁ hp₁ p₂ _, .swapFwd _ _ π hπ p' hp' ι' hι' hfac =>
      obtain ⟨_, p'', ι'', hp'', hι'', hf'⟩ := exists_proj_embed_factorization F (p₁ ≫ p')
      exact (RedexJoin.join₂₁ F (.head _ _ _ (.swapFwd p₁ hp₁ p' hp' p'' hp'' ι'' hι'' hf'.symm))
        (.tail _ (.head _ _ rest (.compFwd false ι'' hι'' ι' hι')))
        (.head _ _ rest (.swapFwd (p₁ ≫ p₂) _ π hπ p'' hp'' (ι'' ≫ ι') (hι''.comp F hι')
          (by rw [Category.assoc, hfac, ← Category.assoc, ← hf', Category.assoc])))).symm
  | _, _, _, _, _, .compFwd _ p₁ hp₁ _ _, .swapPullback _ ι₃ u v sq =>
      obtain ⟨_, a, b, sq₂⟩ := exists_pullbackEmbedSquare F hp₁ sq.isEmbed_fst
      exact (RedexJoin.join₂₁ F (.head _ _ _ (.swapPullback p₁ u a b sq₂))
        (.tail _ (.head _ _ rest (.compFwd false b sq₂.isEmbed_snd v sq.isEmbed_snd)))
        (.head _ _ rest (.swapPullback _ ι₃ a (b ≫ v) (sq.paste_left F sq₂)))).symm
  | _, _, _, _, _, .compBwd b π₁ hπ₁ π₂ _, .compBwd _ _ _ π₃ hp₃ =>
      exact RedexJoin.single_both F (.head _ _ rest (.compBwd b (π₂ ≫ π₁) _ π₃ hp₃))
        (PEStep.bwd_ext F (Category.assoc π₃ π₂ π₁).symm _ _ ▸
          .head _ _ rest (.compBwd b π₁ hπ₁ (π₃ ≫ π₂) _))
  | _, _, _, _, _, .compBwd _ π₁ hπ₁ π₂ hπ₂, .swapBwd _ _ ι hι p' hp' ι' hι' hfac =>
      obtain ⟨_, p'', ι'', hp'', hι'', hf'⟩ := exists_proj_embed_factorization F (ι' ≫ π₁)
      exact (RedexJoin.join₂₁ F (.head _ _ _ (.swapBwd π₁ hπ₁ ι' hι' p'' hp'' ι'' hι'' hf'.symm))
        (.tail _ (.head _ _ rest (.compBwd true p'' hp'' p' hp')))
        (.head _ _ rest (.swapBwd (π₂ ≫ π₁) (hπ₂.comp F hπ₁) ι hι (p' ≫ p'')
          (hp'.comp F hp'') ι'' hι''
          (by rw [← Category.assoc, hfac, Category.assoc, ← hf', Category.assoc])))).symm
  | _, _, _, _, _, .compBwd _ π₁ hπ₁ _ _, .swapPushout _ π₃ p q sq =>
      obtain ⟨_, a, b, sq₂⟩ := exists_pushoutProjSquare F hπ₁ sq.isProj_fst
      exact (RedexJoin.join₂₁ F (.head _ _ _ (.swapPushout π₁ p a b sq₂))
        (.tail _ (.head _ _ rest (.compBwd true b sq₂.isProj_snd q sq.isProj_snd)))
        (.head _ _ rest (.swapPushout _ π₃ a (q ≫ b) (sq.paste_left F sq₂)))).symm
  | _, _, _, _, _, .swapFwd ι hι π₁ hπ₁ p' hp' ι' hι' hfac, .compFwd _ _ _ π₂ hπ₂ =>
      obtain ⟨_, p'', ι'', hp'', hι'', hf'⟩ := exists_proj_embed_factorization F (ι' ≫ π₂)
      exact RedexJoin.join₂₁ F
        (.tail _ (.head _ _ rest (.swapFwd ι' hι' π₂ hπ₂ p'' hp'' ι'' hι'' hf'.symm)))
        (.head _ _ _ (.compFwd true p' hp' p'' hp''))
        (.head _ _ rest (.swapFwd ι hι (π₁ ≫ π₂) (hπ₁.comp F hπ₂) (p' ≫ p'')
          (hp'.comp F hp'') ι'' hι''
          (by rw [← Category.assoc, hfac, Category.assoc, ← hf', Category.assoc])))
  | _, _, _, _, _, .swapBwd π₁ hπ₁ ι hι p' hp' ι' hι' hfac, .compBwd _ _ _ ι₃ hι₃ =>
      obtain ⟨_, p'', ι'', hp'', hι'', hf'⟩ := exists_proj_embed_factorization F (ι₃ ≫ p')
      exact RedexJoin.join₂₁ F
        (.tail _ (.head _ _ rest (.swapBwd p' hp' ι₃ hι₃ p'' hp'' ι'' hι'' hf'.symm)))
        (.head _ _ _ (.compBwd false ι' hι' ι'' hι''))
        (.head _ _ rest (.swapBwd π₁ hπ₁ (ι₃ ≫ ι) (hι₃.comp F hι) p'' hp'' (ι'' ≫ ι')
          (hι''.comp F hι')
          (by rw [Category.assoc, hfac, ← Category.assoc, ← hf', Category.assoc])))
  | _, _, _, _, _, .swapPullback ι₁ ι₂ u v sq, .compBwd _ _ _ ι₃ hι₃ =>
      obtain ⟨_, a, b, sq₂⟩ := exists_pullbackEmbedSquare F sq.isEmbed_snd hι₃
      exact RedexJoin.join₂₁ F (.tail _ (.head _ _ rest (.swapPullback v ι₃ a b sq₂)))
        (.head _ _ _ (.compBwd false u sq.isEmbed_fst a sq₂.isEmbed_fst))
        (.head _ _ rest (.swapPullback ι₁ (ι₃ ≫ ι₂) (a ≫ u) b (sq.paste_right F sq₂)))
  | _, _, _, _, _, .swapPushout π₁ π₂ p q sq, .compFwd _ _ _ π₃ hπ₃ =>
      obtain ⟨_, a, b, sq₂⟩ := exists_pushoutProjSquare F sq.isProj_snd hπ₃
      exact RedexJoin.join₂₁ F (.tail _ (.head _ _ rest (.swapPushout q π₃ a b sq₂)))
        (.head _ _ _ (.compFwd true p sq.isProj_fst a sq₂.isProj_fst))
        (.head _ _ rest (.swapPushout π₁ (π₂ ≫ π₃) (p ≫ a) b (sq.paste_right F sq₂)))
private lemma redexStep_confluent {A B : 𝒞} {w w₁ w₂ : PEZigzag F A B}
    (h₁ : RedexStep F w w₁) (h₂ : RedexStep F w w₂) : RedexJoin F w₁ w₂ := by induction h₁ with
  | head s₁ s₂ rest hloc₁ => cases h₂ with
      | head _ _ _ hloc₂ => exact localPairStep_confluent_same F s₁ s₂ rest hloc₁ hloc₂
      | tail _ hr₂ => cases hr₂ with
          | head _ s₃ rest' hloc₂ => exact adjacent_overlap F s₁ s₂ s₃ rest' hloc₁ hloc₂
          | tail _ hr₂' =>
              exact RedexJoin.single_both F (.append_right F _ hr₂') (.head s₁ s₂ _ hloc₁)
  | tail s₁ hr₁ ih => cases h₂ with
      | head _ s₂ rest hloc₂ => cases hr₁ with
          | head _ s₃ rest' hloc₁ => exact (adjacent_overlap F s₁ s₂ s₃ rest' hloc₂ hloc₁).symm
          | tail _ hr₁' =>
              exact RedexJoin.single_both F (.head s₁ s₂ _ hloc₂) (.append_right F _ hr₁')
      | tail _ hr₂ => exact (ih hr₂).cons F s₁
private lemma step_confluent {A B : 𝒞} {w w₁ w₂ : PEZigzag F A B}
    (h₁ : Step F w w₁) (h₂ : Step F w w₂) : JoinMod F w₁ w₂ := by cases h₁ with
  | redex hr₁ => cases h₂ with
      | redex hr₂ => exact (redexStep_confluent F hr₁ hr₂).to_joinMod F
      | _ => cases hr₁ with | tail _ hr => cases hr
  | idFwd | flipBwd => cases h₂ with
      | redex hr₂ => cases hr₂ with | tail _ hr => cases hr
      | _ => exact ⟨_, _, .refl, .refl, .refl⟩
private lemma star_joinMod {A B : 𝒞} {w w₁ w₂ : PEZigzag F A B}
    (h₁ : StepStar F w w₁) (h₂ : StepStar F w w₂) : JoinMod F w₁ w₂ := by
  suffices ∀ (m : ℕ × ℕ × ℕ) (w w₁ w₂ : PEZigzag F A B), w.measure F = m →
      StepStar F w w₁ → StepStar F w w₂ → JoinMod F w₁ w₂ from this _ w w₁ w₂ rfl h₁ h₂
  intro m; induction m using lexRel_wf.induction with | h m ih =>
    intro w w₁ w₂ hm h₁ h₂
    rcases Relation.ReflTransGen.cases_head h₁ with rfl | ⟨u₁, hu₁, h₁'⟩
    · exact ⟨w₂, w₂, h₂, .refl, .refl⟩
    rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨u₂, hu₂, h₂'⟩
    · exact ⟨w₁, w₁, .refl, h₁, .refl⟩
    obtain ⟨x, y, hux, huy, hxy⟩ := step_confluent F hu₁ hu₂
    obtain ⟨a, b, hw₁a, hxb, hab⟩ := ih _ (hm ▸ hu₁.measure_lt F) u₁ w₁ x rfl h₁' hux
    obtain ⟨b', hyb', hbb'⟩ := isoChain_star_comm F hxy hxb
    obtain ⟨c, d, hb'c, hw₂d, hcd⟩ :=
      ih _ (hm ▸ hu₂.measure_lt F) u₂ b' w₂ rfl (huy.trans hyb') h₂'
    obtain ⟨c', hac', hcc'⟩ := isoChain_star_comm F (IsoChain.symm F (hab.trans hbb')) hb'c
    exact ⟨c', d, hw₁a.trans hac', hw₂d, (IsoChain.symm F hcc').trans hcd⟩
private lemma JoinMod.trans {A B : 𝒞} {w₁ w₂ w₃ : PEZigzag F A B}
    (h₁ : JoinMod F w₁ w₂) (h₂ : JoinMod F w₂ w₃) : JoinMod F w₁ w₃ := by
  rcases h₁ with ⟨x₁, y₁, h₁x, h₂y, hx₁y₁⟩; rcases h₂ with ⟨x₂, y₂, h₂x, h₃y, hx₂y₂⟩
  obtain ⟨z₁, z₂, hy₁z₁, hx₂z₂, hz₁z₂⟩ := star_joinMod F h₂y h₂x
  obtain ⟨z₁', hx₁z₁', hz₁z₁'⟩ := isoChain_star_comm F hx₁y₁.symm hy₁z₁
  obtain ⟨z₂', hy₂z₂', hz₂z₂'⟩ := isoChain_star_comm F hx₂y₂ hx₂z₂
  exact ⟨z₁', z₂', h₁x.trans hx₁z₁', h₃y.trans hy₂z₂', (hz₁z₁'.symm.trans hz₁z₂).trans hz₂z₂'⟩
private lemma JoinMod.cons {A B C : 𝒞} (s : PEStep F A B) {w₁ w₂ : PEZigzag F B C}
    (h : JoinMod F w₁ w₂) : JoinMod F (.cons s w₁) (.cons s w₂) := by
  have hS {x y : PEZigzag F B C} (hx : StepStar F x y) : JoinMod F (.cons s x) (.cons s y) := by
    induction hx with
    | refl => exact ⟨_, _, .refl, .refl, .refl⟩
    | tail _ hb ih => exact ih.trans F (hb.cons_joinMod F s)
  have hI {x y : PEZigzag F B C} (hi : IsoChain F x y) : JoinMod F (.cons s x) (.cons s y) := by
    induction hi with
    | refl => exact ⟨_, _, .refl, .refl, .refl⟩
    | tail _ hb ih =>
        refine ih.trans F ?_; cases hb with
        | mid hm => exact ⟨_, _, .refl, .refl, .single (.mid (.tail s hm))⟩
        | singleFwdIso p hp hι | singleFwdIsoSymm p hp hι =>
            have hi : CategoryTheory.IsIso p := (F.isIso_iff_isEmbed_and_isProj p).2 ⟨hι, hp⟩
            exact JoinMod.cons_single_iso F s (show PEStep.IsIso F _ from hi)
              (show PEStep.IsIso F _ from hi) rfl
  rcases h with ⟨x, y, hx, hy, hxy⟩; exact ((hS hx).trans F (hI hxy)).trans F (hS hy).symm
private lemma toPE_consFwd_redex {A B C : 𝒞} (b : Bool) (f : A ⟶ B) (hf : IsKind F b f)
    (rest : Zigzag 𝒞 B C) :
    RedexStep F (toPE F (.consFwd f rest)) (.cons (.fwd b f hf) (toPE F rest)) := by
  obtain ⟨_, p, ι, hp, hι, hfac, heq⟩ := toPE_consFwd_eq F f rest; rw [heq]; cases b with
  | false =>
      exact redex_absorbLeft_eq F (.fwd true p hp)
        (isIso_left_of_isEmbed_comp F hp hι (hfac.symm ▸ hf)) _ _ (PEStep.fwd_ext F hfac _ _)
  | true =>
      exact redex_absorbRight_eq F (.fwd true p hp) (.fwd false ι hι)
        (isIso_right_of_isProj_comp F hp hι (hfac.symm ▸ hf)) _ (PEStep.fwd_ext F hfac _ _)
private lemma toPE_consBwd_redex {A B C : 𝒞} (b : Bool) (f : B ⟶ A) (hf : IsKind F b f)
    (rest : Zigzag 𝒞 B C) :
    RedexStep F (toPE F (.consBwd f rest)) (.cons (.bwd b f hf) (toPE F rest)) := by
  obtain ⟨_, p, ι, hp, hι, hfac, heq⟩ := toPE_consBwd_eq F f rest; rw [heq]; cases b with
  | false =>
      exact redex_absorbRight_eq F (.bwd false ι hι) (.bwd true p hp)
        (isIso_left_of_isEmbed_comp F hp hι (hfac.symm ▸ hf)) _ (PEStep.bwd_ext F hfac _ _)
  | true =>
      exact redex_absorbLeft_eq F (.bwd false ι hι)
        (isIso_right_of_isProj_comp F hp hι (hfac.symm ▸ hf)) _ _ (PEStep.bwd_ext F hfac _ _)
private lemma toPE_equivStep {A B : 𝒞} {z₁ z₂ : Zigzag 𝒞 A B} (h : EquivStep F z₁ z₂) :
    JoinMod F (toPE F z₁) (toPE F z₂) := by induction h with
  | nil_singleFwd G =>
      rw [show toPE F (.nil G) = .nil G from rfl, Zigzag.singleFwd_def]
      exact ⟨_, _, .refl, .head (.redex (toPE_consFwd_redex F false (𝟙 G)
        (F.isEmbed_of_isIso _) (.nil G))) (.single (.idFwd false (F.isEmbed_of_isIso _))), .refl⟩
  | nil_singleBwd G =>
      rw [show toPE F (.nil G) = .nil G from rfl, Zigzag.singleBwd_def]
      have hs2 : Step F (.cons (.bwd true (𝟙 G) (F.isProj_of_isIso _)) (.nil G))
          (.cons (.fwd true (𝟙 G) (F.isProj_of_isIso _)) (.nil G)) := by
        simpa only [IsIso.inv_id] using
          Step.flipBwd true (𝟙 G) (F.isProj_of_isIso _) inferInstance
      exact ⟨_, _, .refl, .head (.redex (toPE_consBwd_redex F true (𝟙 G) (F.isProj_of_isIso _)
        (.nil G))) (.head hs2 (.single (.idFwd true (F.isProj_of_isIso _)))), .refl⟩
  | compFwd f g rest =>
      obtain ⟨_, p₁, ι₁, hp₁, hι₁, hf₁, heq₁⟩ := toPE_consFwd_eq F f (.consFwd g rest)
      obtain ⟨_, p₂, ι₂, hp₂, hι₂, hf₂, heq₂⟩ := toPE_consFwd_eq F g rest
      obtain ⟨_, p, ι, hp, hι, hfg, heq⟩ := toPE_consFwd_eq F (f ≫ g) rest
      obtain ⟨_, p', ι', hp', hι', hfac⟩ := exists_proj_embed_factorization F (ι₁ ≫ p₂)
      obtain ⟨e, he1, he2⟩ := factorization_unique_iso F (hp₁.comp F hp') (hι'.comp F hι₂) hp hι
        (by rw [hfg, ← hf₁, ← hf₂]; simp only [Category.assoc]; rw [← Category.assoc p', hfac,
          Category.assoc])
      rw [heq₁, heq₂, heq]; refine JoinMod.of_redexStar_mid F ?_ .refl (by
        simpa only [PEStep.shiftRight, PEStep.shiftLeft, Iso.symm_hom, he1,
          (Iso.inv_comp_eq e).mpr he2.symm] using MidIsoStep.nodeIso
          (.fwd true (p₁ ≫ p') (hp₁.comp F hp')) (.fwd false (ι' ≫ ι₂) (hι'.comp F hι₂)) e _)
      simpa only [PEZigzag.cons_append, PEZigzag.nil_append] using RedexStar.three F
        (.tail _ (.head _ _ _ (.swapFwd ι₁ hι₁ p₂ hp₂ p' hp' ι' hι' hfac.symm)))
        (.head _ _ _ (.compFwd true p₁ hp₁ p' hp'))
        (.tail _ (.head _ _ _ (.compFwd false ι' hι' ι₂ hι₂)))
  | compBwd f g rest =>
      obtain ⟨_, p₁, ι₁, hp₁, hι₁, hf₁, heq₁⟩ := toPE_consBwd_eq F f (.consBwd g rest)
      obtain ⟨_, p₂, ι₂, hp₂, hι₂, hf₂, heq₂⟩ := toPE_consBwd_eq F g rest
      obtain ⟨_, p, ι, hp, hι, hfg, heq⟩ := toPE_consBwd_eq F (g ≫ f) rest
      obtain ⟨_, p', ι', hp', hι', hfac⟩ := exists_proj_embed_factorization F (ι₂ ≫ p₁)
      obtain ⟨e, he1, he2⟩ := factorization_unique_iso F hp hι (hp₂.comp F hp') (hι'.comp F hι₁)
        (by rw [hfg, ← hf₂, ← hf₁]; simp only [Category.assoc]; rw [← Category.assoc p', hfac,
          Category.assoc])
      rw [heq₁, heq₂, heq]; refine JoinMod.of_redexStar_mid F ?_ .refl (by
        simpa only [PEStep.shiftRight, PEStep.shiftLeft, Iso.symm_inv, Iso.symm_hom,
          (Iso.comp_inv_eq e).mpr he1.symm, he2] using MidIsoStep.nodeIso
          (.bwd false (ι' ≫ ι₁) (hι'.comp F hι₁)) (.bwd true (p₂ ≫ p') (hp₂.comp F hp'))
          e.symm _)
      simpa only [PEZigzag.cons_append, PEZigzag.nil_append] using RedexStar.three F
        (.tail _ (.head _ _ _ (.swapBwd p₁ hp₁ ι₂ hι₂ p' hp' ι' hι' hfac.symm)))
        (.head _ _ _ (.compBwd false ι₁ hι₁ ι' hι'))
        (.tail _ (.head _ _ _ (.compBwd true p' hp' p₂ hp₂)))
  | @pullbackEmbed _ _ _ _ _ ι₁ ι₂ u v sq rest =>
      refine JoinMod.of_redexStar F (m := .cons (.bwd false u sq.isEmbed_fst)
        (.cons (.fwd false v sq.isEmbed_snd) (toPE F rest))) ?_
        (.head (toPE_consBwd_redex F false u sq.isEmbed_fst (.consFwd v rest))
          (.single (.tail _ (toPE_consFwd_redex F false v sq.isEmbed_snd rest))))
      simpa only [PEZigzag.cons_append, PEZigzag.nil_append] using RedexStar.three F
        (toPE_consFwd_redex F false ι₁ sq.isEmbed_left (.consBwd ι₂ rest))
        (.tail _ (toPE_consBwd_redex F false ι₂ sq.isEmbed_right rest))
        (.head _ _ (toPE F rest) (.swapPullback ι₁ ι₂ u v sq))
  | @pushoutProj _ _ _ _ _ π₁ π₂ p q sq rest =>
      refine JoinMod.of_redexStar F (m := .cons (.fwd true p sq.isProj_fst)
        (.cons (.bwd true q sq.isProj_snd) (toPE F rest))) ?_
        (.head (toPE_consFwd_redex F true p sq.isProj_fst (.consBwd q rest))
          (.single (.tail _ (toPE_consBwd_redex F true q sq.isProj_snd rest))))
      simpa only [PEZigzag.cons_append, PEZigzag.nil_append] using RedexStar.three F
        (toPE_consBwd_redex F true π₁ sq.isProj_left (.consFwd π₂ rest))
        (.tail _ (toPE_consFwd_redex F true π₂ sq.isProj_right rest))
        (.head _ _ (toPE F rest) (.swapPushout π₁ π₂ p q sq))
  | @congr_consFwd _ _ _ _ _ _ _ ih => dsimp only [toPE]; exact (ih.cons F _).cons F _
  | @congr_consBwd _ _ _ _ _ _ _ ih => dsimp only [toPE]; exact (ih.cons F _).cons F _
private lemma equiv_implies_joinMod {A B : 𝒞} {z₁ z₂ : Zigzag 𝒞 A B} (h : Zigzag.Equiv F z₁ z₂) :
    JoinMod F (toPE F z₁) (toPE F z₂) := by rw [Zigzag.equiv_iff] at h; induction h with
  | rel _ _ hs => exact toPE_equivStep F hs
  | refl => exact ⟨_, _, .refl, .refl, .refl⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact JoinMod.trans F h₁ h₂

/-! ### 3. Step-Normal Forms and Backward-Step Elimination -/

private def PEZigzag.NoInversions {A B : 𝒞} : PEZigzag F A B → Prop
  | .nil _ => True | .cons s rest => (s.isClassB F = true → rest.AllClassB) ∧ rest.NoInversions
private lemma StepNormal.noInversions {A B : 𝒞} {w : PEZigzag F A B} (hn : StepNormal F w) :
    w.NoInversions F := by induction w with
  | nil => trivial
  | cons s₁ rest ih =>
      have hrest := ih hn.tail; refine ⟨fun hs₁ ↦ ?_, hrest⟩
      cases rest with | nil => trivial | cons s₂ r' =>
        suffices hs₂ : s₂.isClassB F = true from ⟨hs₂, hrest.1 hs₂⟩
        by_contra hnb; have hf := Bool.eq_false_iff.mpr hnb
        match s₁, s₂ with
        | .fwd false ι hι, .fwd true π hπ =>
            obtain ⟨_, p', ι', hp', hι', hfac⟩ := exists_proj_embed_factorization F (ι ≫ π)
            exact hn _ (.redex (.head _ _ r' (.swapFwd ι hι π hπ p' hp' ι' hι' hfac.symm)))
        | .fwd false ι₁ hι₁, .bwd false ι₂ hι₂ =>
            obtain ⟨_, u, v, sq⟩ := exists_pullbackEmbedSquare F hι₁ hι₂
            exact hn _ (.redex (.head _ _ r' (.swapPullback ι₁ ι₂ u v sq)))
        | .bwd true π₁ hπ₁, .fwd true π₂ hπ₂ =>
            obtain ⟨_, p, q, sq⟩ := exists_pushoutProjSquare F hπ₁ hπ₂
            exact hn _ (.redex (.head _ _ r' (.swapPushout π₁ π₂ p q sq)))
        | .bwd true π hπ, .bwd false ι hι =>
            obtain ⟨_, p', ι', hp', hι', hfac⟩ := exists_proj_embed_factorization F (ι ≫ π)
            exact hn _ (.redex (.head _ _ r' (.swapBwd π hπ ι hι p' hp' ι' hι' hfac.symm)))
        | .fwd true _ _, _ | .bwd false _ _, _ => cases hs₁
        | _, .fwd false _ _ | _, .bwd true _ _ => cases hf
private lemma PEZigzag.AllClassB.eq_bot_of_chaseFwd_eq_bot {A B : 𝒞} {w : PEZigzag F A B}
    (hw : w.AllClassB F) : ∀ {X : Fiber F A}, w.chaseFwd F X = ⊥ → X = ⊥ := by induction w with
  | nil => exact fun h ↦ h
  | cons _ _ ih => exact fun hX ↦ PEStep.eq_bot_of_stepFwd_classB F hw.1 (ih hw.2 hX)
private lemma noBwdProj_of_chaseFwd_bot {A B : 𝒞} {w : PEZigzag F A B}
    (hninv : w.NoInversions F) (hnbwd : w.NoBwdIso F) (hbot : w.chaseFwd F ⊥ = ⊥) :
    w.NoBwdProj F := by induction w with
  | nil => trivial
  | cons s rest ih =>
      rcases hs : s.isClassB F with _ | _
      · refine ⟨fun hf ↦ ?_, ih hninv.2 hnbwd.2 ?_⟩
        · cases s with | fwd => cases hf | bwd b _ _ => cases b <;> [rfl; cases hs]
        · simpa only [PEZigzag.chaseFwd, PEStep.stepFwd_eq_bot_of_classA F hs] using hbot
      · have hsbot : s.stepFwd F ⊥ = ⊥ := (hninv.1 hs).eq_bot_of_chaseFwd_eq_bot F hbot
        refine ⟨fun hf ↦ ?_, ih hninv.2 hnbwd.2 (by rwa [PEZigzag.chaseFwd, hsbot] at hbot)⟩
        cases s with
        | fwd => cases hf
        | bwd b π hπ => cases b with
          | false => cases hs
          | true => exact False.elim (hnbwd.1 rfl ((F.isIso_iff_isEmbed_and_isProj π).2
              ⟨(F.isEmbed_iff_ker_eq_bot π).2
                (by simpa only [PEStep.stepFwd, F.ker_def] using hsbot), hπ⟩))
private lemma noBwdEmbed_of_chaseBwd_top {A B : 𝒞} {w : PEZigzag F A B}
    (hninv : w.NoInversions F) (hnbwd : w.NoBwdIso F) (htop : w.chaseBwd F ⊤ = ⊤) :
    w.NoBwdEmbed F := by induction w with
  | nil => trivial
  | cons s rest ih =>
      rcases hs : s.isClassB F with _ | _
      · have hrt : rest.chaseBwd F ⊤ = ⊤ := PEStep.eq_top_of_stepBwd_classA F hs htop
        refine ⟨fun hf ↦ ?_, ih hninv.2 hnbwd.2 hrt⟩
        cases s with
        | fwd => cases hf
        | bwd b ι hι => cases b with
          | true => cases hs
          | false => exact False.elim (hnbwd.1 rfl ((F.isIso_iff_isEmbed_and_isProj ι).2
              ⟨hι, (F.isProj_iff_im_eq_top ι).2
                (by simpa [PEZigzag.chaseBwd, PEStep.stepBwd, hrt, F.im_def] using htop)⟩))
      · refine ⟨fun hf ↦ ?_, (hninv.1 hs).noBwdEmbed F⟩
        cases s with | fwd => cases hf | bwd b _ _ => cases b <;> [cases hs; rfl]

end NoetherianSection

end PrivateMachinery

/-! ### 4. Homomorphism Induction and Universal Isomorphism Theorems -/

section PublicTheorems

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]
  [F.IsModularForm] [F.IsNoetherianForm] {G H : 𝒞}

/-- Any zigzag `z : Zigzag 𝒞 G H` induces at most one morphism `φ : G ⟶ H`. -/
theorem induces_unique {z : Zigzag 𝒞 G H} {φ₁ φ₂ : G ⟶ H}
    (h₁ : z.Induces F φ₁) (h₂ : z.Induces F φ₂) : φ₁ = φ₂ := by
  rw [Zigzag.induces_iff F] at h₁ h₂
  obtain ⟨x, y, hx, hy, hxy⟩ := equiv_implies_joinMod F (h₁.symm.trans h₂)
  have toPE_single (φ : G ⟶ H) : ∃ hp : (toPE F (singleFwd φ)).IsPureFwd F,
      (toPE F (singleFwd φ)).evalFwd F hp = φ := by
    obtain ⟨_, p, ι, hp, hι, hf, heq⟩ := toPE_consFwd_eq F φ (.nil H)
    rw [← Zigzag.singleFwd_def] at heq; rw [heq]; dsimp only [toPE]
    exact ⟨⟨rfl, rfl, trivial⟩, by simp [PEZigzag.evalFwd, PEStep.fwdHom, hf]⟩
  obtain ⟨hp1, hev1⟩ := toPE_single φ₁; obtain ⟨hp2, hev2⟩ := toPE_single φ₂
  obtain ⟨hx', hex⟩ := hx.isPureFwd F hp1; obtain ⟨hy', hey⟩ := hy.isPureFwd F hp2
  rw [← hev1, hex hx', hxy.evalFwd_eq F hx' hy', ← hey hy', hev2]

/-- **Homomorphism Induction Theorem (existence criterion)**: a zigzag `z : Zigzag 𝒞 G H` induces
a morphism `φ : G ⟶ H` if and only if `chaseFwd F z ⊥ = ⊥` and `chaseBwd F z ⊤ = ⊤`. -/
theorem exists_induces_iff (z : Zigzag 𝒞 G H) :
    (∃ φ : G ⟶ H, z.Induces F φ) ↔ chaseFwd F z ⊥ = ⊥ ∧ chaseBwd F z ⊤ = ⊤ := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨hφ.chaseFwd_bot F, hφ.chaseBwd_top F⟩, fun ⟨hbot, htop⟩ ↦ ?_⟩
  obtain ⟨w, hw, hnorm⟩ := exists_stepNormal F (toPE F z)
  have heq : Zigzag.Equiv F (w.toZigzag F) z :=
    (hw.toZigzag_equiv F).symm.trans (toPE_toZigzag_equiv F z)
  have hpure := isPureFwd_of_no_bwd F
    (noBwdProj_of_chaseFwd_bot F (hnorm.noInversions F) (hnorm.noBwdIso F)
      (by rw [w.chaseFwd_eq_toZigzag F ⊥, heq.chaseFwd_eq F ⊥, hbot]))
    (noBwdEmbed_of_chaseBwd_top F (hnorm.noInversions F) (hnorm.noBwdIso F)
      (by rw [w.chaseBwd_eq_toZigzag F ⊤, heq.chaseBwd_eq F ⊤, htop]))
  exact ⟨w.evalFwd F hpure,
    (Zigzag.induces_iff F).2 (heq.symm.trans (w.toZigzag_equiv_evalFwd F hpure))⟩

/-- **Homomorphism Induction Theorem**: if `chaseFwd F z ⊥ = ⊥` and `chaseBwd F z ⊤ = ⊤`, there
exists a unique morphism `φ : G ⟶ H` induced by `z`, and `chaseFwd F z` / `chaseBwd F z` coincide
with `F.dirImage φ` and `F.invImage φ`. -/
theorem homomorphismInduction (z : Zigzag 𝒞 G H)
    (hbot : chaseFwd F z ⊥ = ⊥) (htop : chaseBwd F z ⊤ = ⊤) :
    ∃! φ : G ⟶ H, z.Induces F φ ∧
      (∀ X : Fiber F G, chaseFwd F z X = F.dirImage φ X) ∧
      (∀ Y : Fiber F H, chaseBwd F z Y = F.invImage φ Y) := by
  obtain ⟨φ, hφ⟩ := (exists_induces_iff F z).2 ⟨hbot, htop⟩
  exact ⟨φ, ⟨hφ, fun X ↦ hφ.chaseFwd_eq F X, fun Y ↦ hφ.chaseBwd_eq F Y⟩,
    fun _ ⟨hψ, _⟩ ↦ induces_unique F hψ hφ⟩

/-- Any zigzag `z : Zigzag 𝒞 G H` induces at most one isomorphism `e : G ≅ H`. -/
theorem inducesIso_unique {z : Zigzag 𝒞 G H} {e₁ e₂ : G ≅ H}
    (h₁ : z.InducesIso F e₁) (h₂ : z.InducesIso F e₂) : e₁ = e₂ := by
  rw [Zigzag.inducesIso_iff F] at h₁ h₂; exact Iso.ext (induces_unique F h₁ h₂)

/-- An induced morphism `φ` along a zigzag `z` is an isomorphism if and only if forward chasing
sends `⊤` to `⊤` and backward chasing sends `⊥` to `⊥`. -/
theorem inducesIso_iff_chase_endpoints {z : Zigzag 𝒞 G H} {φ : G ⟶ H} (h : z.Induces F φ) :
    CategoryTheory.IsIso φ ↔ chaseFwd F z ⊤ = ⊤ ∧ chaseBwd F z ⊥ = ⊥ := by
  constructor
  · intro _; have he : z.InducesIso F (@asIso _ _ _ _ φ ‹_›) := (Zigzag.inducesIso_iff F).2 h
    exact ⟨he.chaseFwd_top F, he.chaseBwd_bot F⟩
  · rintro ⟨htop, hbot⟩; rw [F.isIso_iff_isEmbed_and_isProj]
    exact ⟨(F.isEmbed_iff_ker_eq_bot φ).2 (by rw [F.ker_def, ← h.chaseBwd_eq F ⊥, hbot]),
      (F.isProj_iff_im_eq_top φ).2 (by rw [F.im_def, ← h.chaseFwd_eq F ⊤, htop])⟩

/-- **Universal Isomorphism Theorem (existence criterion)**: a zigzag `z : Zigzag 𝒞 G H` induces
an isomorphism `e : G ≅ H` iff forward and backward chasing preserve both `⊥` and `⊤`. -/
theorem exists_inducesIso_iff (z : Zigzag 𝒞 G H) : (∃ e : G ≅ H, z.InducesIso F e) ↔
    (chaseFwd F z ⊥ = ⊥ ∧ chaseFwd F z ⊤ = ⊤) ∧
      (chaseBwd F z ⊥ = ⊥ ∧ chaseBwd F z ⊤ = ⊤) := by
  constructor
  · rintro ⟨e, he⟩; exact ⟨⟨((Zigzag.inducesIso_iff F).1 he).chaseFwd_bot F, he.chaseFwd_top F⟩,
      ⟨he.chaseBwd_bot F, ((Zigzag.inducesIso_iff F).1 he).chaseBwd_top F⟩⟩
  · rintro ⟨⟨hfb, hft⟩, ⟨hbb, hbt⟩⟩
    obtain ⟨φ, hφ⟩ := (exists_induces_iff F z).2 ⟨hfb, hbt⟩
    exact ⟨@asIso _ _ _ _ φ ((inducesIso_iff_chase_endpoints F hφ).2 ⟨hft, hbb⟩),
      (Zigzag.inducesIso_iff F).2 hφ⟩

/-- **Universal Isomorphism Theorem**: if forward and backward chasing along `z : Zigzag 𝒞 G H`
preserve both `⊥` and `⊤`, then `z` induces a unique isomorphism `e : G ≅ H`. -/
theorem universalIsomorphism (z : Zigzag 𝒞 G H) (hfwd : chaseFwd F z ⊥ = ⊥ ∧ chaseFwd F z ⊤ = ⊤)
    (hbwd : chaseBwd F z ⊥ = ⊥ ∧ chaseBwd F z ⊤ = ⊤) : ∃! e : G ≅ H, z.InducesIso F e := by
  obtain ⟨e, he⟩ := (exists_inducesIso_iff F z).2 ⟨hfwd, hbwd⟩
  exact ⟨e, he, fun _ he' ↦ inducesIso_unique F he' he⟩

end PublicTheorems

end Functor.Zigzag

end CategoryTheory
