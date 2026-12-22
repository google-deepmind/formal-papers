module

public import PaperLib.CategoryTheory.Logic.ElementaryTopos
public import PaperLib.CategoryTheory.Logic.ImplicativeAlgebra

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Set-Based Triposes, Implicative Realizability, and the Tripos-to-Topos Category

This module formalizes set-based triposes (`CategoryTheory.SetTripos`), natural hyperdoctrine
isomorphisms (`CategoryTheory.TriposIso`), Miquel's implicative tripos construction
(`CategoryTheory.SetTripos.implicativeTripos`) over any `CategoryTheory.ImplicativeAlgebra`, and
the cartesian Hyland–Johnstone–Pitts tripos-to-topos category (`CategoryTheory.TriposSet`).

## Main declarations

- `CategoryTheory.SetTripos`: set-based tripos extending `Hyperdoctrine.{w} (Type u)` with
  Frobenius reciprocity, pullback Beck–Chevalley, and a generic predicate classifying all fibers.
- `CategoryTheory.SetTripos.powerSetTripos`: canonical Boolean power-set tripos over `Type u`.
- `CategoryTheory.TriposIso`: natural family of fiberwise order-isomorphisms commuting with
  reindexing (and automatically with existential and universal quantification).
- `CategoryTheory.ImplicativeAlgebra.equivSetoid`,
  `CategoryTheory.ImplicativeAlgebra.instHeytingAlgebraQuotientEquivSetoid`,
  `CategoryTheory.SetTripos.implicativeTripos`: Miquel's implicative tripos on
  `_root_.Quotient (A.equivSetoid X)` with generic predicate `_root_.Quotient.mk _ id` over
  `A.carrier`.
- `CategoryTheory.TriposSet`, `CategoryTheory.TriposSet.FunctionalRel`,
  `CategoryTheory.TriposSet.Hom`, `CategoryTheory.TriposSet.instCategory`,
  `CategoryTheory.TriposSet.instHasTerminal`, `CategoryTheory.TriposSet.instHasBinaryProducts`,
  `CategoryTheory.TriposIso.mapTriposSet`: partial equivalence relations and functional relations
  forming a cartesian category with transport along tripos isomorphisms.

## References

- J. M. E. Hyland, P. T. Johnstone, and A. M. Pitts (1980), *Tripos theory*, Mathematical
  Proceedings of the Cambridge Philosophical Society 88(2), 205–231.
- A. Miquel (2020), *Implicative algebras: a new foundation for realizability and forcing*,
  Mathematical Structures in Computer Science 30(5), 458–510.
- A. M. Pitts (2002), *Tripos theory in retrospect*, Mathematical Structures in Computer Science
  12(3), 265–279.
* Samuele Maschio, *Implicative models of intuitionistic set theory*, arXiv:2301.11740 (2023)
  (source licensed under CC BY 4.0).
-/

public section

universe w w' v u

namespace CategoryTheory

open Limits

/-! ### 1. Set-Based Triposes and Natural Tripos Isomorphisms -/

section SetTriposAndIso

/-- A set-based tripos in the sense of Hyland, Johnstone, and Pitts (1980): a Lawvere first-order
hyperdoctrine over `Type u` satisfying Frobenius reciprocity and pullback Beck–Chevalley, equipped
with a generic predicate `genericPred : fiber genericCarrier` classifying every predicate on every
type `X : Type u` by reindexing along a characteristic map `χ : X → genericCarrier`. -/
structure SetTripos : Type (max (u + 1) (w + 1)) extends Hyperdoctrine.{w} (Type u) where
  /-- Frobenius reciprocity holds along every morphism in `Type u`. -/
  hasFrobenius : toHyperdoctrine.HasFrobenius
  /-- Pullback Beck–Chevalley holds for every pullback square in `Type u`. -/
  hasPullbackBeckChevalley : toHyperdoctrine.HasPullbackBeckChevalley
  /-- Underlying type `Σ` carrying the generic predicate. -/
  genericCarrier : Type u
  /-- Generic predicate `tr ∈ fiber genericCarrier`. -/
  genericPred : fiber genericCarrier
  /-- Every predicate `φ ∈ fiber X` arises as `reindex (TypeCat.ofHom χ) genericPred` for some
  characteristic map `χ : X → genericCarrier`. -/
  classifies : ∀ {X : Type u} (φ : fiber X),
    ∃ χ : X → genericCarrier, reindex (TypeCat.ofHom χ) genericPred = φ

namespace SetTripos

/-- The classical Boolean power-set tripos over `Type u`, with `Set X` fibers and generic
predicate `{p : ULift.{u} Prop | p.down}`. -/
@[expose]
def powerSetTripos : SetTripos.{u, u} where
  toHyperdoctrine := Hyperdoctrine.powerSetHyperdoctrine.{u}
  hasFrobenius := Hyperdoctrine.hasFrobenius_powerSetHyperdoctrine.{u}
  hasPullbackBeckChevalley := Hyperdoctrine.hasPullbackBeckChevalley_powerSetHyperdoctrine.{u}
  genericCarrier := ULift.{u} Prop
  genericPred := {p : ULift.{u} Prop | p.down}
  classifies {X} (S : Set X) := ⟨fun x ↦ ULift.up (x ∈ S), rfl⟩

/-- Reindexing in `SetTripos` along a function `f : X → Y`. -/
abbrev subst (P : SetTripos.{w, u}) {X Y : Type u} (f : X → Y) : P.fiber Y →o P.fiber X :=
  P.reindex (TypeCat.ofHom f)

/-- Existential quantification in `SetTripos` along a function `f : X → Y`. -/
abbrev ex (P : SetTripos.{w, u}) {X Y : Type u} (f : X → Y) : P.fiber X → P.fiber Y :=
  P.existsQuant (TypeCat.ofHom f)

/-- Universal quantification in `SetTripos` along a function `f : X → Y`. -/
abbrev fa (P : SetTripos.{w, u}) {X Y : Type u} (f : X → Y) : P.fiber X → P.fiber Y :=
  P.forallQuant (TypeCat.ofHom f)

/-- Reindexing along `id` acts as the identity. -/
@[simp, grind =]
lemma subst_id (P : SetTripos.{w, u}) {X : Type u} (φ : P.fiber X) :
    P.subst id φ = φ :=
  P.reindex_id X φ

/-- Reindexing along `g ∘ f` factors as `P.subst f (P.subst g φ)`. -/
@[simp, grind =]
lemma subst_comp (P : SetTripos.{w, u}) {X Y Z : Type u} (f : X → Y) (g : Y → Z)
    (φ : P.fiber Z) :
    P.subst (g ∘ f) φ = P.subst f (P.subst g φ) :=
  P.reindex_comp (TypeCat.ofHom f) (TypeCat.ofHom g) φ

/-- Reindexing preserves `⊤`. -/
lemma subst_top (P : SetTripos.{w, u}) {X Y : Type u} (f : X → Y) :
    P.subst f ⊤ = ⊤ :=
  P.reindex_top (TypeCat.ofHom f)

/-- Reindexing preserves `⊥`. -/
lemma subst_bot (P : SetTripos.{w, u}) {X Y : Type u} (f : X → Y) :
    P.subst f ⊥ = ⊥ :=
  P.reindex_bot (TypeCat.ofHom f)

/-- Reindexing preserves binary meets `⊓`. -/
lemma subst_inf (P : SetTripos.{w, u}) {X Y : Type u} (f : X → Y) (φ ψ : P.fiber Y) :
    P.subst f (φ ⊓ ψ) = P.subst f φ ⊓ P.subst f ψ :=
  P.reindex_inf (TypeCat.ofHom f) φ ψ

/-- Reindexing preserves binary joins `⊔`. -/
lemma subst_sup (P : SetTripos.{w, u}) {X Y : Type u} (f : X → Y) (φ ψ : P.fiber Y) :
    P.subst f (φ ⊔ ψ) = P.subst f φ ⊔ P.subst f ψ :=
  P.reindex_sup (TypeCat.ofHom f) φ ψ

/-- Existential quantification Galois characterization `P.ex f φ ≤ ψ ↔ φ ≤ P.subst f ψ`. -/
lemma ex_le_iff (P : SetTripos.{w, u}) {X Y : Type u} (f : X → Y)
    (φ : P.fiber X) (ψ : P.fiber Y) :
    P.ex f φ ≤ ψ ↔ φ ≤ P.subst f ψ :=
  P.existsQuant_le_iff (TypeCat.ofHom f) φ ψ

/-- Universal quantification Galois characterization `ψ ≤ P.fa f φ ↔ P.subst f ψ ≤ φ`. -/
lemma le_fa_iff (P : SetTripos.{w, u}) {X Y : Type u} (f : X → Y)
    (ψ : P.fiber Y) (φ : P.fiber X) :
    ψ ≤ P.fa f φ ↔ P.subst f ψ ≤ φ :=
  P.le_forallQuant_iff (TypeCat.ofHom f) ψ φ

/-- Frobenius reciprocity along any function `f : X → Y`. -/
lemma ex_inf_subst (P : SetTripos.{w, u}) {X Y : Type u} (f : X → Y)
    (φ : P.fiber X) (ψ : P.fiber Y) :
    P.ex f (φ ⊓ P.subst f ψ) = P.ex f φ ⊓ ψ :=
  P.hasFrobenius (TypeCat.ofHom f) φ ψ

/-- Reindexing along any function `f : X → Y` preserves Heyting implication `⇨`. -/
@[simp, grind =]
lemma subst_himp (P : SetTripos.{w, u}) {X Y : Type u} (f : X → Y)
    (ψ χ : P.fiber Y) :
    P.subst f (ψ ⇨ χ) = P.subst f ψ ⇨ P.subst f χ :=
  (P.hasFrobenius (TypeCat.ofHom f)).reindex_himp ψ χ

/-- Any square of functions `g' : W → X`, `f' : W → Y'`, `f : X → Y`, `g : Y' → Y` satisfying the
fiber-product universal property yields a categorical `IsPullback` in `Type u`. -/
lemma isPullback_of_types {W X Y' Y : Type u} (g' : W → X) (f' : W → Y') (f : X → Y) (g : Y' → Y)
    (hcomm : ∀ w, f (g' w) = g (f' w))
    (huniq : ∀ {w₁ w₂ : W}, g' w₁ = g' w₂ → f' w₁ = f' w₂ → w₁ = w₂)
    (hex : ∀ (x : X) (y' : Y'), f x = g y' → ∃ w : W, g' w = x ∧ f' w = y') :
    IsPullback (TypeCat.ofHom g') (TypeCat.ofHom f') (TypeCat.ofHom f) (TypeCat.ofHom g) :=
  (Types.isPullback_iff (TypeCat.ofHom g') (TypeCat.ofHom f)
    (TypeCat.ofHom f') (TypeCat.ofHom g)).mpr
    ⟨by ext w; exact hcomm w, fun _ _ h ↦ huniq h.1 h.2, hex⟩

/-- Existential Beck–Chevalley along any Type pullback square of functions. -/
lemma subst_ex_of_types {W X Y' Y : Type u} (g' : W → X) (f' : W → Y') (f : X → Y) (g : Y' → Y)
    (hcomm : ∀ w, f (g' w) = g (f' w))
    (huniq : ∀ {w₁ w₂ : W}, g' w₁ = g' w₂ → f' w₁ = f' w₂ → w₁ = w₂)
    (hex : ∀ (x : X) (y' : Y'), f x = g y' → ∃ w : W, g' w = x ∧ f' w = y')
    (P : SetTripos.{w, u}) (φ : P.fiber X) :
    P.subst g (P.ex f φ) = P.ex f' (P.subst g' φ) :=
  (P.hasPullbackBeckChevalley (isPullback_of_types g' f' f g hcomm huniq hex)).reindex_existsQuant φ

/-- Universal Beck–Chevalley along any Type pullback square of functions. -/
lemma subst_fa_of_types {W X Y' Y : Type u} (g' : W → X) (f' : W → Y') (f : X → Y) (g : Y' → Y)
    (hcomm : ∀ w, f (g' w) = g (f' w))
    (huniq : ∀ {w₁ w₂ : W}, g' w₁ = g' w₂ → f' w₁ = f' w₂ → w₁ = w₂)
    (hex : ∀ (x : X) (y' : Y'), f x = g y' → ∃ w : W, g' w = x ∧ f' w = y')
    (P : SetTripos.{w, u}) (φ : P.fiber X) :
    P.subst g (P.fa f φ) = P.fa f' (P.subst g' φ) :=
  P.hasPullbackBeckChevalley.reindex_forallQuant (isPullback_of_types g' f' f g hcomm huniq hex) φ

/-- Existential witness introduction under reindexing: if `f ∘ w = g` and `θ ≤ P.subst w φ`,
then `θ ≤ P.subst g (P.ex f φ)`. -/
lemma le_subst_ex_of_witness (P : SetTripos.{w, u}) {Γ X Y : Type u}
    (g : Γ → Y) (f : X → Y) (w : Γ → X) (hw : f ∘ w = g)
    {θ : P.fiber Γ} {φ : P.fiber X} (h : θ ≤ P.subst w φ) :
    θ ≤ P.subst g (P.ex f φ) := by
  calc θ ≤ P.subst w φ := h
    _ ≤ P.subst w (P.subst f (P.ex f φ)) :=
      (P.subst w).monotone ((P.ex_le_iff f φ _).mp le_rfl)
    _ = P.subst g (P.ex f φ) := by rw [← P.subst_comp, hw]

/-- Existential elimination with Frobenius reciprocity over a fiber product
`{p : Γ × X // g p.1 = f p.2}`. -/
lemma subst_ex_inf_le (P : SetTripos.{w, u}) {Γ X Y : Type u}
    (g : Γ → Y) (f : X → Y) (φ : P.fiber X) (ψ χ : P.fiber Γ)
    (h : P.subst (fun p : {p : Γ × X // g p.1 = f p.2} ↦ p.val.2) φ ⊓
        P.subst (fun p ↦ p.val.1) ψ ≤ P.subst (fun p ↦ p.val.1) χ) :
    P.subst g (P.ex f φ) ⊓ ψ ≤ χ := by
  rw [P.subst_ex_of_types (fun p : {p : Γ × X // g p.1 = f p.2} ↦ p.val.2)
    (fun p ↦ p.val.1) f g (fun p ↦ p.property.symm)
    (fun h1 h2 ↦ Subtype.ext (Prod.ext h2 h1))
    (fun x y' hxy ↦ ⟨⟨(y', x), hxy.symm⟩, rfl, rfl⟩) φ,
    ← P.ex_inf_subst, P.ex_le_iff]
  exact h

/-- Internal universal quantification characterization along `_root_.Prod.fst`. -/
lemma le_subst_fa_himp_iff (P : SetTripos.{w, u}) {Γ B Δ : Type u}
    (g : Γ → B) (θ : P.fiber Γ) (φ₁ φ₂ : P.fiber (B × Δ)) :
    θ ≤ P.subst g (P.fa _root_.Prod.fst (φ₁ ⇨ φ₂)) ↔
      P.subst _root_.Prod.fst θ ⊓ P.subst (_root_.Prod.map g id) φ₁ ≤
        P.subst (_root_.Prod.map g id) φ₂ := by
  rw [P.subst_fa_of_types (_root_.Prod.map g id) _root_.Prod.fst _root_.Prod.fst g
    (fun _ ↦ rfl)
    (fun h1 h2 ↦ Prod.ext h2 (Prod.ext_iff.mp h1).2)
    (fun ⟨b, d⟩ γ hbg ↦ ⟨(γ, d), Prod.ext hbg.symm rfl, rfl⟩),
    P.le_fa_iff, P.subst_himp, le_himp_iff]

end SetTripos

/-- An isomorphism of hyperdoctrines over `Type u`: a family of order-isomorphisms
`fiberIso X : P.fiber X ≃o Q.fiber X` commuting naturally with reindexing. -/
@[ext]
structure TriposIso (P : Hyperdoctrine.{w} (Type u)) (Q : Hyperdoctrine.{w'} (Type u)) :
    Type (max (u + 1) w w') where
  /-- Fiberwise order-isomorphism `P.fiber X ≃o Q.fiber X` for every type `X : Type u`. -/
  fiberIso : ∀ X : Type u, P.fiber X ≃o Q.fiber X
  /-- Naturality of `fiberIso` with respect to reindexing along `f : X ⟶ Y`. -/
  reindex_natural : ∀ {X Y : Type u} (f : X ⟶ Y) (φ : P.fiber Y),
    fiberIso X (P.reindex f φ) = Q.reindex f (fiberIso Y φ)

namespace TriposIso

/-- Identity tripos isomorphism `TriposIso P P`. -/
@[expose]
def refl (P : Hyperdoctrine.{w} (Type u)) : TriposIso P P where
  fiberIso _ := OrderIso.refl _
  reindex_natural _ _ := rfl

/-- Inverse tripos isomorphism `TriposIso P Q → TriposIso Q P`. -/
@[expose]
def symm {P : Hyperdoctrine.{w} (Type u)} {Q : Hyperdoctrine.{w'} (Type u)}
    (e : TriposIso P Q) : TriposIso Q P where
  fiberIso X := (e.fiberIso X).symm
  reindex_natural f ψ := by
    apply (e.fiberIso _).injective
    rw [OrderIso.apply_symm_apply, e.reindex_natural, OrderIso.apply_symm_apply]

/-- Composition of tripos isomorphisms. -/
@[expose]
def trans {P : Hyperdoctrine.{w} (Type u)} {Q : Hyperdoctrine.{w'} (Type u)}
    {R : Hyperdoctrine.{v} (Type u)}
    (e₁ : TriposIso P Q) (e₂ : TriposIso Q R) : TriposIso P R where
  fiberIso X := (e₁.fiberIso X).trans (e₂.fiberIso X)
  reindex_natural f φ := by
    simp only [OrderIso.trans_apply, e₁.reindex_natural, e₂.reindex_natural]

/-- Any tripos isomorphism automatically commutes with existential quantification. -/
theorem existsQuant_natural {P : Hyperdoctrine.{w} (Type u)} {Q : Hyperdoctrine.{w'} (Type u)}
    (e : TriposIso P Q) {X Y : Type u} (f : X ⟶ Y) (φ : P.fiber X) :
    e.fiberIso Y (P.existsQuant f φ) = Q.existsQuant f (e.fiberIso X φ) := by
  refine le_antisymm (le_of_forall_ge fun ψ hle ↦ ?_) (le_of_forall_ge fun ψ hle ↦ ?_)
  · have hnat : P.reindex f ((e.fiberIso Y).symm ψ) = (e.fiberIso X).symm (Q.reindex f ψ) :=
      (e.symm.reindex_natural f ψ).symm
    rw [Q.existsQuant_le_iff] at hle
    rw [← (e.fiberIso Y).le_symm_apply, P.existsQuant_le_iff, hnat, (e.fiberIso X).le_symm_apply]
    exact hle
  · have hnat : P.reindex f ((e.fiberIso Y).symm ψ) = (e.fiberIso X).symm (Q.reindex f ψ) :=
      (e.symm.reindex_natural f ψ).symm
    rw [← (e.fiberIso Y).le_symm_apply, P.existsQuant_le_iff, hnat,
      (e.fiberIso X).le_symm_apply] at hle
    exact (Q.existsQuant_le_iff f _ _).mpr hle

/-- Any tripos isomorphism automatically commutes with universal quantification. -/
theorem forallQuant_natural {P : Hyperdoctrine.{w} (Type u)} {Q : Hyperdoctrine.{w'} (Type u)}
    (e : TriposIso P Q) {X Y : Type u} (f : X ⟶ Y) (φ : P.fiber X) :
    e.fiberIso Y (P.forallQuant f φ) = Q.forallQuant f (e.fiberIso X φ) := by
  refine le_antisymm (le_of_forall_le fun ψ hle ↦ ?_) (le_of_forall_le fun ψ hle ↦ ?_)
  · have hnat : P.reindex f ((e.fiberIso Y).symm ψ) = (e.fiberIso X).symm (Q.reindex f ψ) :=
      (e.symm.reindex_natural f ψ).symm
    rw [← (e.fiberIso Y).symm_apply_le, P.le_forallQuant_iff, hnat,
      (e.fiberIso X).symm_apply_le] at hle
    exact (Q.le_forallQuant_iff f _ _).mpr hle
  · have hnat : P.reindex f ((e.fiberIso Y).symm ψ) = (e.fiberIso X).symm (Q.reindex f ψ) :=
      (e.symm.reindex_natural f ψ).symm
    rw [Q.le_forallQuant_iff, ← (e.fiberIso X).symm_apply_le, ← hnat,
      ← P.le_forallQuant_iff] at hle
    exact (e.fiberIso Y).symm_apply_le.mp hle

end TriposIso

end SetTriposAndIso

/-! ### 2. Miquel's Implicative Tripos and Completeness Hypothesis -/

section ImplicativeTripos

namespace ImplicativeAlgebra

/-- The setoid on `X → A` induced by uniform implicative equivalence `A.equiv`. -/
@[expose]
def equivSetoid (A : ImplicativeAlgebra.{u}) (X : Type*) : Setoid (X → A) where
  r := A.equiv
  iseqv := A.equiv_equivalence

/-- Definitional characterization of equivalence in `A.equivSetoid X`. -/
@[simp, grind =]
lemma equivSetoid_r_iff (A : ImplicativeAlgebra.{u}) {X : Type*} (φ ψ : X → A) :
    (A.equivSetoid X).r φ ψ ↔ A.equiv φ ψ := Iff.rfl

/-- Bottom truth value `⨅ c : A, A.imp ⊤ c` in the implicative tripos, realizing `⊥ → a`. -/
theorem entails_bot_left (A : ImplicativeAlgebra.{u}) {X : Type*} (φ : X → A) :
    A.entails (fun _ : X ↦ ⨅ c : A, A.imp ⊤ c) φ := by
  let t : LTerm A := .lam (.app (.var 0) (.lam (.var 0)))
  have ht : t.IsPure := by simp [t]
  let env : ℕ → A := fun _ ↦ A.iComb
  have hmem : t.eval A env ∈ A.separator :=
    ht.eval_mem_separator fun _ ↦ A.iComb_mem_separator
  refine A.separator_upper hmem (le_iInf fun x ↦ ?_)
  have hbot : (⨅ c : A, A.imp ⊤ c) ≤ A.imp ⊤ (φ x) := iInf_le _ (φ x)
  refine le_trans ?_ (A.imp_antitone_left hbot)
  refine lam_rule fun f hf ↦ ?_
  exact app_rule hf le_top

/-- Currying equivalence `A.entails χ (φ ⇨ ψ) ↔ A.entails (χ × φ) ψ` for uniform entailment. -/
theorem entails_prod_le_iff (A : ImplicativeAlgebra.{u}) {X : Type*} (χ φ ψ : X → A) :
    A.entails χ (fun x ↦ A.imp (φ x) (ψ x)) ↔ A.entails (fun x ↦ A.prod (χ x) (φ x)) ψ := by
  constructor
  · intro h
    let t : LTerm A :=
      .lam (.lam (.app (.app (.var 1) (.app LTerm.p1Lam (.var 0))) (.app LTerm.p2Lam (.var 0))))
    have ht : t.IsPure := by simp [t]
    let env : ℕ → A := fun _ ↦ A.iComb
    have hmem : (LTerm.app t (.const (⨅ x, A.imp (χ x) (A.imp (φ x) (ψ x))))).eval A env ∈
        A.separator :=
      LTerm.eval_mem_separator ⟨ht.paramsIn A.separator, h⟩ fun _ ↦ A.iComb_mem_separator
    refine A.separator_upper hmem (le_iInf fun x ↦ ?_)
    have hr : (LTerm.const (⨅ y, A.imp (χ y) (A.imp (φ y) (ψ y)))).eval A env ≤
        A.imp (χ x) (A.imp (φ x) (ψ x)) := iInf_le _ x
    have hle : t.eval A env ≤
        A.imp (A.imp (χ x) (A.imp (φ x) (ψ x))) (A.imp (A.prod (χ x) (φ x)) (ψ x)) := by
      refine lam_rule fun r hr' ↦ lam_rule fun p hp ↦ ?_
      exact app_rule (app_rule hr' (fst_rule hp)) (snd_rule hp)
    exact app_rule hle hr
  · intro h
    let t : LTerm A :=
      .lam (.lam (.lam (.app (.var 2) (.app (.app LTerm.pLam (.var 1)) (.var 0)))))
    have ht : t.IsPure := by simp [t]
    let env : ℕ → A := fun _ ↦ A.iComb
    have hmem : (LTerm.app t (.const (⨅ x, A.imp (A.prod (χ x) (φ x)) (ψ x)))).eval A env ∈
        A.separator :=
      LTerm.eval_mem_separator ⟨ht.paramsIn A.separator, h⟩ fun _ ↦ A.iComb_mem_separator
    refine A.separator_upper hmem (le_iInf fun x ↦ ?_)
    have hr : (LTerm.const (⨅ y, A.imp (A.prod (χ y) (φ y)) (ψ y))).eval A env ≤
        A.imp (A.prod (χ x) (φ x)) (ψ x) := iInf_le _ x
    have hle : t.eval A env ≤
        A.imp (A.imp (A.prod (χ x) (φ x)) (ψ x)) (A.imp (χ x) (A.imp (φ x) (ψ x))) := by
      refine lam_rule fun r hr' ↦ lam_rule fun c hc ↦ lam_rule fun a ha ↦ ?_
      exact app_rule hr' (pair_rule hc ha)
    exact app_rule hle hr

/-- Heyting algebra structure on the predicate quotient `_root_.Quotient (A.equivSetoid X)` ordered
by uniform implicative entailment `[φ] ≤ [ψ] ↔ A.entails φ ψ`. -/
instance instHeytingAlgebraQuotientEquivSetoid (A : ImplicativeAlgebra.{u}) (X : Type*) :
    HeytingAlgebra (_root_.Quotient (A.equivSetoid X)) where
  le := _root_.Quotient.lift₂ A.entails fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ A.entails_trans h₁.2 (A.entails_trans h h₂.1),
      fun h ↦ A.entails_trans h₁.1 (A.entails_trans h h₂.2)⟩
  le_refl := _root_.Quotient.ind fun φ ↦ A.entails_refl φ
  le_trans := _root_.Quotient.ind fun _ ↦ _root_.Quotient.ind fun _ ↦
    _root_.Quotient.ind fun _ h₁ h₂ ↦ A.entails_trans h₁ h₂
  le_antisymm := _root_.Quotient.ind fun _ ↦ _root_.Quotient.ind fun _ h₁ h₂ ↦
    _root_.Quotient.sound ⟨h₁, h₂⟩
  top := _root_.Quotient.mk (A.equivSetoid X) (fun _ ↦ (⊤ : A))
  bot := _root_.Quotient.mk (A.equivSetoid X) (fun _ ↦ ⨅ c : A, A.imp ⊤ c)
  sup := _root_.Quotient.map₂ (fun φ ψ x ↦ A.sum (φ x) (ψ x))
    (fun _ _ h₁ _ _ h₂ ↦ A.equiv_sum_congr h₁ h₂)
  inf := _root_.Quotient.map₂ (fun φ ψ x ↦ A.prod (φ x) (ψ x))
    (fun _ _ h₁ _ _ h₂ ↦ A.equiv_prod_congr h₁ h₂)
  himp := _root_.Quotient.map₂ (fun φ ψ x ↦ A.imp (φ x) (ψ x))
    (fun _ _ h₁ _ _ h₂ ↦ A.equiv_imp_congr h₁ h₂)
  compl := _root_.Quotient.map (fun φ x ↦ A.imp (φ x) (⨅ c : A, A.imp ⊤ c))
    (fun _ _ h ↦ A.equiv_imp_congr h (A.equiv_equivalence.refl _))
  le_top := _root_.Quotient.ind fun φ ↦ by
    change A.entails φ (fun _ ↦ (⊤ : A))
    rw [A.entails_def]
    simp [A.imp_top]
  bot_le := _root_.Quotient.ind fun φ ↦ A.entails_bot_left φ
  le_sup_left := _root_.Quotient.ind fun φ ↦ _root_.Quotient.ind fun ψ ↦ by
    refine A.separator_upper
      (LTerm.isPure_j1Lam.eval_mem_separator fun _ ↦ A.iComb_mem_separator)
      (le_iInf fun x ↦ ?_)
    refine lam_rule fun a ha ↦ ?_
    simp only [LTerm.eval_lam, sum_def, le_iInf_iff]
    intro c
    refine lam_rule fun f hf ↦ lam_rule fun _ _ ↦ ?_
    exact app_rule hf ha
  le_sup_right := _root_.Quotient.ind fun φ ↦ _root_.Quotient.ind fun ψ ↦ by
    refine A.separator_upper
      (LTerm.isPure_j2Lam.eval_mem_separator fun _ ↦ A.iComb_mem_separator)
      (le_iInf fun x ↦ ?_)
    refine lam_rule fun b hb ↦ ?_
    simp only [LTerm.eval_lam, sum_def, le_iInf_iff]
    intro c
    refine lam_rule fun _ _ ↦ lam_rule fun g hg ↦ ?_
    exact app_rule hg hb
  sup_le := _root_.Quotient.ind fun φ ↦ _root_.Quotient.ind fun ψ ↦
    _root_.Quotient.ind fun χ h₁ h₂ ↦ by
    let t : LTerm A :=
      .lam (.lam (.lam (.app (.app (.app LTerm.eLam (.var 0)) (.var 2)) (.var 1))))
    have ht : t.IsPure := by simp [t]
    let env : ℕ → A := fun _ ↦ A.iComb
    have hmem : (LTerm.app (LTerm.app t (.const (⨅ x, A.imp (φ x) (χ x))))
        (.const (⨅ x, A.imp (ψ x) (χ x)))).eval A env ∈ A.separator :=
      LTerm.eval_mem_separator ⟨⟨ht.paramsIn A.separator, h₁⟩, h₂⟩ fun _ ↦ A.iComb_mem_separator
    refine A.separator_upper hmem (le_iInf fun x ↦ ?_)
    have hr₁ : (LTerm.const (⨅ y, A.imp (φ y) (χ y))).eval A env ≤ A.imp (φ x) (χ x) := iInf_le _ x
    have hr₂ : (LTerm.const (⨅ y, A.imp (ψ y) (χ y))).eval A env ≤ A.imp (ψ x) (χ x) := iInf_le _ x
    have hle : t.eval A env ≤
        A.imp (A.imp (φ x) (χ x))
          (A.imp (A.imp (ψ x) (χ x)) (A.imp (A.sum (φ x) (ψ x)) (χ x))) := by
      refine lam_rule fun u hu ↦ lam_rule fun v hv ↦ lam_rule fun s hs ↦ ?_
      exact sumElim_rule hs hu hv
    exact app_rule (app_rule hle hr₁) hr₂
  inf_le_left := _root_.Quotient.ind fun φ ↦ _root_.Quotient.ind fun ψ ↦ by
    refine A.separator_upper
      (LTerm.isPure_p1Lam.eval_mem_separator fun _ ↦ A.iComb_mem_separator)
      (le_iInf fun x ↦ ?_)
    refine lam_rule fun p hp ↦ ?_
    have hp' : p ≤ A.imp (A.imp (φ x) (A.imp (ψ x) (φ x))) (φ x) := hp.trans (iInf_le _ (φ x))
    have hk : (LTerm.kLam : LTerm A).eval A (fun n ↦ Nat.casesOn n p fun _ ↦ A.iComb) ≤
        A.imp (φ x) (A.imp (ψ x) (φ x)) := by
      rw [LTerm.kLam_eval]
      exact (iInf_le _ (φ x)).trans (iInf_le _ (ψ x))
    exact app_rule hp' hk
  inf_le_right := _root_.Quotient.ind fun φ ↦ _root_.Quotient.ind fun ψ ↦ by
    refine A.separator_upper
      (LTerm.isPure_p2Lam.eval_mem_separator fun _ ↦ A.iComb_mem_separator)
      (le_iInf fun x ↦ ?_)
    refine lam_rule fun p hp ↦ ?_
    have hp' : p ≤ A.imp (A.imp (φ x) (A.imp (ψ x) (ψ x))) (ψ x) := hp.trans (iInf_le _ (ψ x))
    have hk : (LTerm.kbarLam : LTerm A).eval A (fun n ↦ Nat.casesOn n p fun _ ↦ A.iComb) ≤
        A.imp (φ x) (A.imp (ψ x) (ψ x)) :=
      lam_rule fun _ _ ↦ lam_rule fun _ hy ↦ hy
    exact app_rule hp' hk
  le_inf := _root_.Quotient.ind fun χ ↦ _root_.Quotient.ind fun φ ↦
    _root_.Quotient.ind fun ψ h₁ h₂ ↦ by
    let t : LTerm A :=
      .lam (.lam (.lam (.app (.app LTerm.pLam (.app (.var 2) (.var 0))) (.app (.var 1) (.var 0)))))
    have ht : t.IsPure := by simp [t]
    let env : ℕ → A := fun _ ↦ A.iComb
    have hmem : (LTerm.app (LTerm.app t (.const (⨅ x, A.imp (χ x) (φ x))))
        (.const (⨅ x, A.imp (χ x) (ψ x)))).eval A env ∈ A.separator :=
      LTerm.eval_mem_separator ⟨⟨ht.paramsIn A.separator, h₁⟩, h₂⟩ fun _ ↦ A.iComb_mem_separator
    refine A.separator_upper hmem (le_iInf fun x ↦ ?_)
    have hr₁ : (LTerm.const (⨅ y, A.imp (χ y) (φ y))).eval A env ≤ A.imp (χ x) (φ x) := iInf_le _ x
    have hr₂ : (LTerm.const (⨅ y, A.imp (χ y) (ψ y))).eval A env ≤ A.imp (χ x) (ψ x) := iInf_le _ x
    have hle : t.eval A env ≤
        A.imp (A.imp (χ x) (φ x))
          (A.imp (A.imp (χ x) (ψ x)) (A.imp (χ x) (A.prod (φ x) (ψ x)))) := by
      refine lam_rule fun u hu ↦ lam_rule fun v hv ↦ lam_rule fun c hc ↦ ?_
      exact pair_rule (app_rule hu hc) (app_rule hv hc)
    exact app_rule (app_rule hle hr₁) hr₂
  le_himp_iff := _root_.Quotient.ind fun χ ↦ _root_.Quotient.ind fun φ ↦
    _root_.Quotient.ind fun ψ ↦ A.entails_prod_le_iff χ φ ψ
  himp_bot := _root_.Quotient.ind fun _ ↦ rfl

/-- Characterization of the order `≤` on `_root_.Quotient (A.equivSetoid X)` by `A.entails`. -/
@[simp, grind =]
lemma quotient_mk_le_iff (A : ImplicativeAlgebra.{u}) {X : Type*} (φ ψ : X → A) :
    (_root_.Quotient.mk (A.equivSetoid X) φ : _root_.Quotient (A.equivSetoid X)) ≤
      _root_.Quotient.mk (A.equivSetoid X) ψ ↔ A.entails φ ψ :=
  Iff.rfl

/-- Galois adjunction characterization for fiberwise existential quantification in `A`. -/
theorem entails_iExists_fib_iff (A : ImplicativeAlgebra.{u}) {X Y : Type u}
    (f : X → Y) (φ : X → A) (ψ : Y → A) :
    A.entails (fun y ↦ A.iExists (fun p : {x : X // f x = y} ↦ φ p.val)) ψ ↔
      A.entails (fun x ↦ φ x) (fun x ↦ ψ (f x)) := by
  constructor
  · intro h
    let t : LTerm A := .lam (.lam (.app (.var 1) (.lam (.app (.var 0) (.var 1)))))
    have ht : t.IsPure := by simp [t]
    let env : ℕ → A := fun _ ↦ A.iComb
    have hmem : (LTerm.app t (.const (⨅ y, A.imp (A.iExists (fun p : {x // f x = y} ↦ φ p.val))
        (ψ y)))).eval A env ∈ A.separator :=
      LTerm.eval_mem_separator ⟨ht.paramsIn A.separator, h⟩ fun _ ↦ A.iComb_mem_separator
    refine A.separator_upper hmem (le_iInf fun x ↦ ?_)
    have hr : (LTerm.const (⨅ y, A.imp (A.iExists (fun p : {x' // f x' =
        y} ↦ φ p.val)) (ψ y))).eval A
        env ≤ A.imp (A.iExists (fun p : {x' // f x' = f x} ↦ φ p.val)) (ψ (f x)) :=
      iInf_le _ (f x)
    have hle : t.eval A env ≤
        A.imp (A.imp (A.iExists (fun p : {x' // f x' = f x} ↦ φ p.val)) (ψ (f x)))
          (A.imp (φ x) (ψ (f x))) := by
      refine lam_rule fun r hr' ↦ lam_rule fun a ha ↦ ?_
      have hex : (LTerm.lam (.app (.var 0) ((LTerm.var 0).shift 0))).eval A
          (fun n ↦ Nat.casesOn n a (fun m ↦ Nat.casesOn m r env)) ≤
          A.iExists (fun p : {x' // f x' = f x} ↦ φ p.val) :=
        existsIntro_rule (⟨x, rfl⟩ : {x' // f x' = f x}) ha
      exact app_rule hr' hex
    exact app_rule hle hr
  · intro h
    let t : LTerm A := .lam (.lam (.app (.var 0) (.lam (.app (.var 2) (.var 0)))))
    have ht : t.IsPure := by simp [t]
    let env : ℕ → A := fun _ ↦ A.iComb
    have hmem : (LTerm.app t (.const (⨅ x, A.imp (φ x) (ψ (f x))))).eval A env ∈
        A.separator :=
      LTerm.eval_mem_separator ⟨ht.paramsIn A.separator, h⟩ fun _ ↦ A.iComb_mem_separator
    refine A.separator_upper hmem (le_iInf fun y ↦ ?_)
    have hr : (LTerm.const (⨅ x, A.imp (φ x) (ψ (f x)))).eval A env ≤
        ⨅ x, A.imp (φ x) (ψ (f x)) := le_rfl
    have hle : t.eval A env ≤
        A.imp (⨅ x, A.imp (φ x) (ψ (f x)))
          (A.imp (A.iExists (fun p : {x // f x = y} ↦ φ p.val)) (ψ y)) := by
      refine lam_rule fun r hr' ↦ lam_rule fun e he ↦ ?_
      refine existsElim_rule he fun p a ha ↦ ?_
      have hy : ψ (f p.val) = ψ y := congrArg ψ p.property
      have hrp : r ≤ A.imp (φ p.val) (ψ y) := by
        rw [← hy]
        exact hr'.trans (iInf_le _ p.val)
      exact app_rule hrp ha
    exact app_rule hle hr

/-- Galois adjunction characterization for fiberwise universal quantification in `A`. -/
theorem entails_iForall_fib_iff (A : ImplicativeAlgebra.{u}) {X Y : Type u}
    (f : X → Y) (ψ : Y → A) (φ : X → A) :
    A.entails ψ (fun y ↦ A.iForall (fun p : {x : X // f x = y} ↦ φ p.val)) ↔
      A.entails (fun x ↦ ψ (f x)) (fun x ↦ φ x) := by
  simp only [A.entails_def, A.iForall_def, A.imp_iInf]
  constructor
  · intro h
    refine A.separator_upper h (le_iInf fun x ↦ ?_)
    exact (iInf_le _ (f x)).trans (iInf_le _ (⟨x, rfl⟩ : {x' : X // f x' = f x}))
  · intro h
    refine A.separator_upper h (le_iInf fun y ↦ le_iInf fun p ↦ ?_)
    have hy : ψ (f p.val) = ψ y := congrArg ψ p.property
    rw [← hy]
    exact iInf_le _ p.val

end ImplicativeAlgebra

namespace SetTripos

/-- **Miquel's Implicative Tripos**: every implicative algebra `A : ImplicativeAlgebra.{u}`
induces a set-based tripos `implicativeTripos A : SetTripos.{u, u}` whose fiber over `X : Type u` is
the Heyting quotient `_root_.Quotient (A.equivSetoid X)` and whose generic predicate is
`_root_.Quotient.mk (A.equivSetoid A.carrier) id` on `A.carrier`. -/
@[expose]
def implicativeTripos (A : ImplicativeAlgebra.{u}) : SetTripos.{u, u} where
  fiber X := _root_.Quotient (A.equivSetoid X)
  reindex f :=
    { toFun := _root_.Quotient.map (fun ψ x ↦ ψ (f x))
        (fun _ _ h ↦ ⟨A.entails_comp f h.1, A.entails_comp f h.2⟩)
      monotone' := _root_.Quotient.ind fun _ ↦ _root_.Quotient.ind fun _ h ↦
        A.entails_comp f (show A.entails _ _ from h) }
  reindex_id _ := _root_.Quotient.ind fun _ ↦ rfl
  reindex_comp _ _ := _root_.Quotient.ind fun _ ↦ rfl
  existsQuant f :=
    _root_.Quotient.lift
      (fun φ ↦ _root_.Quotient.mk _ (fun y ↦ A.iExists (fun p : {x // f x = y} ↦ φ p.val)))
      (fun φ₁ φ₂ h ↦ _root_.Quotient.sound
        ⟨(A.entails_iExists_fib_iff f φ₁ _).mpr
            (A.entails_trans h.1 ((A.entails_iExists_fib_iff f φ₂ _).mp (A.entails_refl _))),
         (A.entails_iExists_fib_iff f φ₂ _).mpr
            (A.entails_trans h.2 ((A.entails_iExists_fib_iff f φ₁ _).mp (A.entails_refl _)))⟩)
  gc_exists f := _root_.Quotient.ind fun φ ↦ _root_.Quotient.ind fun ψ ↦
    A.entails_iExists_fib_iff f φ ψ
  forallQuant f :=
    _root_.Quotient.lift
      (fun φ ↦ _root_.Quotient.mk _ (fun y ↦ A.iForall (fun p : {x // f x = y} ↦ φ p.val)))
      (fun φ₁ φ₂ h ↦ _root_.Quotient.sound
        ⟨(A.entails_iForall_fib_iff f _ φ₂).mpr
            (A.entails_trans ((A.entails_iForall_fib_iff f _ φ₁).mp (A.entails_refl _)) h.1),
         (A.entails_iForall_fib_iff f _ φ₁).mpr
            (A.entails_trans ((A.entails_iForall_fib_iff f _ φ₂).mp (A.entails_refl _)) h.2)⟩)
  gc_forall f := _root_.Quotient.ind fun ψ ↦ _root_.Quotient.ind fun φ ↦
    (A.entails_iForall_fib_iff f ψ φ).symm
  hasFrobenius _ _ f :=
    (Hyperdoctrine.satisfiesFrobenius_iff_map_himp _ f).mpr
      (_root_.Quotient.ind fun _ ↦ _root_.Quotient.ind fun _ ↦ rfl)
  hasPullbackBeckChevalley := fun {W X Y' Y} {g' f' f g} h ↦
    ⟨_root_.Quotient.ind fun φ ↦ le_antisymm
      (A.entails_of_le fun y' ↦ by
        simp only [A.iExists_def, le_iInf_iff]
        intro c
        refine (iInf_le _ c).trans (A.imp_antitone_left (le_iInf fun p ↦ ?_))
        obtain ⟨w, hgw, hfw⟩ := ((Types.isPullback_iff g' f f' g).mp h).2.2 p.val y' p.property
        have hEq : φ (g' w) = φ p.val := congrArg φ hgw
        rw [← hEq]
        exact iInf_le (fun q : {w : W // f' w = y'} ↦ A.imp (φ (g' q.val)) c) ⟨w, hfw⟩)
      (A.entails_of_le fun y' ↦ by
        simp only [A.iExists_def, le_iInf_iff]
        intro c
        refine (iInf_le _ c).trans (A.imp_antitone_left (le_iInf fun q ↦ ?_))
        have hComm : f (g' q.val) = g y' :=
          (ConcreteCategory.congr_hom h.w q.val).trans (congrArg g q.property)
        exact iInf_le (fun p : {x : X // f x = g y'} ↦ A.imp (φ p.val) c) ⟨g' q.val, hComm⟩)⟩
  genericCarrier := A.carrier
  genericPred := _root_.Quotient.mk (A.equivSetoid A.carrier) id
  classifies := _root_.Quotient.ind fun φ ↦ ⟨φ, rfl⟩

/-- The fiber of `implicativeTripos A` over `X : Type u` is `_root_.Quotient (A.equivSetoid X)`. -/
lemma implicativeTripos_fiber (A : ImplicativeAlgebra.{u}) (X : Type u) :
    (implicativeTripos A).fiber X = _root_.Quotient (A.equivSetoid X) := rfl

/-- Reindexing in `implicativeTripos A` on a representative `φ : Y → A`. -/
@[simp, grind =]
lemma implicativeTripos_reindex_mk (A : ImplicativeAlgebra.{u}) {X Y : Type u}
    (f : X ⟶ Y) (φ : Y → A) :
    (implicativeTripos A).reindex f
        (show (implicativeTripos A).fiber Y from _root_.Quotient.mk (A.equivSetoid Y) φ) =
      (show (implicativeTripos A).fiber X from
        _root_.Quotient.mk (A.equivSetoid X) (fun x ↦ φ (f x))) := rfl

/-- Generic predicate of `implicativeTripos A` is `_root_.Quotient.mk (A.equivSetoid A.carrier) id`.
-/
@[simp, grind =]
lemma implicativeTripos_genericPred (A : ImplicativeAlgebra.{u}) :
    (implicativeTripos A).genericPred =
      (show (implicativeTripos A).fiber A.carrier from
        _root_.Quotient.mk (A.equivSetoid A.carrier) id) := rfl

end SetTripos

end ImplicativeTripos

/-! ### 3. The Tripos-to-Topos Category `TriposSet P` -/

section TriposSetCategory

/-- An object of the tripos-to-topos category `TriposSet P`: a set `carrier : Type u` equipped with
a symmetric and transitive `P`-valued partial equivalence relation
`rel : P.fiber (carrier × carrier)`. -/
structure TriposSet (P : SetTripos.{w, u}) : Type (max (u + 1) w) where
  /-- Underlying carrier set. -/
  carrier : Type u
  /-- Partial equivalence relation `~_X` in `P.fiber (carrier × carrier)`. -/
  rel : P.fiber (carrier × carrier)
  /-- Symmetry of `rel`. -/
  symm : P.subst _root_.Prod.swap rel ≤ rel
  /-- Transitivity of `rel`. -/
  trans :
    P.subst (fun t : carrier × carrier × carrier ↦ (t.1, t.2.1)) rel ⊓
        P.subst (fun t : carrier × carrier × carrier ↦ (t.2.1, t.2.2)) rel ≤
      P.subst (fun t : carrier × carrier × carrier ↦ (t.1, t.2.2)) rel

namespace TriposSet

variable {P : SetTripos.{w, u}}

/-- Diagonal existence predicate `E_X(x) := (x ~_X x)` in `P.fiber X.carrier`. -/
@[expose]
def eqDiag (X : TriposSet P) : P.fiber X.carrier :=
  P.subst (fun x ↦ (x, x)) X.rel

/-- Symmetry of `X.rel` in an arbitrary context `Γ`. -/
lemma subst_swap_rel (X : TriposSet P) {Γ : Type u} (f g : Γ → X.carrier) :
    P.subst (fun γ ↦ (f γ, g γ)) X.rel ≤ P.subst (fun γ ↦ (g γ, f γ)) X.rel := by
  have hcomp : (fun γ ↦ (f γ, g γ)) = _root_.Prod.swap ∘ (fun γ ↦ (g γ, f γ)) := rfl
  rw [hcomp, P.subst_comp]
  exact (P.subst (fun γ ↦ (g γ, f γ))).monotone X.symm

/-- Transitivity of `X.rel` in an arbitrary context `Γ`. -/
lemma subst_trans_rel (X : TriposSet P) {Γ : Type u} (f g h : Γ → X.carrier) :
    P.subst (fun γ ↦ (f γ, g γ)) X.rel ⊓ P.subst (fun γ ↦ (g γ, h γ)) X.rel ≤
      P.subst (fun γ ↦ (f γ, h γ)) X.rel := by
  let k : Γ → X.carrier × X.carrier × X.carrier := fun γ ↦ (f γ, g γ, h γ)
  have h0 : P.subst k
      (P.subst (fun t : X.carrier × X.carrier × X.carrier ↦ (t.1, t.2.1)) X.rel ⊓
        P.subst (fun t : X.carrier × X.carrier × X.carrier ↦ (t.2.1, t.2.2)) X.rel) ≤
      P.subst k (P.subst (fun t : X.carrier × X.carrier × X.carrier ↦ (t.1, t.2.2)) X.rel) :=
    (P.subst k).monotone X.trans
  simpa only [P.subst_inf, ← P.subst_comp, Function.comp_def] using h0

/-- Left strictness of `X.rel`: `f(γ) ~_X g(γ) ≤ E_X(f(γ))`. -/
lemma subst_rel_le_eqDiag_left (X : TriposSet P) {Γ : Type u} (f g : Γ → X.carrier) :
    P.subst (fun γ ↦ (f γ, g γ)) X.rel ≤ P.subst f X.eqDiag := by
  have heq : P.subst f X.eqDiag = P.subst (fun γ ↦ (f γ, f γ)) X.rel := by
    rw [eqDiag, ← P.subst_comp]
  rw [heq]
  exact (le_inf le_rfl (X.subst_swap_rel f g)).trans (X.subst_trans_rel f g f)

/-- Right strictness of `X.rel`: `f(γ) ~_X g(γ) ≤ E_X(g(γ))`. -/
lemma subst_rel_le_eqDiag_right (X : TriposSet P) {Γ : Type u} (f g : Γ → X.carrier) :
    P.subst (fun γ ↦ (f γ, g γ)) X.rel ≤ P.subst g X.eqDiag := by
  have heq : P.subst g X.eqDiag = P.subst (fun γ ↦ (g γ, g γ)) X.rel := by
    rw [eqDiag, ← P.subst_comp]
  rw [heq]
  exact (le_inf (X.subst_swap_rel f g) le_rfl).trans (X.subst_trans_rel g f g)

/-- A functional relation `F : X ⟶ Y` in `TriposSet P`: a predicate `rel : P.fiber (X.carrier ×
Y.carrier)` that is strict (`F(x, y) ≤ E_X(x) ∧ E_Y(y)`), relationally extensional, single-valued,
and total (`E_X(x) ≤ ∃ y, F(x, y)`). -/
@[ext]
structure FunctionalRel (X Y : TriposSet P) : Type w where
  /-- Underlying `P`-valued relation on `X.carrier × Y.carrier`. -/
  rel : P.fiber (X.carrier × Y.carrier)
  /-- Strictness with respect to `X.eqDiag` and `Y.eqDiag`. -/
  strict : rel ≤ P.subst _root_.Prod.fst X.eqDiag ⊓ P.subst _root_.Prod.snd Y.eqDiag
  /-- Relational extensionality along `X.rel` and `Y.rel`. -/
  relExt :
    P.subst (fun t : X.carrier × X.carrier × Y.carrier × Y.carrier ↦ (t.1, t.2.1)) X.rel ⊓
        P.subst (fun t : X.carrier × X.carrier × Y.carrier × Y.carrier ↦ (t.2.1, t.2.2.1)) rel ⊓
        P.subst (fun t : X.carrier × X.carrier × Y.carrier × Y.carrier ↦ (t.2.2.1, t.2.2.2)) Y.rel ≤
      P.subst (fun t : X.carrier × X.carrier × Y.carrier × Y.carrier ↦ (t.1, t.2.2.2)) rel
  /-- Single-valuedness up to `Y.rel`. -/
  singleValued :
    P.subst (fun t : X.carrier × Y.carrier × Y.carrier ↦ (t.1, t.2.1)) rel ⊓
        P.subst (fun t : X.carrier × Y.carrier × Y.carrier ↦ (t.1, t.2.2)) rel ≤
      P.subst (fun t : X.carrier × Y.carrier × Y.carrier ↦ (t.2.1, t.2.2)) Y.rel
  /-- Totality on `X.eqDiag`. -/
  total : X.eqDiag ≤ P.ex _root_.Prod.fst rel

namespace FunctionalRel

/-- Left strictness of `F.rel` in an arbitrary context `Γ`. -/
lemma subst_strict_left {X Y : TriposSet P} (F : FunctionalRel X Y) {Γ : Type u}
    (f : Γ → X.carrier) (g : Γ → Y.carrier) :
    P.subst (fun γ ↦ (f γ, g γ)) F.rel ≤ P.subst f X.eqDiag := by
  have h := ((P.subst (fun γ ↦ (f γ, g γ))).monotone F.strict).trans
    ((P.subst _).monotone inf_le_left)
  simpa only [← P.subst_comp, Function.comp_def] using h

/-- Right strictness of `F.rel` in an arbitrary context `Γ`. -/
lemma subst_strict_right {X Y : TriposSet P} (F : FunctionalRel X Y) {Γ : Type u}
    (f : Γ → X.carrier) (g : Γ → Y.carrier) :
    P.subst (fun γ ↦ (f γ, g γ)) F.rel ≤ P.subst g Y.eqDiag := by
  have h := ((P.subst (fun γ ↦ (f γ, g γ))).monotone F.strict).trans
    ((P.subst _).monotone inf_le_right)
  simpa only [← P.subst_comp, Function.comp_def] using h

/-- Left strictness directly in terms of `X.rel` on the diagonal `(f γ, f γ)`. -/
lemma subst_strict_rel_left {X Y : TriposSet P} (F : FunctionalRel X Y) {Γ : Type u}
    (f : Γ → X.carrier) (g : Γ → Y.carrier) :
    P.subst (fun γ ↦ (f γ, g γ)) F.rel ≤ P.subst (fun γ ↦ (f γ, f γ)) X.rel := by
  have heq : P.subst f X.eqDiag = P.subst (fun γ ↦ (f γ, f γ)) X.rel := by
    rw [eqDiag, ← P.subst_comp]
  rw [← heq]
  exact F.subst_strict_left f g

/-- Right strictness directly in terms of `Y.rel` on the diagonal `(g γ, g γ)`. -/
lemma subst_strict_rel_right {X Y : TriposSet P} (F : FunctionalRel X Y) {Γ : Type u}
    (f : Γ → X.carrier) (g : Γ → Y.carrier) :
    P.subst (fun γ ↦ (f γ, g γ)) F.rel ≤ P.subst (fun γ ↦ (g γ, g γ)) Y.rel := by
  have heq : P.subst g Y.eqDiag = P.subst (fun γ ↦ (g γ, g γ)) Y.rel := by
    rw [eqDiag, ← P.subst_comp]
  rw [← heq]
  exact F.subst_strict_right f g

/-- Relational extensionality of `F.rel` in an arbitrary context `Γ`. -/
lemma subst_relExt {X Y : TriposSet P} (F : FunctionalRel X Y) {Γ : Type u}
    (x₁ x₂ : Γ → X.carrier) (y₁ y₂ : Γ → Y.carrier) :
    P.subst (fun γ ↦ (x₁ γ, x₂ γ)) X.rel ⊓
        P.subst (fun γ ↦ (x₂ γ, y₁ γ)) F.rel ⊓
        P.subst (fun γ ↦ (y₁ γ, y₂ γ)) Y.rel ≤
      P.subst (fun γ ↦ (x₁ γ, y₂ γ)) F.rel := by
  let k : Γ → X.carrier × X.carrier × Y.carrier × Y.carrier :=
    fun γ ↦ (x₁ γ, x₂ γ, y₁ γ, y₂ γ)
  simpa only [P.subst_inf, ← P.subst_comp, Function.comp_def] using (P.subst k).monotone F.relExt

/-- Single-valuedness of `F.rel` in an arbitrary context `Γ`. -/
lemma subst_singleValued {X Y : TriposSet P} (F : FunctionalRel X Y) {Γ : Type u}
    (x : Γ → X.carrier) (y₁ y₂ : Γ → Y.carrier) :
    P.subst (fun γ ↦ (x γ, y₁ γ)) F.rel ⊓ P.subst (fun γ ↦ (x γ, y₂ γ)) F.rel ≤
      P.subst (fun γ ↦ (y₁ γ, y₂ γ)) Y.rel := by
  let k : Γ → X.carrier × Y.carrier × Y.carrier := fun γ ↦ (x γ, y₁ γ, y₂ γ)
  simpa only [P.subst_inf, ← P.subst_comp, Function.comp_def] using
    (P.subst k).monotone F.singleValued

/-- Existential elimination of `F.total` in an arbitrary context `Γ`. -/
lemma subst_ex_of_total {X Y : TriposSet P} (F : FunctionalRel X Y) {Γ : Type u}
    (x : Γ → X.carrier) (ψ χ : P.fiber Γ)
    (h : P.subst (fun p : Γ × Y.carrier ↦ (x p.1, p.2)) F.rel ⊓ P.subst _root_.Prod.fst ψ ≤
      P.subst _root_.Prod.fst χ) :
    P.subst x X.eqDiag ⊓ ψ ≤ χ := by
  calc P.subst x X.eqDiag ⊓ ψ
      ≤ P.subst x (P.ex _root_.Prod.fst F.rel) ⊓ ψ :=
        inf_le_inf_right ψ ((P.subst x).monotone F.total)
    _ ≤ χ := by
        refine P.subst_ex_inf_le x _root_.Prod.fst F.rel ψ χ ?_
        let k : {p : Γ × X.carrier × Y.carrier // x p.1 = p.2.1} → Γ × Y.carrier :=
          fun q ↦ (q.val.1, q.val.2.2)
        have hF : P.subst (fun q : {p : Γ × X.carrier × Y.carrier // x p.1 =
            p.2.1} ↦ q.val.2) F.rel =
            P.subst k (P.subst (fun p : Γ × Y.carrier ↦ (x p.1, p.2)) F.rel) := by
          rw [← P.subst_comp]
          have hf : (fun q : {p : Γ × X.carrier × Y.carrier // x p.1 = p.2.1} ↦ q.val.2) =
              (fun p : Γ × Y.carrier ↦ (x p.1, p.2)) ∘ k := by
            funext q; exact Prod.ext q.property.symm rfl
          rw [hf]
        have hψ : P.subst (fun q : {p : Γ × X.carrier × Y.carrier // x p.1 = p.2.1} ↦ q.val.1) ψ =
            P.subst k (P.subst _root_.Prod.fst ψ) := by
          rw [← P.subst_comp]
        have hχ : P.subst (fun q : {p : Γ × X.carrier × Y.carrier // x p.1 = p.2.1} ↦ q.val.1) χ =
            P.subst k (P.subst _root_.Prod.fst χ) := by
          rw [← P.subst_comp]
        rw [hF, hψ, hχ, ← P.subst_inf]
        exact (P.subst k).monotone h

/-- **Antisymmetry of functional relations**: if `F.rel ≤ G.rel` between functional relations
`F, G : FunctionalRel X Y`, then `F = G`. -/
theorem eq_of_le {X Y : TriposSet P} {F G : FunctionalRel X Y} (h : F.rel ≤ G.rel) : F = G := by
  ext
  refine le_antisymm h ?_
  have h1 : G.rel ≤ P.subst _root_.Prod.fst X.eqDiag ⊓ G.rel :=
    le_inf (G.strict.trans inf_le_left) le_rfl
  refine h1.trans (F.subst_ex_of_total _root_.Prod.fst G.rel F.rel ?_)
  have hFG : P.subst (fun p : (X.carrier × Y.carrier) × Y.carrier ↦ (p.1.1, p.2)) F.rel ⊓
      P.subst _root_.Prod.fst G.rel ≤
      P.subst (fun p : (X.carrier × Y.carrier) × Y.carrier ↦ (p.2, p.1.2)) Y.rel := by
    refine (inf_le_inf_right _ ((P.subst _).monotone h)).trans ?_
    exact G.subst_singleValued (fun p : (X.carrier × Y.carrier) × Y.carrier ↦ p.1.1)
      (fun p ↦ p.2) (fun p ↦ p.1.2)
  have hX : P.subst _root_.Prod.fst G.rel ≤
      P.subst (fun p : (X.carrier × Y.carrier) × Y.carrier ↦ (p.1.1, p.1.1)) X.rel := by
    have heq : P.subst (fun p : (X.carrier × Y.carrier) × Y.carrier ↦ (p.1.1, p.1.1)) X.rel =
        P.subst (fun p : (X.carrier × Y.carrier) × Y.carrier ↦ p.1.1) X.eqDiag := by
      rw [eqDiag, ← P.subst_comp]
    have hfst : P.subst (fun p : (X.carrier × Y.carrier) × Y.carrier ↦ p.1.1) X.eqDiag =
        P.subst (fun p : (X.carrier × Y.carrier) × Y.carrier ↦ p.1)
          (P.subst _root_.Prod.fst X.eqDiag) := by
      rw [← P.subst_comp]
    rw [heq, hfst]
    exact (P.subst (fun p : (X.carrier × Y.carrier) × Y.carrier ↦ p.1)).monotone
      (G.strict.trans inf_le_left)
  calc P.subst (fun p : (X.carrier × Y.carrier) × Y.carrier ↦ (p.1.1, p.2)) F.rel ⊓
        P.subst _root_.Prod.fst G.rel
      ≤ (P.subst (fun p : (X.carrier × Y.carrier) × Y.carrier ↦ (p.1.1, p.1.1)) X.rel ⊓
          P.subst (fun p : (X.carrier × Y.carrier) × Y.carrier ↦ (p.1.1, p.2)) F.rel) ⊓
          P.subst (fun p : (X.carrier × Y.carrier) × Y.carrier ↦ (p.2, p.1.2)) Y.rel :=
        le_inf (le_inf (inf_le_right.trans hX) inf_le_left) hFG
    _ ≤ P.subst (fun p : (X.carrier × Y.carrier) × Y.carrier ↦ (p.1.1, p.1.2)) F.rel :=
        F.subst_relExt (fun p : (X.carrier × Y.carrier) × Y.carrier ↦ p.1.1)
          (fun p ↦ p.1.1) (fun p ↦ p.2) (fun p ↦ p.1.2)
    _ = P.subst _root_.Prod.fst F.rel := rfl

/-- Identity functional relation on `X : TriposSet P`. -/
@[expose]
def id (X : TriposSet P) : FunctionalRel X X where
  rel := X.rel
  strict := by
    refine le_inf ?_ ?_
    · rw [← P.subst_id X.rel]
      exact X.subst_rel_le_eqDiag_left _root_.Prod.fst _root_.Prod.snd
    · rw [← P.subst_id X.rel]
      exact X.subst_rel_le_eqDiag_right _root_.Prod.fst _root_.Prod.snd
  relExt :=
    (inf_le_inf_right _ (X.subst_trans_rel _ _ _)).trans (X.subst_trans_rel _ _ _)
  singleValued :=
    (inf_le_inf_right _ (X.subst_swap_rel _ _)).trans (X.subst_trans_rel _ _ _)
  total := by
    rw [eqDiag, ← P.subst_id (P.ex _root_.Prod.fst X.rel)]
    exact P.le_subst_ex_of_witness _root_.id _root_.Prod.fst (fun x ↦ (x, x)) rfl le_rfl

/-- Relational composition `F ; G` of functional relations `F : FunctionalRel X Y` and
`G : FunctionalRel Y Z`. -/
@[expose]
def comp {X Y Z : TriposSet P} (F : FunctionalRel X Y) (G : FunctionalRel Y Z) :
    FunctionalRel X Z where
  rel :=
    P.ex (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.1, t.2.2))
      (P.subst (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.1, t.2.1)) F.rel ⊓
        P.subst (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.2.1, t.2.2)) G.rel)
  strict := by
    rw [P.ex_le_iff, P.subst_inf]
    refine le_inf ?_ ?_
    · have h1 : P.subst (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.1, t.2.2))
          (P.subst _root_.Prod.fst X.eqDiag) =
          P.subst (fun t : X.carrier × Y.carrier × Z.carrier ↦ t.1) X.eqDiag := by
        rw [← P.subst_comp]
      rw [h1]
      exact inf_le_left.trans
        (F.subst_strict_left (fun t : X.carrier × Y.carrier × Z.carrier ↦ t.1) (fun t ↦ t.2.1))
    · have h2 : P.subst (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.1, t.2.2))
          (P.subst _root_.Prod.snd Z.eqDiag) =
          P.subst (fun t : X.carrier × Y.carrier × Z.carrier ↦ t.2.2) Z.eqDiag := by
        rw [← P.subst_comp]
      rw [h2]
      exact inf_le_right.trans
        (G.subst_strict_right (fun t : X.carrier × Y.carrier × Z.carrier ↦ t.2.1) (fun t ↦ t.2.2))
  relExt := by
    let body : P.fiber (X.carrier × Y.carrier × Z.carrier) :=
      P.subst (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.1, t.2.1)) F.rel ⊓
        P.subst (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.2.1, t.2.2)) G.rel
    let π : X.carrier × Y.carrier × Z.carrier → X.carrier × Z.carrier := fun t ↦ (t.1, t.2.2)
    rw [inf_right_comm, inf_comm]
    refine P.subst_ex_inf_le
      (fun t : X.carrier × X.carrier × Z.carrier × Z.carrier ↦ (t.2.1, t.2.2.1))
      π body _ _ ?_
    rw [← P.subst_comp]
    let Q := {p : (X.carrier × X.carrier × Z.carrier × Z.carrier) ×
      (X.carrier × Y.carrier × Z.carrier) // (p.1.2.1, p.1.2.2.1) = (p.2.1, p.2.2.2)}
    refine P.le_subst_ex_of_witness
      (fun q : Q ↦ (q.val.1.1, q.val.1.2.2.2))
      π (fun q : Q ↦ (q.val.1.1, q.val.2.2.1, q.val.1.2.2.2)) rfl ?_
    simp only [body, P.subst_inf, ← P.subst_comp, Function.comp_def]
    refine le_inf ?_ ?_
    · have hf : P.subst (fun q : Q ↦ (q.val.1.2.1, q.val.2.2.1)) F.rel =
          P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.2.1)) F.rel := by
        congr 2; funext q; exact Prod.ext (Prod.ext_iff.mp q.property).1 rfl
      refine le_trans ?_
        (F.subst_relExt (fun q : Q ↦ q.val.1.1) (fun q : Q ↦ q.val.1.2.1)
          (fun q : Q ↦ q.val.2.2.1) (fun q : Q ↦ q.val.2.2.1))
      refine le_inf (le_inf (inf_le_right.trans inf_le_left) ?_) ?_
      · rw [hf]; exact inf_le_left.trans inf_le_left
      · exact (inf_le_left.trans inf_le_left).trans
          (F.subst_strict_rel_right (fun q : Q ↦ q.val.2.1) (fun q : Q ↦ q.val.2.2.1))
    · have hg : P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.1.2.2.1)) G.rel =
          P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.2.2.2)) G.rel := by
        congr 2; funext q; exact Prod.ext rfl (Prod.ext_iff.mp q.property).2
      refine le_trans ?_
        (G.subst_relExt (fun q : Q ↦ q.val.2.2.1) (fun q : Q ↦ q.val.2.2.1)
          (fun q : Q ↦ q.val.1.2.2.1) (fun q : Q ↦ q.val.1.2.2.2))
      refine le_inf (le_inf ?_ ?_) (inf_le_right.trans inf_le_right)
      · exact (inf_le_left.trans inf_le_right).trans
          (G.subst_strict_rel_left (fun q : Q ↦ q.val.2.2.1) (fun q : Q ↦ q.val.2.2.2))
      · rw [hg]; exact inf_le_left.trans inf_le_right
  singleValued := by
    let body : P.fiber (X.carrier × Y.carrier × Z.carrier) :=
      P.subst (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.1, t.2.1)) F.rel ⊓
        P.subst (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.2.1, t.2.2)) G.rel
    let π : X.carrier × Y.carrier × Z.carrier → X.carrier × Z.carrier := fun t ↦ (t.1, t.2.2)
    refine P.subst_ex_inf_le
      (fun t : X.carrier × Z.carrier × Z.carrier ↦ (t.1, t.2.1)) π body _ _ ?_
    rw [inf_comm, ← P.subst_comp]
    refine P.subst_ex_inf_le _ π body _ _ ?_
    simp only [body, P.subst_inf, ← P.subst_comp, Function.comp_def]
    let Q₁ := {p : (X.carrier × Z.carrier × Z.carrier) ×
      (X.carrier × Y.carrier × Z.carrier) // (p.1.1, p.1.2.1) = (p.2.1, p.2.2.2)}
    let Q := {r : Q₁ × (X.carrier × Y.carrier × Z.carrier) //
      (r.1.val.1.1, r.1.val.1.2.2) = (r.2.1, r.2.2.2)}
    have hx : ∀ q : Q, q.val.1.val.2.1 = q.val.2.1 := fun q ↦
      (Prod.ext_iff.mp q.val.1.property).1.symm.trans (Prod.ext_iff.mp q.property).1
    have hf1 : P.subst (fun q : Q ↦ (q.val.2.1, q.val.1.val.2.2.1)) F.rel =
        P.subst (fun q : Q ↦ (q.val.1.val.2.1, q.val.1.val.2.2.1)) F.rel := by
      congr 2; funext q; exact Prod.ext (hx q).symm rfl
    have hY : P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.2.1)) F.rel ⊓
        P.subst (fun q : Q ↦ (q.val.1.val.2.1, q.val.1.val.2.2.1)) F.rel ≤
        P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.1.val.2.2.1)) Y.rel := by
      rw [← hf1]
      exact F.subst_singleValued (fun q : Q ↦ q.val.2.1) (fun q : Q ↦ q.val.2.2.1)
        (fun q : Q ↦ q.val.1.val.2.2.1)
    have hG2 : (P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.2.1)) F.rel ⊓
          P.subst (fun q : Q ↦ (q.val.1.val.2.1, q.val.1.val.2.2.1)) F.rel) ⊓
        P.subst (fun q : Q ↦ (q.val.1.val.2.2.1, q.val.1.val.2.2.2)) G.rel ≤
        P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.1.val.2.2.2)) G.rel := by
      refine le_trans ?_
        (G.subst_relExt (fun q : Q ↦ q.val.2.2.1) (fun q : Q ↦ q.val.1.val.2.2.1)
          (fun q : Q ↦ q.val.1.val.2.2.2) (fun q : Q ↦ q.val.1.val.2.2.2))
      refine le_inf (le_inf (inf_le_left.trans hY) inf_le_right) ?_
      exact inf_le_right.trans
        (G.subst_strict_rel_right (fun q : Q ↦ q.val.1.val.2.2.1) (fun q : Q ↦ q.val.1.val.2.2.2))
    have hZ : P.subst (fun q : Q ↦ (q.val.2.2.2, q.val.1.val.2.2.2)) Z.rel ≤
        P.subst (fun q : Q ↦ (q.val.1.val.1.2.1, q.val.1.val.1.2.2)) Z.rel := by
      have heq : P.subst (fun q : Q ↦ (q.val.2.2.2, q.val.1.val.2.2.2)) Z.rel =
          P.subst (fun q : Q ↦ (q.val.1.val.1.2.2, q.val.1.val.1.2.1)) Z.rel := by
        congr 2; funext q
        exact Prod.ext (Prod.ext_iff.mp q.property).2.symm (Prod.ext_iff.mp q.val.1.property).2.symm
      rw [heq]
      exact Z.subst_swap_rel _ _
    refine le_trans ?_ hZ
    refine le_trans ?_
      (G.subst_singleValued (fun q : Q ↦ q.val.2.2.1) (fun q : Q ↦ q.val.2.2.2)
        (fun q : Q ↦ q.val.1.val.2.2.2))
    refine le_inf (inf_le_left.trans inf_le_right) ?_
    exact (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_right.trans inf_le_right)).trans hG2
  total := by
    let relFG : P.fiber (X.carrier × Z.carrier) :=
      P.ex (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.1, t.2.2))
        (P.subst (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.1, t.2.1)) F.rel ⊓
          P.subst (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.2.1, t.2.2)) G.rel)
    have h1 : X.eqDiag ≤ P.subst _root_.id X.eqDiag ⊓ ⊤ := by
      rw [P.subst_id]; exact le_inf le_rfl le_top
    refine h1.trans (F.subst_ex_of_total _root_.id ⊤ (P.ex _root_.Prod.fst relFG) ?_)
    have h2 : P.subst (fun p : X.carrier × Y.carrier ↦ (p.1, p.2)) F.rel ⊓
        P.subst _root_.Prod.fst (⊤ : P.fiber X.carrier) ≤
        P.subst _root_.Prod.snd Y.eqDiag ⊓
          P.subst (fun p : X.carrier × Y.carrier ↦ (p.1, p.2)) F.rel :=
      le_inf (inf_le_left.trans (F.subst_strict_right _root_.Prod.fst _root_.Prod.snd)) inf_le_left
    refine h2.trans (G.subst_ex_of_total _root_.Prod.snd
      (P.subst (fun p : X.carrier × Y.carrier ↦ (p.1, p.2)) F.rel)
      (P.subst _root_.Prod.fst (P.ex _root_.Prod.fst relFG)) ?_)
    have hrhs : P.subst (fun q : (X.carrier × Y.carrier) × Z.carrier ↦ q.1)
        (P.subst _root_.Prod.fst (P.ex _root_.Prod.fst relFG)) =
        P.subst (fun q : (X.carrier × Y.carrier) × Z.carrier ↦ q.1.1)
          (P.ex _root_.Prod.fst relFG) := by
      rw [← P.subst_comp]
    rw [hrhs]
    refine P.le_subst_ex_of_witness
      (fun q : (X.carrier × Y.carrier) × Z.carrier ↦ q.1.1)
      (fun t : X.carrier × Z.carrier ↦ t.1)
      (fun q ↦ (q.1.1, q.2)) rfl ?_
    rw [← P.subst_comp]
    refine P.le_subst_ex_of_witness
      (fun q : (X.carrier × Y.carrier) × Z.carrier ↦ (q.1.1, q.2))
      (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.1, t.2.2))
      (fun q ↦ (q.1.1, q.1.2, q.2)) rfl ?_
    rw [P.subst_inf, ← P.subst_comp, ← P.subst_comp]
    exact le_inf inf_le_right inf_le_left

/-- Left identity law for functional relation composition. -/
lemma id_comp_eq {X Y : TriposSet P} (F : FunctionalRel X Y) :
    comp (id X) F = F := by
  refine eq_of_le ?_
  dsimp only [comp, id]
  rw [P.ex_le_iff]
  let T := X.carrier × X.carrier × Y.carrier
  refine le_trans ?_
    (F.subst_relExt (fun t : T ↦ t.1) (fun t : T ↦ t.2.1)
      (fun t : T ↦ t.2.2) (fun t : T ↦ t.2.2))
  refine le_inf (le_inf inf_le_left inf_le_right) ?_
  exact inf_le_right.trans (F.subst_strict_rel_right (fun t : T ↦ t.2.1) (fun t : T ↦ t.2.2))

/-- Right identity law for functional relation composition. -/
lemma comp_id_eq {X Y : TriposSet P} (F : FunctionalRel X Y) :
    comp F (id Y) = F := by
  refine eq_of_le ?_
  dsimp only [comp, id]
  rw [P.ex_le_iff]
  let T := X.carrier × Y.carrier × Y.carrier
  refine le_trans ?_
    (F.subst_relExt (fun t : T ↦ t.1) (fun t : T ↦ t.1)
      (fun t : T ↦ t.2.1) (fun t : T ↦ t.2.2))
  refine le_inf (le_inf ?_ inf_le_left) inf_le_right
  exact inf_le_left.trans (F.subst_strict_rel_left (fun t : T ↦ t.1) (fun t : T ↦ t.2.1))

/-- Associativity law for functional relation composition. -/
lemma comp_assoc_eq {X Y Z W : TriposSet P}
    (F : FunctionalRel X Y) (G : FunctionalRel Y Z) (H : FunctionalRel Z W) :
    comp (comp F G) H = comp F (comp G H) := by
  refine eq_of_le ?_
  dsimp only [comp]
  rw [P.ex_le_iff]
  let bodyFG : P.fiber (X.carrier × Y.carrier × Z.carrier) :=
    P.subst (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.1, t.2.1)) F.rel ⊓
      P.subst (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.2.1, t.2.2)) G.rel
  refine P.subst_ex_inf_le (fun t : X.carrier × Z.carrier × W.carrier ↦ (t.1, t.2.1))
    (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.1, t.2.2)) bodyFG _ _ ?_
  conv_rhs => rw [← P.subst_comp]
  let Q := {p : (X.carrier × Z.carrier × W.carrier) ×
    (X.carrier × Y.carrier × Z.carrier) // (p.1.1, p.1.2.1) = (p.2.1, p.2.2.2)}
  refine P.le_subst_ex_of_witness
    (fun q : Q ↦ (q.val.1.1, q.val.1.2.2))
    (fun t : X.carrier × Y.carrier × W.carrier ↦ (t.1, t.2.2))
    (fun q : Q ↦ (q.val.1.1, q.val.2.2.1, q.val.1.2.2)) rfl ?_
  simp only [bodyFG, P.subst_inf, ← P.subst_comp, Function.comp_def]
  have hF : P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.2.1)) F.rel =
      P.subst (fun q : Q ↦ (q.val.1.1, q.val.2.2.1)) F.rel := by
    congr 2; funext q; exact Prod.ext (Prod.ext_iff.mp q.property).1.symm rfl
  refine le_inf (hF ▸ (inf_le_left.trans inf_le_left)) ?_
  refine P.le_subst_ex_of_witness
    (fun q : Q ↦ (q.val.2.2.1, q.val.1.2.2))
    (fun t : Y.carrier × Z.carrier × W.carrier ↦ (t.1, t.2.2))
    (fun q : Q ↦ (q.val.2.2.1, q.val.1.2.1, q.val.1.2.2)) rfl ?_
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
  have hG : P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.1.2.1)) G.rel =
      P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.2.2.2)) G.rel := by
    congr 2; funext q; exact Prod.ext rfl (Prod.ext_iff.mp q.property).2
  rw [hG]
  exact le_inf (inf_le_left.trans inf_le_right) inf_le_right

end FunctionalRel

/-- Setoid of mutually entailing functional relations `X ⟶ Y` (which collapses to strict equality
by `FunctionalRel.eq_of_le`). -/
@[expose]
def functionalRelSetoid (X Y : TriposSet P) : Setoid (FunctionalRel X Y) where
  r F G := F.rel ≤ G.rel ∧ G.rel ≤ F.rel
  iseqv :=
    { refl _ := ⟨le_rfl, le_rfl⟩
      symm h := ⟨h.2, h.1⟩
      trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩ }

/-- Quotient hom-type `_root_.Quotient (functionalRelSetoid X Y)` in `TriposSet P`. -/
abbrev Hom (X Y : TriposSet P) : Type w :=
  _root_.Quotient (functionalRelSetoid X Y)

/-- Any two equivalent functional relations in `functionalRelSetoid X Y` are equal. -/
lemma functionalRelSetoid_rel_eq {X Y : TriposSet P} {F G : FunctionalRel X Y}
    (h : (functionalRelSetoid X Y).r F G) : F = G :=
  FunctionalRel.eq_of_le h.1

/-- Category structure on `TriposSet P` with `Hom X Y = _root_.Quotient (functionalRelSetoid X Y)`.
-/
instance instCategory : Category.{w} (TriposSet P) where
  Hom X Y := Hom X Y
  id X := _root_.Quotient.mk _ (FunctionalRel.id X)
  comp := _root_.Quotient.lift₂ (fun F G ↦ _root_.Quotient.mk _ (FunctionalRel.comp F G))
    (fun _ _ _ _ h₁ h₂ ↦ by
      rw [functionalRelSetoid_rel_eq h₁, functionalRelSetoid_rel_eq h₂])
  id_comp := _root_.Quotient.ind fun F ↦
    congrArg (_root_.Quotient.mk _) (FunctionalRel.id_comp_eq F)
  comp_id := _root_.Quotient.ind fun F ↦
    congrArg (_root_.Quotient.mk _) (FunctionalRel.comp_id_eq F)
  assoc := _root_.Quotient.ind fun F ↦ _root_.Quotient.ind fun G ↦ _root_.Quotient.ind fun H ↦
    congrArg (_root_.Quotient.mk _) (FunctionalRel.comp_assoc_eq F G H)

/-- Terminal object `1 = (PUnit, ⊤)` in `TriposSet P`. -/
@[expose, reducible]
def terminalObj (P : SetTripos.{w, u}) : TriposSet P where
  carrier := PUnit.{u + 1}
  rel := ⊤
  symm := by rw [P.subst_top]
  trans := by rw [P.subst_top]; exact le_top

/-- Canonical functional relation `X ⟶ terminalObj P`. -/
@[expose]
def terminalFrom (X : TriposSet P) : FunctionalRel X (terminalObj P) where
  rel := P.subst _root_.Prod.fst X.eqDiag
  strict := by
    refine le_inf le_rfl ?_
    dsimp [eqDiag, terminalObj]
    rw [P.subst_top, P.subst_top]
    exact le_top (a := P.subst _root_.Prod.fst X.eqDiag)
  relExt := by
    conv_rhs => rw [← P.subst_comp]
    let T := X.carrier × X.carrier × (terminalObj P).carrier × (terminalObj P).carrier
    exact (inf_le_left.trans inf_le_left).trans
      (X.subst_rel_le_eqDiag_left (fun t : T ↦ t.1) (fun t : T ↦ t.2.1))
  singleValued := by rw [P.subst_top]; exact le_top
  total := by
    rw [← P.subst_id (P.ex _root_.Prod.fst (P.subst _root_.Prod.fst X.eqDiag))]
    exact P.le_subst_ex_of_witness _root_.id _root_.Prod.fst (fun x ↦ (x, PUnit.unit)) rfl
      (by rw [← P.subst_comp, P.subst_id])

/-- `terminalObj P` is terminal in `TriposSet P`. -/
@[expose]
def isTerminalTerminalObj (P : SetTripos.{w, u}) : IsTerminal (terminalObj P) :=
  IsTerminal.ofUnique (h := fun X ↦
    { default := _root_.Quotient.mk _ (terminalFrom X)
      uniq := _root_.Quotient.ind fun F ↦ congrArg (_root_.Quotient.mk _)
        (FunctionalRel.eq_of_le (by dsimp [terminalFrom]; exact F.strict.trans inf_le_left)) })

instance instHasTerminal : HasTerminal (TriposSet P) :=
  (isTerminalTerminalObj P).hasTerminal

/-- Binary product `(X × Y, ~_X ⊓ ~_Y)` in `TriposSet P`. -/
@[expose, reducible]
def prodObj (X Y : TriposSet P) : TriposSet P where
  carrier := X.carrier × Y.carrier
  rel :=
    P.subst (fun p : (X.carrier × Y.carrier) × (X.carrier × Y.carrier) ↦ (p.1.1, p.2.1)) X.rel ⊓
      P.subst (fun p : (X.carrier × Y.carrier) × (X.carrier × Y.carrier) ↦ (p.1.2, p.2.2)) Y.rel
  symm := by
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    exact le_inf (inf_le_left.trans (X.subst_swap_rel _ _))
      (inf_le_right.trans (Y.subst_swap_rel _ _))
  trans := by
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    let T := (X.carrier × Y.carrier) × (X.carrier × Y.carrier) × (X.carrier × Y.carrier)
    refine le_inf ?_ ?_
    · exact (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans
        (X.subst_trans_rel (fun t : T ↦ t.1.1) (fun t : T ↦ t.2.1.1) (fun t : T ↦ t.2.2.1))
    · exact (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)).trans
        (Y.subst_trans_rel (fun t : T ↦ t.1.2) (fun t : T ↦ t.2.1.2) (fun t : T ↦ t.2.2.2))

/-- First projection functional relation `prodObj X Y ⟶ X`. -/
@[expose]
def prodFst (X Y : TriposSet P) : FunctionalRel (prodObj X Y) X where
  rel :=
    P.subst (fun p : (prodObj X Y).carrier × X.carrier ↦ (p.1.1, p.2)) X.rel ⊓
      P.subst (fun p : (prodObj X Y).carrier × X.carrier ↦ p.1.2) Y.eqDiag
  strict := by
    have hEq : (prodObj X Y).eqDiag =
        P.subst (fun q : X.carrier × Y.carrier ↦ q.1) X.eqDiag ⊓
          P.subst (fun q : X.carrier × Y.carrier ↦ q.2) Y.eqDiag := by
      dsimp [eqDiag, prodObj]
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    rw [hEq]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    refine le_inf (le_inf ?_ inf_le_right) ?_
    · exact inf_le_left.trans (X.subst_rel_le_eqDiag_left _ _)
    · exact inf_le_left.trans (X.subst_rel_le_eqDiag_right _ _)
  relExt := by
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    let T := (prodObj X Y).carrier × (prodObj X Y).carrier × X.carrier × X.carrier
    refine le_inf ?_ ?_
    · refine le_trans ?_
        (X.subst_trans_rel (fun t : T ↦ t.1.1) (fun t : T ↦ t.2.2.1) (fun t : T ↦ t.2.2.2))
      refine le_inf ?_ inf_le_right
      exact (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
        (inf_le_left.trans (inf_le_right.trans inf_le_left))).trans
        (X.subst_trans_rel (fun t : T ↦ t.1.1) (fun t : T ↦ t.2.1.1) (fun t : T ↦ t.2.2.1))
    · exact (inf_le_left.trans (inf_le_left.trans inf_le_right)).trans
        (Y.subst_rel_le_eqDiag_left (fun t : T ↦ t.1.2) (fun t : T ↦ t.2.1.2))
  singleValued := by
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    let T := (prodObj X Y).carrier × X.carrier × X.carrier
    exact (le_inf ((inf_le_left.trans inf_le_left).trans
      (X.subst_swap_rel (fun t : T ↦ t.1.1) (fun t : T ↦ t.2.1)))
      (inf_le_right.trans inf_le_left)).trans
      (X.subst_trans_rel (fun t : T ↦ t.2.1) (fun t : T ↦ t.1.1) (fun t : T ↦ t.2.2))
  total := by
    dsimp [eqDiag, prodObj]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    rw [← P.subst_id (P.ex _root_.Prod.fst _)]
    exact P.le_subst_ex_of_witness _root_.id _root_.Prod.fst
      (fun p : X.carrier × Y.carrier ↦ (p, p.1)) rfl
      (by simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]; exact le_rfl)

/-- Second projection functional relation `prodObj X Y ⟶ Y`. -/
@[expose]
def prodSnd (X Y : TriposSet P) : FunctionalRel (prodObj X Y) Y where
  rel :=
    P.subst (fun p : (prodObj X Y).carrier × Y.carrier ↦ p.1.1) X.eqDiag ⊓
      P.subst (fun p : (prodObj X Y).carrier × Y.carrier ↦ (p.1.2, p.2)) Y.rel
  strict := by
    have hEq : (prodObj X Y).eqDiag =
        P.subst (fun q : X.carrier × Y.carrier ↦ q.1) X.eqDiag ⊓
          P.subst (fun q : X.carrier × Y.carrier ↦ q.2) Y.eqDiag := by
      dsimp [eqDiag, prodObj]
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    rw [hEq]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    refine le_inf (le_inf inf_le_left ?_) ?_
    · exact inf_le_right.trans (Y.subst_rel_le_eqDiag_left _ _)
    · exact inf_le_right.trans (Y.subst_rel_le_eqDiag_right _ _)
  relExt := by
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    let T := (prodObj X Y).carrier × (prodObj X Y).carrier × Y.carrier × Y.carrier
    refine le_inf ?_ ?_
    · exact (inf_le_left.trans (inf_le_left.trans inf_le_left)).trans
        (X.subst_rel_le_eqDiag_left (fun t : T ↦ t.1.1) (fun t : T ↦ t.2.1.1))
    · refine le_trans ?_
        (Y.subst_trans_rel (fun t : T ↦ t.1.2) (fun t : T ↦ t.2.2.1) (fun t : T ↦ t.2.2.2))
      refine le_inf ?_ inf_le_right
      exact (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
        (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans
        (Y.subst_trans_rel (fun t : T ↦ t.1.2) (fun t : T ↦ t.2.1.2) (fun t : T ↦ t.2.2.1))
  singleValued := by
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    let T := (prodObj X Y).carrier × Y.carrier × Y.carrier
    exact (le_inf ((inf_le_left.trans inf_le_right).trans
      (Y.subst_swap_rel (fun t : T ↦ t.1.2) (fun t : T ↦ t.2.1)))
      (inf_le_right.trans inf_le_right)).trans
      (Y.subst_trans_rel (fun t : T ↦ t.2.1) (fun t : T ↦ t.1.2) (fun t : T ↦ t.2.2))
  total := by
    dsimp [eqDiag, prodObj]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    rw [← P.subst_id (P.ex _root_.Prod.fst _)]
    exact P.le_subst_ex_of_witness _root_.id _root_.Prod.fst
      (fun p : X.carrier × Y.carrier ↦ (p, p.2)) rfl
      (by simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]; exact le_rfl)

/-- Pairing functional relation `Z ⟶ prodObj X Y`. -/
@[expose]
def prodLift {Z X Y : TriposSet P} (F : FunctionalRel Z X) (G : FunctionalRel Z Y) :
    FunctionalRel Z (prodObj X Y) where
  rel :=
    P.subst (fun p : Z.carrier × (prodObj X Y).carrier ↦ (p.1, p.2.1)) F.rel ⊓
      P.subst (fun p : Z.carrier × (prodObj X Y).carrier ↦ (p.1, p.2.2)) G.rel
  strict := by
    have hEq : (prodObj X Y).eqDiag =
        P.subst (fun q : X.carrier × Y.carrier ↦ q.1) X.eqDiag ⊓
          P.subst (fun q : X.carrier × Y.carrier ↦ q.2) Y.eqDiag := by
      dsimp [eqDiag, prodObj]
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    rw [hEq]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    exact le_inf (inf_le_left.trans (F.subst_strict_left _ _))
      (le_inf (inf_le_left.trans (F.subst_strict_right _ _))
        (inf_le_right.trans (G.subst_strict_right _ _)))
  relExt := by
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    let T := Z.carrier × Z.carrier × (prodObj X Y).carrier × (prodObj X Y).carrier
    refine le_inf ?_ ?_
    · exact (le_inf (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_left.trans (inf_le_right.trans inf_le_left)))
        (inf_le_right.trans inf_le_left)).trans
        (F.subst_relExt (fun t : T ↦ t.1) (fun t : T ↦ t.2.1)
          (fun t : T ↦ t.2.2.1.1) (fun t : T ↦ t.2.2.2.1))
    · exact (le_inf (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_left.trans (inf_le_right.trans inf_le_right)))
        (inf_le_right.trans inf_le_right)).trans
        (G.subst_relExt (fun t : T ↦ t.1) (fun t : T ↦ t.2.1)
          (fun t : T ↦ t.2.2.1.2) (fun t : T ↦ t.2.2.2.2))
  singleValued := by
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    let T := Z.carrier × (prodObj X Y).carrier × (prodObj X Y).carrier
    refine le_inf ?_ ?_
    · exact (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans
        (F.subst_singleValued (fun t : T ↦ t.1) (fun t : T ↦ t.2.1.1) (fun t : T ↦ t.2.2.1))
    · exact (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)).trans
        (G.subst_singleValued (fun t : T ↦ t.1) (fun t : T ↦ t.2.1.2) (fun t : T ↦ t.2.2.2))
  total := by
    have h1 : Z.eqDiag ≤ P.subst _root_.id Z.eqDiag ⊓ ⊤ := by
      rw [P.subst_id]; exact le_inf le_rfl le_top
    refine h1.trans (F.subst_ex_of_total _root_.id ⊤ (P.ex _root_.Prod.fst _) ?_)
    have h2 : P.subst (fun p : Z.carrier × X.carrier ↦ (p.1, p.2)) F.rel ⊓
        P.subst _root_.Prod.fst (⊤ : P.fiber Z.carrier) ≤
        P.subst _root_.Prod.fst Z.eqDiag ⊓
          P.subst (fun p : Z.carrier × X.carrier ↦ (p.1, p.2)) F.rel :=
      le_inf (inf_le_left.trans (F.subst_strict_left _root_.Prod.fst _root_.Prod.snd)) inf_le_left
    refine h2.trans (G.subst_ex_of_total _root_.Prod.fst
      (P.subst (fun p : Z.carrier × X.carrier ↦ (p.1, p.2)) F.rel)
      (P.subst _root_.Prod.fst (P.ex _root_.Prod.fst _)) ?_)
    conv_rhs => rw [← P.subst_comp]
    refine P.le_subst_ex_of_witness
      (fun q : (Z.carrier × X.carrier) × Y.carrier ↦ q.1.1)
      (fun p : Z.carrier × (prodObj X Y).carrier ↦ p.1)
      (fun q : (Z.carrier × X.carrier) × Y.carrier ↦ (q.1.1, (q.1.2, q.2))) rfl ?_
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    exact le_inf inf_le_right inf_le_left

lemma prodLift_fst_eq {Z X Y : TriposSet P}
    (F : FunctionalRel Z X) (G : FunctionalRel Z Y) :
    FunctionalRel.comp (prodLift F G) (prodFst X Y) = F := by
  refine FunctionalRel.eq_of_le ?_
  dsimp only [FunctionalRel.comp, prodLift, prodFst]
  rw [P.ex_le_iff]
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
  let T := Z.carrier × (X.carrier × Y.carrier) × X.carrier
  refine le_trans ?_
    (F.subst_relExt (fun t : T ↦ t.1) (fun t : T ↦ t.1)
      (fun t : T ↦ t.2.1.1) (fun t : T ↦ t.2.2))
  refine le_inf (le_inf ?_ (inf_le_left.trans inf_le_left)) (inf_le_right.trans inf_le_left)
  exact (inf_le_left.trans inf_le_left).trans
    (F.subst_strict_rel_left (fun t : T ↦ t.1) (fun t : T ↦ t.2.1.1))

lemma prodLift_snd_eq {Z X Y : TriposSet P}
    (F : FunctionalRel Z X) (G : FunctionalRel Z Y) :
    FunctionalRel.comp (prodLift F G) (prodSnd X Y) = G := by
  refine FunctionalRel.eq_of_le ?_
  dsimp only [FunctionalRel.comp, prodLift, prodSnd]
  rw [P.ex_le_iff]
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
  let T := Z.carrier × (X.carrier × Y.carrier) × Y.carrier
  refine le_trans ?_
    (G.subst_relExt (fun t : T ↦ t.1) (fun t : T ↦ t.1)
      (fun t : T ↦ t.2.1.2) (fun t : T ↦ t.2.2))
  refine le_inf (le_inf ?_ (inf_le_left.trans inf_le_right)) (inf_le_right.trans inf_le_right)
  exact (inf_le_left.trans inf_le_right).trans
    (G.subst_strict_rel_left (fun t : T ↦ t.1) (fun t : T ↦ t.2.1.2))

lemma eq_prodLift_of_comp {Z X Y : TriposSet P} (H : FunctionalRel Z (prodObj X Y)) :
    H = prodLift (FunctionalRel.comp H (prodFst X Y)) (FunctionalRel.comp H (prodSnd X Y)) := by
  refine FunctionalRel.eq_of_le ?_
  dsimp only [prodLift, FunctionalRel.comp, prodFst, prodSnd]
  have hs := H.strict
  rw [show (prodObj X Y).eqDiag =
      P.subst (fun q : X.carrier × Y.carrier ↦ q.1) X.eqDiag ⊓
        P.subst (fun q : X.carrier × Y.carrier ↦ q.2) Y.eqDiag by
    dsimp [eqDiag, prodObj]; simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]] at hs
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def] at hs
  refine le_inf ?_ ?_
  · refine P.le_subst_ex_of_witness
      (fun p : Z.carrier × (prodObj X Y).carrier ↦ (p.1, p.2.1))
      (fun t : Z.carrier × (prodObj X Y).carrier × X.carrier ↦ (t.1, t.2.2))
      (fun p : Z.carrier × (prodObj X Y).carrier ↦ (p.1, p.2, p.2.1)) rfl ?_
    have hr := hs.trans inf_le_right
    dsimp [eqDiag] at hr ⊢
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def] at hr ⊢
    exact le_inf (by rw [P.subst_id]) hr
  · refine P.le_subst_ex_of_witness
      (fun p : Z.carrier × (prodObj X Y).carrier ↦ (p.1, p.2.2))
      (fun t : Z.carrier × (prodObj X Y).carrier × Y.carrier ↦ (t.1, t.2.2))
      (fun p : Z.carrier × (prodObj X Y).carrier ↦ (p.1, p.2, p.2.2)) rfl ?_
    have hr := hs.trans inf_le_right
    dsimp [eqDiag] at hr ⊢
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def] at hr ⊢
    exact le_inf (by rw [P.subst_id]) hr

/-- `prodObj X Y` with `prodFst X Y` and `prodSnd X Y` is a binary product in `TriposSet P`. -/
@[expose]
def isLimitProdObj (X Y : TriposSet P) :
    IsLimit (BinaryFan.mk (P := prodObj X Y) (X := X) (Y := Y)
      (_root_.Quotient.mk (functionalRelSetoid (prodObj X Y) X) (prodFst X Y))
      (_root_.Quotient.mk (functionalRelSetoid (prodObj X Y) Y) (prodSnd X Y))) :=
  BinaryFan.isLimitMk
    (fun s ↦ _root_.Quotient.lift₂ (fun F G ↦ _root_.Quotient.mk _ (prodLift F G))
      (fun _ _ _ _ h₁ h₂ ↦ by rw [functionalRelSetoid_rel_eq h₁, functionalRelSetoid_rel_eq h₂])
      s.fst s.snd)
    (fun s ↦ _root_.Quotient.inductionOn₂ s.fst s.snd fun F G ↦
      congrArg (_root_.Quotient.mk _) (prodLift_fst_eq F G))
    (fun s ↦ _root_.Quotient.inductionOn₂ s.fst s.snd fun F G ↦
      congrArg (_root_.Quotient.mk _) (prodLift_snd_eq F G))
    (fun s m ↦ _root_.Quotient.inductionOn₃ s.fst s.snd m fun F G H h₁ h₂ ↦ by
      rw [eq_prodLift_of_comp H,
        functionalRelSetoid_rel_eq (_root_.Quotient.exact h₁),
        functionalRelSetoid_rel_eq (_root_.Quotient.exact h₂)]
      rfl)

instance instHasBinaryProducts : HasBinaryProducts (TriposSet P) where
  has_limit F := by
    have : HasLimit (pair (F.obj ⟨.left⟩) (F.obj ⟨.right⟩)) :=
      HasLimit.mk ⟨_, isLimitProdObj (F.obj ⟨.left⟩) (F.obj ⟨.right⟩)⟩
    exact hasLimit_of_iso (diagramIsoPair F).symm

lemma eqDiag_def (X : TriposSet P) : X.eqDiag = P.subst (fun x ↦ (x, x)) X.rel := rfl

@[simp] lemma FunctionalRel.id_rel (X : TriposSet P) : (FunctionalRel.id X).rel = X.rel := rfl

@[simp] lemma FunctionalRel.comp_rel {X Y Z : TriposSet P}
    (F : FunctionalRel X Y) (G : FunctionalRel Y Z) :
    (FunctionalRel.comp F G).rel =
      P.ex (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.1, t.2.2))
        (P.subst (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.1, t.2.1)) F.rel ⊓
          P.subst (fun t : X.carrier × Y.carrier × Z.carrier ↦ (t.2.1, t.2.2)) G.rel) := rfl

lemma terminalObj_carrier (P : SetTripos.{w, u}) : (terminalObj P).carrier = PUnit.{u + 1} := rfl

lemma terminalObj_rel (P : SetTripos.{w, u}) : (terminalObj P).rel = ⊤ := rfl

lemma terminalObj_eqDiag (P : SetTripos.{w, u}) : (terminalObj P).eqDiag = ⊤ := by
  rw [eqDiag_def, terminalObj_rel, P.subst_top]

@[simp] lemma terminalFrom_rel (X : TriposSet P) :
    (terminalFrom X).rel = P.subst _root_.Prod.fst X.eqDiag := rfl

lemma prodObj_carrier (X Y : TriposSet P) : (prodObj X Y).carrier = (X.carrier × Y.carrier) := rfl

lemma prodObj_rel (X Y : TriposSet P) :
    (prodObj X Y).rel =
      P.subst (fun p : (X.carrier × Y.carrier) × (X.carrier × Y.carrier) ↦ (p.1.1, p.2.1)) X.rel ⊓
        P.subst (fun p : (X.carrier × Y.carrier) × (X.carrier × Y.carrier) ↦ (p.1.2, p.2.2))
          Y.rel :=
  rfl

lemma prodObj_eqDiag (X Y : TriposSet P) :
    (prodObj X Y).eqDiag =
      P.subst (fun q : X.carrier × Y.carrier ↦ q.1) X.eqDiag ⊓
        P.subst (fun q : X.carrier × Y.carrier ↦ q.2) Y.eqDiag := by
  dsimp [eqDiag, prodObj]
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]

@[simp] lemma prodFst_rel (X Y : TriposSet P) :
    (prodFst X Y).rel =
      P.subst (fun p : (prodObj X Y).carrier × X.carrier ↦ (p.1.1, p.2)) X.rel ⊓
        P.subst (fun p : (prodObj X Y).carrier × X.carrier ↦ p.1.2) Y.eqDiag := rfl

@[simp] lemma prodSnd_rel (X Y : TriposSet P) :
    (prodSnd X Y).rel =
      P.subst (fun p : (prodObj X Y).carrier × Y.carrier ↦ p.1.1) X.eqDiag ⊓
        P.subst (fun p : (prodObj X Y).carrier × Y.carrier ↦ (p.1.2, p.2)) Y.rel := rfl

@[simp] lemma prodLift_rel {Z X Y : TriposSet P}
    (F : FunctionalRel Z X) (G : FunctionalRel Z Y) :
    (prodLift F G).rel =
      P.subst (fun p : Z.carrier × (prodObj X Y).carrier ↦ (p.1, p.2.1)) F.rel ⊓
        P.subst (fun p : Z.carrier × (prodObj X Y).carrier ↦ (p.1, p.2.2)) G.rel := rfl

end TriposSet

/-- Transport a `TriposSet P` along a tripos isomorphism `e : TriposIso P.toHyperdoctrine
Q.toHyperdoctrine`. -/
@[expose]
def TriposIso.mapTriposSet {P : SetTripos.{w, u}} {Q : SetTripos.{w', u}}
    (e : TriposIso P.toHyperdoctrine Q.toHyperdoctrine) (X : TriposSet P) : TriposSet Q where
  carrier := X.carrier
  rel := e.fiberIso (X.carrier × X.carrier) X.rel
  symm := by
    rw [← e.reindex_natural (TypeCat.ofHom _root_.Prod.swap) X.rel]
    exact (e.fiberIso _).monotone X.symm
  trans := by
    have h1 := e.reindex_natural
      (TypeCat.ofHom (fun t : X.carrier × X.carrier × X.carrier ↦ (t.1, t.2.1))) X.rel
    have h2 := e.reindex_natural
      (TypeCat.ofHom (fun t : X.carrier × X.carrier × X.carrier ↦ (t.2.1, t.2.2))) X.rel
    have h3 := e.reindex_natural
      (TypeCat.ofHom (fun t : X.carrier × X.carrier × X.carrier ↦ (t.1, t.2.2))) X.rel
    change Q.subst _ (e.fiberIso _ X.rel) ⊓ Q.subst _ (e.fiberIso _ X.rel) ≤
      Q.subst _ (e.fiberIso _ X.rel)
    rw [← h1, ← h2, ← h3, ← OrderIso.map_inf]
    exact (e.fiberIso _).monotone X.trans

@[simp] lemma TriposIso.mapTriposSet_carrier {P : SetTripos.{w, u}} {Q : SetTripos.{w', u}}
    (e : TriposIso P.toHyperdoctrine Q.toHyperdoctrine) (X : TriposSet P) :
    (e.mapTriposSet X).carrier = X.carrier := rfl

@[simp] lemma TriposIso.mapTriposSet_rel {P : SetTripos.{w, u}} {Q : SetTripos.{w', u}}
    (e : TriposIso P.toHyperdoctrine Q.toHyperdoctrine) (X : TriposSet P) :
    (e.mapTriposSet X).rel = e.fiberIso (X.carrier × X.carrier) X.rel := rfl

end TriposSetCategory

end CategoryTheory
