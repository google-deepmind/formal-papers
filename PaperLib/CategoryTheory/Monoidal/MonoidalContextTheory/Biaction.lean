module

public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
public import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Monoidal Biactions and Enveloping Product Actions

Given monoidal categories `M` and `N` acting on the left and on the right, respectively, on a
category `C`, a *monoidal biaction* (`PaperLib.CategoryTheory.MonoidalCategory.MonoidalBiaction`)
equips the two actions with a natural interchange isomorphism
`χ_ m x n : (m ⊙ₗ x) ⊙ᵣ n ≅ m ⊙ₗ (x ⊙ᵣ n)` satisfying left and right unit and associativity
coherence axioms compatible with `λₗ`, `ρᵣ`, `αₗ`, and `αᵣ`.

We establish:
- Single-variable and inverse naturality, unitality, and pentagon coherence laws for
  `MonoidalBiaction.interchangeIso`.
- The canonical self-biaction `selfBiaction` on any monoidal category `C` via `α_ X Y Z`, the
  opposite biaction `oppositeBiaction` on `(Mᵒᵖ, Nᵒᵖ, Cᵒᵖ)`, and examples and obstructions for
  discrete monoidal categories of non-abelian groups (illustrated on `Equiv.Perm (Fin 3)`).
- Strong action-linearity (`actionRightLeftLinear` and `actionLeftRightLinear`) turning each
  right-action endofunctor `- ⊙ᵣ n` into a strongly `M`-left-linear functor and each left-action
  endofunctor `m ⊙ₗ -` into a strongly `N`-right-linear functor.
- The enveloping product left action `envelopeLeftAction` of `M × Nᴹᵒᵖ` on `C` given on objects by
  `(m, mop n) ⊙ₗ x = (m ⊙ₗ x) ⊙ᵣ n`, together with its specialization `twoSidedSelfAction` on
  `C × Cᴹᵒᵖ` acting two-sidedly on `C` via `(L, mop R) ⊙ₗ X = (L ⊗ X) ⊗ R`.

## Main declarations

All public declarations live in `PaperLib.CategoryTheory.MonoidalCategory`:

- `PaperLib.CategoryTheory.MonoidalCategory.MonoidalBiaction`: coherent interchange isomorphism
  between a left `M`-action and a right `N`-action on `C`.
- `PaperLib.CategoryTheory.MonoidalCategory.selfBiaction`,
  `PaperLib.CategoryTheory.MonoidalCategory.selfBiaction_interchangeIso_def`,
  `PaperLib.CategoryTheory.MonoidalCategory.oppositeBiaction`: canonical tensor self-biaction on
  `C` and opposite biaction on `(Mᵒᵖ, Nᵒᵖ, Cᵒᵖ)`.
- `PaperLib.CategoryTheory.MonoidalCategory.invLeftMulRightAction`,
  `PaperLib.CategoryTheory.MonoidalCategory.invLeftMulRightAction_actionUnitIso_def`,
  `PaperLib.CategoryTheory.MonoidalCategory.invLeftMulRightAction_actionAssocIso_def`,
  `MonoidalCategory.not_nonempty_monoidalBiaction_discrete_perm_fin_three_mop`,
  `MonoidalCategory.not_nonempty_monoidalBiaction_discrete_perm_fin_three_invLeftMul`:
  inverse-left-multiplication right action on `Discrete G` and obstructions to monoidal biactions
  on `Discrete (Equiv.Perm (Fin 3))`.
- `PaperLib.CategoryTheory.MonoidalCategory.actionRightLeftLinear`,
  `PaperLib.CategoryTheory.MonoidalCategory.actionLeftRightLinear`: strong `M`-left-linearity of
  `- ⊙ᵣ n` and strong `N`-right-linearity of `m ⊙ₗ -`.
- `PaperLib.CategoryTheory.MonoidalCategory.envelopeLeftAction`,
  `PaperLib.CategoryTheory.MonoidalCategory.twoSidedSelfAction`: enveloping `M × Nᴹᵒᵖ` left action
  on `C` and canonical two-sided `C × Cᴹᵒᵖ` self-action on `C`.

## References

- Craig Pastro and Ross Street, *Doubles for monoidal categories*, Theory and Applications of
  Categories **21** (2008), 61–75, doi:10.70930/tac/87sl7nfs.
- Mitchell Riley, *Categories of Optics*, 2018, doi:10.48550/arxiv.1809.00738.
- Pavel Etingof, Shlomo Gelaki, Dmitri Nikshych, and Victor Ostrik, *Tensor Categories*,
  Mathematical Surveys and Monographs **205**, American Mathematical Society, 2015,
  doi:10.1090/surv/205.
- Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics
  **5**, Springer, 1971, doi:10.1007/978-1-4612-9839-7.
* Bojana Femić, Sebastian Halbig, *Categorical centers and Yetter--Drinfel`d-modules as
  2-categorical (bi)lax structures*, arXiv:2306.05337 (2023) (source licensed under CC BY 4.0).
-/

public section

section

open _root_.CategoryTheory
open _root_.CategoryTheory.MonoidalCategory
open scoped _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction
  _root_.CategoryTheory.MonoidalCategory.MonoidalRightAction

namespace PaperLib.CategoryTheory.MonoidalCategory

/-- A `MonoidalBiaction M N C` equips a left action of a monoidal category `M` on `C` and a right
action of a monoidal category `N` on `C` with a natural interchange isomorphism
`(m ⊙ₗ x) ⊙ᵣ n ≅ m ⊙ₗ (x ⊙ᵣ n)` satisfying unitality and associativity coherence with `λₗ`, `ρᵣ`,
`αₗ`, and `αᵣ`. -/
class MonoidalBiaction (M N C : Type*) [Category* M] [MonoidalCategory M]
    [Category* N] [MonoidalCategory N] [Category* C]
    [MonoidalLeftAction M C] [MonoidalRightAction N C] where
  /-- The interchange isomorphism `(m ⊙ₗ x) ⊙ᵣ n ≅ m ⊙ₗ (x ⊙ᵣ n)`. -/
  interchangeIso (m : M) (x : C) (n : N) : (m ⊙ₗ x) ⊙ᵣ n ≅ m ⊙ₗ (x ⊙ᵣ n)
  /-- Naturality of the forward interchange morphism in all three variables. -/
  interchangeIso_hom_naturality {m m' : M} {x x' : C} {n n' : N}
      (f : m ⟶ m') (g : x ⟶ x') (h : n ⟶ n') :
      ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ (interchangeIso m' x' n').hom =
        (interchangeIso m x n).hom ≫ (f ⊙ₗₘ (g ⊙ᵣₘ h)) := by cat_disch
  /-- Coherence of the interchange isomorphism with the left action unitor `λₗ`. -/
  leftUnit_interchange (x : C) (n : N) :
      (interchangeIso (𝟙_ M) x n).hom ≫ (λₗ (x ⊙ᵣ n)).hom = (λₗ x).hom ⊵ᵣ n := by cat_disch
  /-- Coherence of the interchange isomorphism with the right action unitor `ρᵣ`. -/
  rightUnit_interchange (m : M) (x : C) :
      (interchangeIso m x (𝟙_ N)).hom ≫ (m ⊴ₗ (ρᵣ x).hom) = (ρᵣ (m ⊙ₗ x)).hom := by cat_disch
  /-- Pentagon coherence of the interchange isomorphism with the left action associator `αₗ`. -/
  leftAssoc_interchange (m₁ m₂ : M) (x : C) (n : N) :
      (interchangeIso (m₁ ⊗ m₂) x n).hom ≫ (αₗ m₁ m₂ (x ⊙ᵣ n)).hom =
        (αₗ m₁ m₂ x).hom ⊵ᵣ n ≫ (interchangeIso m₁ (m₂ ⊙ₗ x) n).hom ≫
          (m₁ ⊴ₗ (interchangeIso m₂ x n).hom) := by cat_disch
  /-- Pentagon coherence of the interchange isomorphism with the right action associator `αᵣ`. -/
  rightAssoc_interchange (m : M) (x : C) (n₁ n₂ : N) :
      (interchangeIso m x (n₁ ⊗ n₂)).hom ≫ (m ⊴ₗ (αᵣ x n₁ n₂).hom) =
        (αᵣ (m ⊙ₗ x) n₁ n₂).hom ≫ (interchangeIso m x n₁).hom ⊵ᵣ n₂ ≫
          (interchangeIso m (x ⊙ᵣ n₁) n₂).hom := by cat_disch

export MonoidalBiaction (interchangeIso)

attribute [reassoc] MonoidalBiaction.interchangeIso_hom_naturality
attribute [reassoc (attr := simp)] MonoidalBiaction.leftUnit_interchange
attribute [reassoc (attr := simp)] MonoidalBiaction.rightUnit_interchange
attribute [reassoc (attr := simp)] MonoidalBiaction.leftAssoc_interchange
attribute [reassoc (attr := simp)] MonoidalBiaction.rightAssoc_interchange

namespace MonoidalBiaction

/-- Scoped notation `χ_` for `MonoidalBiaction.interchangeIso`. -/
scoped notation "χ_" => MonoidalBiaction.interchangeIso

section Coherence

variable {M N C : Type*} [Category* M] [MonoidalCategory M]
  [Category* N] [MonoidalCategory N] [Category* C]
  [MonoidalLeftAction M C] [MonoidalRightAction N C] [MonoidalBiaction M N C]

/-- Naturality of the inverse interchange morphism `(interchangeIso _ _ _).inv` in all three
variables. -/
@[reassoc]
theorem interchangeIso_inv_naturality {m m' : M} {x x' : C} {n n' : N}
    (f : m ⟶ m') (g : x ⟶ x') (h : n ⟶ n') :
    (f ⊙ₗₘ (g ⊙ᵣₘ h)) ≫ (interchangeIso m' x' n').inv =
      (interchangeIso m x n).inv ≫ ((f ⊙ₗₘ g) ⊙ᵣₘ h) := by
  rw [Iso.comp_inv_eq, Category.assoc, Eq.comm, Iso.inv_comp_eq, interchangeIso_hom_naturality]

/-- Naturality of `(interchangeIso _ _ _).hom` in the left acting morphism `f : m ⟶ m'`. -/
@[reassoc (attr := simp)]
theorem actionHomLeft_interchangeIso_hom {m m' : M} (f : m ⟶ m') (x : C) (n : N) :
    ((f ⊵ₗ x) ⊵ᵣ n) ≫ (interchangeIso m' x n).hom =
      (interchangeIso m x n).hom ≫ (f ⊵ₗ (x ⊙ᵣ n)) := by
  simpa using interchangeIso_hom_naturality f (𝟙 x) (𝟙 n)

/-- Naturality of `(interchangeIso _ _ _).hom` in the middle morphism `g : x ⟶ x'`. -/
@[reassoc (attr := simp)]
theorem actionHomMiddle_interchangeIso_hom (m : M) {x x' : C} (g : x ⟶ x') (n : N) :
    ((m ⊴ₗ g) ⊵ᵣ n) ≫ (interchangeIso m x' n).hom =
      (interchangeIso m x n).hom ≫ (m ⊴ₗ (g ⊵ᵣ n)) := by
  simpa using interchangeIso_hom_naturality (𝟙 m) g (𝟙 n)

/-- Naturality of `(interchangeIso _ _ _).hom` in the right acting morphism `h : n ⟶ n'`. -/
@[reassoc (attr := simp)]
theorem actionHomRight_interchangeIso_hom (m : M) (x : C) {n n' : N} (h : n ⟶ n') :
    ((m ⊙ₗ x) ⊴ᵣ h) ≫ (interchangeIso m x n').hom =
      (interchangeIso m x n).hom ≫ (m ⊴ₗ (x ⊴ᵣ h)) := by
  simpa using interchangeIso_hom_naturality (𝟙 m) (𝟙 x) h

/-- Naturality of `(interchangeIso _ _ _).inv` in the left acting morphism `f : m ⟶ m'`. -/
@[reassoc (attr := simp)]
theorem actionHomLeft_interchangeIso_inv {m m' : M} (f : m ⟶ m') (x : C) (n : N) :
    (f ⊵ₗ (x ⊙ᵣ n)) ≫ (interchangeIso m' x n).inv =
      (interchangeIso m x n).inv ≫ ((f ⊵ₗ x) ⊵ᵣ n) := by
  simpa using interchangeIso_inv_naturality f (𝟙 x) (𝟙 n)

/-- Naturality of `(interchangeIso _ _ _).inv` in the middle morphism `g : x ⟶ x'`. -/
@[reassoc (attr := simp)]
theorem actionHomMiddle_interchangeIso_inv (m : M) {x x' : C} (g : x ⟶ x') (n : N) :
    (m ⊴ₗ (g ⊵ᵣ n)) ≫ (interchangeIso m x' n).inv =
      (interchangeIso m x n).inv ≫ ((m ⊴ₗ g) ⊵ᵣ n) := by
  simpa using interchangeIso_inv_naturality (𝟙 m) g (𝟙 n)

/-- Naturality of `(interchangeIso _ _ _).inv` in the right acting morphism `h : n ⟶ n'`. -/
@[reassoc (attr := simp)]
theorem actionHomRight_interchangeIso_inv (m : M) (x : C) {n n' : N} (h : n ⟶ n') :
    (m ⊴ₗ (x ⊴ᵣ h)) ≫ (interchangeIso m x n').inv =
      (interchangeIso m x n).inv ≫ ((m ⊙ₗ x) ⊴ᵣ h) := by
  simpa using interchangeIso_inv_naturality (𝟙 m) (𝟙 x) h

/-- Inverse left-unit coherence for `(interchangeIso (𝟙_ M) x n).inv`. -/
@[reassoc (attr := simp)]
theorem leftUnit_interchange_inv (x : C) (n : N) :
    (λₗ (x ⊙ᵣ n)).inv ≫ (interchangeIso (𝟙_ M) x n).inv = (λₗ x).inv ⊵ᵣ n := by
  rw [← cancel_mono (interchangeIso (𝟙_ M) x n).hom, ← cancel_mono (λₗ (x ⊙ᵣ n)).hom]
  simp

/-- Cancellation of `(interchangeIso (𝟙_ M) x n).inv` against `(λₗ x).hom ⊵ᵣ n`. -/
@[reassoc (attr := simp)]
theorem interchangeIso_inv_leftUnit (x : C) (n : N) :
    (interchangeIso (𝟙_ M) x n).inv ≫ ((λₗ x).hom ⊵ᵣ n) = (λₗ (x ⊙ᵣ n)).hom := by
  rw [Iso.inv_comp_eq, leftUnit_interchange]

/-- Cancellation of `(λₗ x).inv ⊵ᵣ n` against `(interchangeIso (𝟙_ M) x n).hom`. -/
@[reassoc (attr := simp)]
theorem leftUnit_inv_interchange (x : C) (n : N) :
    ((λₗ x).inv ⊵ᵣ n) ≫ (interchangeIso (𝟙_ M) x n).hom = (λₗ (x ⊙ᵣ n)).inv := by
  rw [← cancel_mono (λₗ (x ⊙ᵣ n)).hom]
  simp

/-- Inverse right-unit coherence for `(interchangeIso m x (𝟙_ N)).inv`. -/
@[reassoc (attr := simp)]
theorem rightUnit_interchange_inv (m : M) (x : C) :
    (m ⊴ₗ (ρᵣ x).inv) ≫ (interchangeIso m x (𝟙_ N)).inv = (ρᵣ (m ⊙ₗ x)).inv := by
  rw [← cancel_mono (interchangeIso m x (𝟙_ N)).hom, ← cancel_mono (m ⊴ₗ (ρᵣ x).hom)]
  simp

/-- Cancellation of `(interchangeIso m x (𝟙_ N)).inv` against `(ρᵣ (m ⊙ₗ x)).hom`. -/
@[reassoc (attr := simp)]
theorem interchangeIso_inv_rightUnit (m : M) (x : C) :
    (interchangeIso m x (𝟙_ N)).inv ≫ (ρᵣ (m ⊙ₗ x)).hom = m ⊴ₗ (ρᵣ x).hom := by
  rw [Iso.inv_comp_eq, rightUnit_interchange]

/-- Cancellation of `(ρᵣ (m ⊙ₗ x)).inv` against `(interchangeIso m x (𝟙_ N)).hom`. -/
@[reassoc (attr := simp)]
theorem rightUnit_inv_interchange (m : M) (x : C) :
    (ρᵣ (m ⊙ₗ x)).inv ≫ (interchangeIso m x (𝟙_ N)).hom = m ⊴ₗ (ρᵣ x).inv := by
  rw [← cancel_mono (m ⊴ₗ (ρᵣ x).hom)]
  simp

/-- Inverse left-associativity pentagon coherence for `interchangeIso`. -/
@[reassoc (attr := simp)]
theorem leftAssoc_interchange_inv (m₁ m₂ : M) (x : C) (n : N) :
    (αₗ m₁ m₂ (x ⊙ᵣ n)).inv ≫ (interchangeIso (m₁ ⊗ m₂) x n).inv =
      (m₁ ⊴ₗ (interchangeIso m₂ x n).inv) ≫ (interchangeIso m₁ (m₂ ⊙ₗ x) n).inv ≫
        ((αₗ m₁ m₂ x).inv ⊵ᵣ n) := by
  rw [← cancel_mono (interchangeIso (m₁ ⊗ m₂) x n).hom, ← cancel_mono (αₗ m₁ m₂ (x ⊙ᵣ n)).hom]
  simp

/-- Lax-left-linear associativity form of `leftAssoc_interchange` for
`(interchangeIso _ _ _).inv`. -/
@[reassoc (attr := simp)]
theorem interchangeIso_inv_leftAssoc (m₁ m₂ : M) (x : C) (n : N) :
    (interchangeIso (m₁ ⊗ m₂) x n).inv ≫ ((αₗ m₁ m₂ x).hom ⊵ᵣ n) =
      (αₗ m₁ m₂ (x ⊙ᵣ n)).hom ≫ (m₁ ⊴ₗ (interchangeIso m₂ x n).inv) ≫
        (interchangeIso m₁ (m₂ ⊙ₗ x) n).inv := by
  rw [Iso.inv_comp_eq, leftAssoc_interchange_assoc]
  simp

/-- Inverse right-associativity pentagon coherence for `interchangeIso`. -/
@[reassoc (attr := simp)]
theorem rightAssoc_interchange_inv (m : M) (x : C) (n₁ n₂ : N) :
    (m ⊴ₗ (αᵣ x n₁ n₂).inv) ≫ (interchangeIso m x (n₁ ⊗ n₂)).inv =
      (interchangeIso m (x ⊙ᵣ n₁) n₂).inv ≫ ((interchangeIso m x n₁).inv ⊵ᵣ n₂) ≫
        (αᵣ (m ⊙ₗ x) n₁ n₂).inv := by
  rw [← cancel_mono (interchangeIso m x (n₁ ⊗ n₂)).hom, ← cancel_mono (m ⊴ₗ (αᵣ x n₁ n₂).hom)]
  simp

/-- Oplax-right-linear associativity form of `rightAssoc_interchange` for
`(interchangeIso _ _ _).inv`. -/
@[reassoc (attr := simp)]
theorem interchangeIso_inv_rightAssoc (m : M) (x : C) (n₁ n₂ : N) :
    (interchangeIso m x (n₁ ⊗ n₂)).inv ≫ (αᵣ (m ⊙ₗ x) n₁ n₂).hom =
      (m ⊴ₗ (αᵣ x n₁ n₂).hom) ≫ (interchangeIso m (x ⊙ᵣ n₁) n₂).inv ≫
        ((interchangeIso m x n₁).inv ⊵ᵣ n₂) := by
  rw [← cancel_epi (interchangeIso m x (n₁ ⊗ n₂)).hom]
  simp

end Coherence

end MonoidalBiaction

section SelfBiaction

/-- Every monoidal category `C` carries a canonical monoidal biaction on itself via its tensor
product, with interchange isomorphism given by the monoidal associator `α_ X Y Z`. -/
instance selfBiaction (C : Type*) [Category* C] [MonoidalCategory C] : MonoidalBiaction C C C where
  interchangeIso X Y Z := α_ X Y Z
  interchangeIso_hom_naturality f g h := associator_naturality f g h
  leftUnit_interchange X Y := by simp
  rightUnit_interchange X Y := by simp
  leftAssoc_interchange M₁ M₂ X N := by simp [pentagon]
  rightAssoc_interchange M X N₁ N₂ := by
    dsimp
    rw [← cancel_epi (α_ (M ⊗ X) N₁ N₂).hom, ← cancel_mono (M ◁ (α_ X N₁ N₂).hom)]
    simp [pentagon]

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Definitional unfolding of `interchangeIso` for `selfBiaction C`. -/
lemma selfBiaction_interchangeIso_def (X Y Z : C) :
    interchangeIso X Y Z = α_ X Y Z :=
  rfl

/-- Forward morphism of `interchangeIso` for `selfBiaction C`. -/
@[simp, grind =]
lemma selfBiaction_interchangeIso_hom (X Y Z : C) :
    (interchangeIso X Y Z).hom = (α_ X Y Z).hom :=
  rfl

/-- Inverse morphism of `interchangeIso` for `selfBiaction C`. -/
@[simp, grind =]
lemma selfBiaction_interchangeIso_inv (X Y Z : C) :
    (interchangeIso X Y Z).inv = (α_ X Y Z).inv :=
  rfl

end SelfBiaction

section OppositeBiaction

open _root_.Opposite

attribute [local instance] MonoidalLeftAction.oppositeLeftAction
  MonoidalRightAction.oppositeRightAction

/-- Given a monoidal biaction of `M` and `N` on `C`, `Mᵒᵖ` and `Nᵒᵖ` form a monoidal biaction on
`Cᵒᵖ` over `MonoidalLeftAction.oppositeLeftAction` and `MonoidalRightAction.oppositeRightAction`,
with interchange isomorphism `(interchangeIso m.unop x.unop n.unop).symm.op`. -/
@[expose, instance_reducible]
def oppositeBiaction (M N C : Type*) [Category* M] [MonoidalCategory M]
    [Category* N] [MonoidalCategory N] [Category* C]
    [MonoidalLeftAction M C] [MonoidalRightAction N C] [MonoidalBiaction M N C] :
    MonoidalBiaction Mᵒᵖ Nᵒᵖ Cᵒᵖ where
  interchangeIso m x n := (interchangeIso m.unop x.unop n.unop).symm.op
  interchangeIso_hom_naturality f g h :=
    Quiver.Hom.unop_inj (MonoidalBiaction.interchangeIso_inv_naturality f.unop g.unop h.unop).symm
  leftUnit_interchange x n :=
    Quiver.Hom.unop_inj (MonoidalBiaction.leftUnit_interchange_inv x.unop n.unop)
  rightUnit_interchange m x :=
    Quiver.Hom.unop_inj (MonoidalBiaction.rightUnit_interchange_inv m.unop x.unop)
  leftAssoc_interchange m₁ m₂ x n :=
    Quiver.Hom.unop_inj <| by
      simp [MonoidalLeftAction.oppositeLeftAction_actionAssocIso,
        MonoidalLeftAction.oppositeLeftAction_actionHomRight,
        MonoidalLeftAction.oppositeLeftAction_actionObj,
        MonoidalRightAction.oppositeRightAction_actionHomLeft,
        MonoidalRightAction.oppositeRightAction_actionObj]
  rightAssoc_interchange m x n₁ n₂ :=
    Quiver.Hom.unop_inj <| by
      simp [MonoidalRightAction.oppositeRightAction_actionAssocIso,
        MonoidalRightAction.oppositeRightAction_actionHomLeft,
        MonoidalRightAction.oppositeRightAction_actionObj,
        MonoidalLeftAction.oppositeLeftAction_actionHomRight,
        MonoidalLeftAction.oppositeLeftAction_actionObj]

section OppositeBiactionLemmas

attribute [local instance] oppositeBiaction

variable {M N C : Type*} [Category* M] [MonoidalCategory M]
  [Category* N] [MonoidalCategory N] [Category* C]
  [MonoidalLeftAction M C] [MonoidalRightAction N C] [MonoidalBiaction M N C]

/-- Definitional unfolding of `interchangeIso` for `oppositeBiaction M N C`. -/
lemma oppositeBiaction_interchangeIso_def (m : Mᵒᵖ) (x : Cᵒᵖ) (n : Nᵒᵖ) :
    interchangeIso m x n = (interchangeIso m.unop x.unop n.unop).symm.op :=
  rfl

/-- Evaluation of `interchangeIso` on opposite objects `(op m, op x, op n)` under
`oppositeBiaction M N C`. -/
lemma oppositeBiaction_interchangeIso_op (m : M) (x : C) (n : N) :
    interchangeIso (op m) (op x) (op n) = (interchangeIso m x n).symm.op :=
  rfl

/-- Forward morphism of `interchangeIso` under `oppositeBiaction M N C`. -/
@[simp, grind =]
lemma oppositeBiaction_interchangeIso_hom (m : Mᵒᵖ) (x : Cᵒᵖ) (n : Nᵒᵖ) :
    (interchangeIso m x n).hom = (interchangeIso m.unop x.unop n.unop).inv.op :=
  rfl

/-- Inverse morphism of `interchangeIso` under `oppositeBiaction M N C`. -/
@[simp, grind =]
lemma oppositeBiaction_interchangeIso_inv (m : Mᵒᵖ) (x : Cᵒᵖ) (n : Nᵒᵖ) :
    (interchangeIso m x n).inv = (interchangeIso m.unop x.unop n.unop).hom.op :=
  rfl

end OppositeBiactionLemmas

end OppositeBiaction

section Witnesses

open MonoidalOpposite

/-- Positive non-vacuity witness: on the nontrivial discrete monoidal category
`Discrete (Equiv.Perm (Fin 3))` of the non-abelian symmetric group $S_3$, left multiplication and
right multiplication form a coherent `MonoidalBiaction` while elements fail to commute. -/
theorem monoidalBiaction_discrete_perm_fin_three :
    Nontrivial (Discrete (Equiv.Perm (Fin 3))) ∧
      Nonempty (MonoidalBiaction
        (Discrete (Equiv.Perm (Fin 3)))
        (Discrete (Equiv.Perm (Fin 3)))
        (Discrete (Equiv.Perm (Fin 3)))) ∧
      ∃ g h : Equiv.Perm (Fin 3), g * h ≠ h * g := by
  refine ⟨⟨⟨1⟩, ⟨Equiv.swap 0 1⟩, fun h ↦ ?_⟩, ⟨selfBiaction _⟩,
    Equiv.swap 0 1, Equiv.swap 1 2, fun h ↦ ?_⟩
  · have h0 : (1 : Equiv.Perm (Fin 3)) 0 = (Equiv.swap 0 1) 0 :=
      congrArg (fun x : Discrete (Equiv.Perm (Fin 3)) ↦ x.as 0) h
    revert h0
    decide
  · have h0 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 =
        (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 :=
      congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
    revert h0
    decide

/-- Negative algebraic witness on `Equiv.Perm (Fin 3)`: two left-multiplication actions
`g * (h * x)` and `h * (g * x)` fail to commute, demonstrating that interchange coherence is
non-tautological. -/
theorem exists_perm_fin_three_mul_left_ne :
    ∃ g h x : Equiv.Perm (Fin 3), g * (h * x) ≠ h * (g * x) := by
  refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, 1, fun h ↦ ?_⟩
  have h0 : (Equiv.swap 0 1 * (Equiv.swap 1 2 * 1) : Equiv.Perm (Fin 3)) 0 =
      (Equiv.swap 1 2 * (Equiv.swap 0 1 * 1) : Equiv.Perm (Fin 3)) 0 :=
    congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
  revert h0
  decide

section NegativeBiactionWitness

attribute [local instance] MonoidalRightAction.monoidalOppositeRightAction

/-- Categorical negative witness on `Discrete (Equiv.Perm (Fin 3))`: equipping `Discrete S_3` with
its left-multiplication `MonoidalLeftAction` and with the right `(Discrete S_3)ᴹᵒᵖ`-action induced
by left multiplication (`MonoidalRightAction.monoidalOppositeRightAction`) admits no
`MonoidalBiaction`, even though both individual monoidal actions are coherent. -/
theorem not_nonempty_monoidalBiaction_discrete_perm_fin_three_mop :
    ¬ Nonempty (MonoidalBiaction
      (Discrete (Equiv.Perm (Fin 3)))
      (Discrete (Equiv.Perm (Fin 3)))ᴹᵒᵖ
      (Discrete (Equiv.Perm (Fin 3)))) := by
  rintro ⟨biact⟩
  obtain ⟨g, h, x, hne⟩ := exists_perm_fin_three_mul_left_ne
  let e := @MonoidalBiaction.interchangeIso
    (Discrete (Equiv.Perm (Fin 3))) (Discrete (Equiv.Perm (Fin 3)))ᴹᵒᵖ
    (Discrete (Equiv.Perm (Fin 3))) _ _ _ _ _ _ _ biact
    (Discrete.mk g) (Discrete.mk x) (mop (Discrete.mk h))
  exact hne (Discrete.eq_of_hom e.inv)

end NegativeBiactionWitness

/-- Strict monoidal right action of the discrete monoidal category `Discrete G` of a group `G`
on itself via left multiplication by inverses, `x ⊙ᵣ τ = Discrete.mk (τ.as⁻¹ * x.as)`, with
associator `(τ₁ * τ₂)⁻¹ * x = τ₂⁻¹ * (τ₁⁻¹ * x)` and unitor `1⁻¹ * x = x`. -/
@[expose, instance_reducible]
def invLeftMulRightAction (G : Type*) [Group G] :
    MonoidalRightAction (Discrete G) (Discrete G) where
  actionObj x τ := Discrete.mk (τ.as⁻¹ * x.as)
  actionHomLeft f τ := Discrete.eqToHom (congrArg (τ.as⁻¹ * ·) (Discrete.eq_of_hom f))
  actionHomRight x _ _ g := Discrete.eqToHom (congrArg (·⁻¹ * x.as) (Discrete.eq_of_hom g))
  actionHom f g :=
    Discrete.eqToHom (congrArg₂ (fun τ a ↦ τ⁻¹ * a) (Discrete.eq_of_hom g) (Discrete.eq_of_hom f))
  actionAssocIso x τ₁ τ₂ :=
    Discrete.eqToIso
      ((congrArg (· * x.as) (mul_inv_rev τ₁.as τ₂.as)).trans (mul_assoc τ₂.as⁻¹ τ₁.as⁻¹ x.as))
  actionUnitIso x :=
    Discrete.eqToIso ((congrArg (· * x.as) inv_one).trans (one_mul x.as))

section InvLeftMulRightActionLemmas

attribute [local instance high] invLeftMulRightAction

variable {G : Type*} [Group G]

/-- Object evaluation of `invLeftMulRightAction G`. -/
@[simp, grind =]
lemma invLeftMulRightAction_actionObj (x τ : Discrete G) :
    x ⊙ᵣ τ = Discrete.mk (τ.as⁻¹ * x.as) :=
  rfl

/-- Bifunctorial morphism evaluation of `invLeftMulRightAction G`. -/
@[simp, grind =]
lemma invLeftMulRightAction_actionHom {x x' τ τ' : Discrete G} (f : x ⟶ x') (g : τ ⟶ τ') :
    f ⊙ᵣₘ g =
      Discrete.eqToHom
        (congrArg₂ (fun b a ↦ b⁻¹ * a) (Discrete.eq_of_hom g) (Discrete.eq_of_hom f)) :=
  rfl

/-- Left morphism action `⊵ᵣ` of `invLeftMulRightAction G`. -/
@[simp, grind =]
lemma invLeftMulRightAction_actionHomLeft {x x' : Discrete G} (f : x ⟶ x') (τ : Discrete G) :
    f ⊵ᵣ τ = Discrete.eqToHom (congrArg (τ.as⁻¹ * ·) (Discrete.eq_of_hom f)) :=
  rfl

/-- Right morphism action `⊴ᵣ` of `invLeftMulRightAction G`. -/
@[simp, grind =]
lemma invLeftMulRightAction_actionHomRight (x : Discrete G) {τ τ' : Discrete G} (g : τ ⟶ τ') :
    x ⊴ᵣ g = Discrete.eqToHom (congrArg (·⁻¹ * x.as) (Discrete.eq_of_hom g)) :=
  rfl

/-- Definitional unfolding of `actionUnitIso` for `invLeftMulRightAction G`. -/
lemma invLeftMulRightAction_actionUnitIso_def (x : Discrete G) :
    ρᵣ[Discrete G] x = Discrete.eqToIso ((congrArg (· * x.as) inv_one).trans (one_mul x.as)) :=
  rfl

/-- Forward morphism of `actionUnitIso` for `invLeftMulRightAction G`. -/
@[simp, grind =]
lemma invLeftMulRightAction_actionUnitIso_hom (x : Discrete G) :
    (ρᵣ[Discrete G] x).hom =
      Discrete.eqToHom ((congrArg (· * x.as) inv_one).trans (one_mul x.as)) :=
  rfl

/-- Inverse morphism of `actionUnitIso` for `invLeftMulRightAction G`. -/
@[simp, grind =]
lemma invLeftMulRightAction_actionUnitIso_inv (x : Discrete G) :
    (ρᵣ[Discrete G] x).inv =
      Discrete.eqToHom (((congrArg (· * x.as) inv_one).trans (one_mul x.as)).symm) :=
  rfl

/-- Definitional unfolding of `actionAssocIso` for `invLeftMulRightAction G`. -/
lemma invLeftMulRightAction_actionAssocIso_def (x τ₁ τ₂ : Discrete G) :
    αᵣ x τ₁ τ₂ =
      Discrete.eqToIso
        ((congrArg (· * x.as) (mul_inv_rev τ₁.as τ₂.as)).trans (mul_assoc τ₂.as⁻¹ τ₁.as⁻¹ x.as)) :=
  rfl

/-- Forward morphism of `actionAssocIso` for `invLeftMulRightAction G`. -/
@[simp, grind =]
lemma invLeftMulRightAction_actionAssocIso_hom (x τ₁ τ₂ : Discrete G) :
    (αᵣ x τ₁ τ₂).hom =
      Discrete.eqToHom
        ((congrArg (· * x.as) (mul_inv_rev τ₁.as τ₂.as)).trans (mul_assoc τ₂.as⁻¹ τ₁.as⁻¹ x.as)) :=
  rfl

/-- Inverse morphism of `actionAssocIso` for `invLeftMulRightAction G`. -/
@[simp, grind =]
lemma invLeftMulRightAction_actionAssocIso_inv (x τ₁ τ₂ : Discrete G) :
    (αᵣ x τ₁ τ₂).inv =
      Discrete.eqToHom
        (((congrArg (· * x.as) (mul_inv_rev τ₁.as τ₂.as)).trans
          (mul_assoc τ₂.as⁻¹ τ₁.as⁻¹ x.as)).symm) :=
  rfl

end InvLeftMulRightActionLemmas

/-- Categorical negative witness on `Discrete (Equiv.Perm (Fin 3))`: equipping `Discrete S_3` with
its standard left-multiplication `MonoidalLeftAction` and with the right `Discrete S_3`-action
`invLeftMulRightAction (Equiv.Perm (Fin 3))` (`x ⊙ᵣ τ = Discrete.mk (τ.as⁻¹ * x.as)`) admits no
`MonoidalBiaction`, since `(σ * 1) ⊙ᵣ τ ≠ σ ⊙ₗ (1 ⊙ᵣ τ)` for `σ = Equiv.swap 0 1` and
`τ = Equiv.swap 1 2`. -/
theorem not_nonempty_monoidalBiaction_discrete_perm_fin_three_invLeftMul :
    let _ : MonoidalRightAction (Discrete (Equiv.Perm (Fin 3)))
      (Discrete (Equiv.Perm (Fin 3))) := invLeftMulRightAction (Equiv.Perm (Fin 3))
    ¬ Nonempty (MonoidalBiaction (Discrete (Equiv.Perm (Fin 3)))
      (Discrete (Equiv.Perm (Fin 3))) (Discrete (Equiv.Perm (Fin 3)))) := by
  dsimp only
  rintro ⟨biact⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have heq : τ⁻¹ * (σ * 1) = σ * (τ⁻¹ * 1) :=
    Discrete.eq_of_hom (biact.interchangeIso (Discrete.mk σ) (Discrete.mk 1) (Discrete.mk τ)).hom
  have h0 : (τ⁻¹ * (σ * 1) : Equiv.Perm (Fin 3)) 0 = (σ * (τ⁻¹ * 1) : Equiv.Perm (Fin 3)) 0 :=
    congrArg (fun π : Equiv.Perm (Fin 3) ↦ π 0) heq
  revert h0
  decide

end Witnesses

section ActionLinearity

variable {M N C : Type*} [Category* M] [MonoidalCategory M]
  [Category* N] [MonoidalCategory N] [Category* C]
  [MonoidalLeftAction M C] [MonoidalRightAction N C]

/-- In a `MonoidalBiaction M N C`, every right-action endofunctor
`MonoidalRightAction.actionRight C n`
(`x ↦ x ⊙ᵣ n`) is strongly `M`-left-linear, with lax lineator `(interchangeIso m x n).inv` and
oplax lineator `(interchangeIso m x n).hom`. -/
@[expose, instance_reducible]
def actionRightLeftLinear [MonoidalBiaction M N C] (n : N) :
    (MonoidalRightAction.actionRight C n).LeftLinear M where
  μₗ m x := (interchangeIso m x n).inv
  μₗ_naturality_left f x := MonoidalBiaction.actionHomLeft_interchangeIso_inv f x n
  μₗ_naturality_right m _ _ g := MonoidalBiaction.actionHomMiddle_interchangeIso_inv m g n
  μₗ_associativity m₁ m₂ x := MonoidalBiaction.interchangeIso_inv_leftAssoc m₁ m₂ x n
  μₗ_unitality x := (MonoidalBiaction.interchangeIso_inv_leftUnit x n).symm
  δₗ m x := (interchangeIso m x n).hom
  δₗ_naturality_left f x := MonoidalBiaction.actionHomLeft_interchangeIso_hom f x n
  δₗ_naturality_right m _ _ g := MonoidalBiaction.actionHomMiddle_interchangeIso_hom m g n
  δₗ_associativity m₁ m₂ x := MonoidalBiaction.leftAssoc_interchange m₁ m₂ x n
  δₗ_unitality_inv x := (MonoidalBiaction.leftUnit_inv_interchange x n).symm
  μₗ_comp_δₗ m x := (interchangeIso m x n).inv_hom_id
  δₗ_comp_μₗ m x := (interchangeIso m x n).hom_inv_id

section ActionRightLeftLinearLemmas

attribute [local instance] actionRightLeftLinear

/-- Lax left lineator `μₗ` of `actionRightLeftLinear n`. -/
@[simp, grind =]
lemma actionRightLeftLinear_μₗ [MonoidalBiaction M N C] (n : N) (m : M) (x : C) :
    Functor.LaxLeftLinear.μₗ (MonoidalRightAction.actionRight C n) m x =
      (interchangeIso m x n).inv :=
  rfl

/-- Oplax left lineator `δₗ` of `actionRightLeftLinear n`. -/
@[simp, grind =]
lemma actionRightLeftLinear_δₗ [MonoidalBiaction M N C] (n : N) (m : M) (x : C) :
    Functor.OplaxLeftLinear.δₗ (MonoidalRightAction.actionRight C n) m x =
      (interchangeIso m x n).hom :=
  rfl

end ActionRightLeftLinearLemmas

/-- In a `MonoidalBiaction M N C`, every left-action endofunctor
`MonoidalLeftAction.actionLeft C m`
(`x ↦ m ⊙ₗ x`) is strongly `N`-right-linear, with lax lineator `(interchangeIso m x n).hom` and
oplax lineator `(interchangeIso m x n).inv`. -/
@[expose, instance_reducible]
def actionLeftRightLinear [MonoidalBiaction M N C] (m : M) :
    (MonoidalLeftAction.actionLeft C m).RightLinear N where
  μᵣ x n := (interchangeIso m x n).hom
  μᵣ_naturality_right x _ _ h := MonoidalBiaction.actionHomRight_interchangeIso_hom m x h
  μᵣ_naturality_left g n := MonoidalBiaction.actionHomMiddle_interchangeIso_hom m g n
  μᵣ_associativity x n₁ n₂ := MonoidalBiaction.rightAssoc_interchange m x n₁ n₂
  μᵣ_unitality x := (MonoidalBiaction.rightUnit_interchange m x).symm
  δᵣ x n := (interchangeIso m x n).inv
  δᵣ_naturality_right x _ _ h := MonoidalBiaction.actionHomRight_interchangeIso_inv m x h
  δᵣ_naturality_left g n := MonoidalBiaction.actionHomMiddle_interchangeIso_inv m g n
  δᵣ_associativity x n₁ n₂ := MonoidalBiaction.interchangeIso_inv_rightAssoc m x n₁ n₂
  δᵣ_unitality_inv x := (MonoidalBiaction.rightUnit_interchange_inv m x).symm
  μᵣ_comp_δᵣ x n := (interchangeIso m x n).hom_inv_id
  δᵣ_comp_μᵣ x n := (interchangeIso m x n).inv_hom_id

section ActionLeftRightLinearLemmas

attribute [local instance] actionLeftRightLinear

/-- Lax right lineator `μᵣ` of `actionLeftRightLinear m`. -/
@[simp, grind =]
lemma actionLeftRightLinear_μᵣ [MonoidalBiaction M N C] (m : M) (x : C) (n : N) :
    Functor.LaxRightLinear.μᵣ (MonoidalLeftAction.actionLeft C m) x n =
      (interchangeIso m x n).hom :=
  rfl

/-- Oplax right lineator `δᵣ` of `actionLeftRightLinear m`. -/
@[simp, grind =]
lemma actionLeftRightLinear_δᵣ [MonoidalBiaction M N C] (m : M) (x : C) (n : N) :
    Functor.OplaxRightLinear.δᵣ (MonoidalLeftAction.actionLeft C m) x n =
      (interchangeIso m x n).inv :=
  rfl

end ActionLeftRightLinearLemmas

end ActionLinearity

namespace MonoidalRightAction

/-- Right-action whiskering of an isomorphism `e : x ≅ x'` by an acting object `n : N`, producing
`x ⊙ᵣ n ≅ x' ⊙ᵣ n`. -/
@[expose, simps]
def actionHomLeftIso {N C : Type*} [Category* N] [MonoidalCategory N] [Category* C]
    [MonoidalRightAction N C] {x x' : C} (e : x ≅ x') (n : N) :
    x ⊙ᵣ n ≅ x' ⊙ᵣ n where
  hom := e.hom ⊵ᵣ n
  inv := e.inv ⊵ᵣ n

end MonoidalRightAction

section EnvelopeLeftAction

open MonoidalOpposite

/-- Naturality of the associator isomorphism for the enveloping `M × Nᴹᵒᵖ` left action on `C`. -/
theorem envelope_actionAssocIso_hom_naturality
    {M N C : Type*} [Category* M] [MonoidalCategory M]
    [Category* N] [MonoidalCategory N] [Category* C]
    [MonoidalLeftAction M C] [MonoidalRightAction N C] [MonoidalBiaction M N C]
    {mn₁ mn₂ mn₃ mn₄ : M × Nᴹᵒᵖ} {x₁ x₂ : C}
    (f : mn₁ ⟶ mn₂) (g : mn₃ ⟶ mn₄) (h : x₁ ⟶ x₂) :
    (((f ⊗ₘ g).1 ⊙ₗₘ h) ⊙ᵣₘ (f ⊗ₘ g).2.unmop) ≫
        (αᵣ ((mn₂.1 ⊗ mn₄.1) ⊙ₗ x₂) mn₄.2.unmop mn₂.2.unmop ≪≫
          MonoidalRightAction.actionHomLeftIso
            (MonoidalRightAction.actionHomLeftIso (αₗ mn₂.1 mn₄.1 x₂) mn₄.2.unmop ≪≫
              interchangeIso mn₂.1 (mn₄.1 ⊙ₗ x₂) mn₄.2.unmop)
            mn₂.2.unmop).hom =
      (αᵣ ((mn₁.1 ⊗ mn₃.1) ⊙ₗ x₁) mn₃.2.unmop mn₁.2.unmop ≪≫
          MonoidalRightAction.actionHomLeftIso
            (MonoidalRightAction.actionHomLeftIso (αₗ mn₁.1 mn₃.1 x₁) mn₃.2.unmop ≪≫
              interchangeIso mn₁.1 (mn₃.1 ⊙ₗ x₁) mn₃.2.unmop)
            mn₁.2.unmop).hom ≫
        ((f.1 ⊙ₗₘ ((g.1 ⊙ₗₘ h) ⊙ᵣₘ g.2.unmop)) ⊙ᵣₘ f.2.unmop) := by
  simp only [prodMonoidal_tensorHom, Iso.trans_hom, MonoidalRightAction.actionHomLeftIso_hom,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  change (((f.1 ⊗ₘ g.1) ⊙ₗₘ h) ⊙ᵣₘ (g.2.unmop ⊗ₘ f.2.unmop)) ≫
      (αᵣ ((mn₂.1 ⊗ mn₄.1) ⊙ₗ x₂) (unmop mn₄.2) (unmop mn₂.2)).hom ≫
        (((αₗ mn₂.1 mn₄.1 x₂).hom ⊵ᵣ unmop mn₄.2) ⊵ᵣ unmop mn₂.2) ≫
        ((interchangeIso mn₂.1 (mn₄.1 ⊙ₗ x₂) (unmop mn₄.2)).hom ⊵ᵣ unmop mn₂.2) =
    (αᵣ ((mn₁.1 ⊗ mn₃.1) ⊙ₗ x₁) (unmop mn₃.2) (unmop mn₁.2)).hom ≫
      (((αₗ mn₁.1 mn₃.1 x₁).hom ⊵ᵣ unmop mn₃.2) ⊵ᵣ unmop mn₁.2) ≫
      ((interchangeIso mn₁.1 (mn₃.1 ⊙ₗ x₁) (unmop mn₃.2)).hom ⊵ᵣ unmop mn₁.2) ≫
      ((f.1 ⊙ₗₘ ((g.1 ⊙ₗₘ h) ⊙ᵣₘ g.2.unmop)) ⊙ᵣₘ f.2.unmop)
  rw [MonoidalRightAction.actionAssocIso_hom_naturality_assoc
    ((f.1 ⊗ₘ g.1) ⊙ₗₘ h) g.2.unmop f.2.unmop]
  rw [← MonoidalRightAction.actionHom_id ((αₗ mn₂.1 mn₄.1 x₂).hom ⊵ᵣ unmop mn₄.2),
    ← MonoidalRightAction.actionHom_comp_assoc, Category.comp_id,
    ← MonoidalRightAction.actionHom_id (αₗ mn₂.1 mn₄.1 x₂).hom,
    ← MonoidalRightAction.actionHom_comp, Category.comp_id,
    MonoidalLeftAction.actionAssocIso_hom_naturality,
    ← Category.id_comp g.2.unmop, MonoidalRightAction.actionHom_comp,
    MonoidalRightAction.actionHom_id,
    ← Category.id_comp f.2.unmop, MonoidalRightAction.actionHom_comp_assoc,
    MonoidalRightAction.actionHom_id]
  rw [← MonoidalRightAction.actionHom_id
      (interchangeIso mn₂.1 (mn₄.1 ⊙ₗ x₂) (unmop mn₄.2)).hom,
    ← MonoidalRightAction.actionHom_comp, Category.comp_id,
    MonoidalBiaction.interchangeIso_hom_naturality,
    ← Category.id_comp f.2.unmop, MonoidalRightAction.actionHom_comp,
    MonoidalRightAction.actionHom_id]
  simp only [Category.id_comp]

/-- Any `MonoidalBiaction M N C` induces an enveloping left action of the product monoidal category
`M × Nᴹᵒᵖ` on `C`, given on objects by `(m, mop n) ⊙ₗ x = (m ⊙ₗ x) ⊙ᵣ n` and on morphisms by
`((f, g.mop) ⊙ₗₘ h) = (f ⊙ₗₘ h) ⊙ᵣₘ g`. -/
@[expose, instance_reducible]
def envelopeLeftAction (M N C : Type*) [Category* M] [MonoidalCategory M]
    [Category* N] [MonoidalCategory N] [Category* C]
    [MonoidalLeftAction M C] [MonoidalRightAction N C] [MonoidalBiaction M N C] :
    MonoidalLeftAction (M × Nᴹᵒᵖ) C where
  actionObj mn x := (mn.1 ⊙ₗ x) ⊙ᵣ mn.2.unmop
  actionHomLeft fg x := (fg.1 ⊵ₗ x) ⊙ᵣₘ fg.2.unmop
  actionHomRight mn _ _ h := (mn.1 ⊴ₗ h) ⊵ᵣ mn.2.unmop
  actionHom fg h := (fg.1 ⊙ₗₘ h) ⊙ᵣₘ fg.2.unmop
  actionUnitIso x := ρᵣ ((𝟙_ M) ⊙ₗ x) ≪≫ λₗ x
  actionAssocIso mn₁ mn₂ x :=
    αᵣ ((mn₁.1 ⊗ mn₂.1) ⊙ₗ x) mn₂.2.unmop mn₁.2.unmop ≪≫
      MonoidalRightAction.actionHomLeftIso
        (MonoidalRightAction.actionHomLeftIso (αₗ mn₁.1 mn₂.1 x) mn₂.2.unmop ≪≫
          interchangeIso mn₁.1 (mn₂.1 ⊙ₗ x) mn₂.2.unmop)
        mn₁.2.unmop
  actionHom_def fg h := by
    rw [← MonoidalRightAction.actionHom_id (_ ⊴ₗ h), ← MonoidalRightAction.actionHom_comp,
      Category.comp_id, ← MonoidalLeftAction.actionHom_def]
  actionHomRight_id mn x := by simp
  id_actionHomLeft mn x := by simp
  actionHom_comp fg₁ fg₂ h₁ h₂ := by simp
  actionAssocIso_hom_naturality f g h := envelope_actionAssocIso_hom_naturality f g h
  actionUnitIso_hom_naturality h := by
    dsimp
    rw [Category.assoc, MonoidalLeftAction.actionUnitIso_hom_naturality,
      MonoidalRightAction.actionUnitIso_hom_naturality_assoc]
  whiskerLeft_actionHomLeft mn {mn' mn''} fg x := by
    have hnat := envelope_actionAssocIso_hom_naturality (𝟙 mn) fg (𝟙 x)
    rw [← cancel_mono
      (αᵣ ((mn.1 ⊗ mn''.1) ⊙ₗ x) mn''.2.unmop mn.2.unmop ≪≫
        MonoidalRightAction.actionHomLeftIso
          (MonoidalRightAction.actionHomLeftIso (αₗ mn.1 mn''.1 x) mn''.2.unmop ≪≫
            interchangeIso mn.1 (mn''.1 ⊙ₗ x) mn''.2.unmop)
          mn.2.unmop).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    dsimp at hnat ⊢
    simpa using hnat
  whiskerRight_actionHomLeft {mn mn'} mn'' fg x := by
    have hnat := envelope_actionAssocIso_hom_naturality fg (𝟙 mn'') (𝟙 x)
    rw [← cancel_mono
      (αᵣ ((mn'.1 ⊗ mn''.1) ⊙ₗ x) mn''.2.unmop mn'.2.unmop ≪≫
        MonoidalRightAction.actionHomLeftIso
          (MonoidalRightAction.actionHomLeftIso (αₗ mn'.1 mn''.1 x) mn''.2.unmop ≪≫
            interchangeIso mn'.1 (mn''.1 ⊙ₗ x) mn''.2.unmop)
          mn'.2.unmop).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    dsimp at hnat ⊢
    simpa using hnat
  leftUnitor_actionHom mn x := by
    dsimp [Iso.prod]
    simp only [Iso.trans_hom, MonoidalRightAction.actionHomLeftIso_hom,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [MonoidalRightAction.actionHom_def', MonoidalRightAction.actionHom_rightUnitor_assoc,
      MonoidalLeftAction.leftUnitor_actionHom, MonoidalRightAction.comp_actionHomLeft,
      MonoidalRightAction.actionUnitIso_hom_naturality_assoc
        ((αₗ (𝟙_ M) mn.1 x).hom ⊵ᵣ mn.2.unmop),
      ← MonoidalBiaction.leftUnit_interchange,
      MonoidalRightAction.actionUnitIso_hom_naturality_assoc
        ((interchangeIso (𝟙_ M) (mn.1 ⊙ₗ x) mn.2.unmop).hom)]
  rightUnitor_actionHom mn x := by
    dsimp [Iso.prod]
    simp only [Iso.trans_hom, MonoidalRightAction.actionHomLeftIso_hom,
      MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
      Category.assoc]
    rw [MonoidalRightAction.actionHom_def', MonoidalRightAction.actionHom_leftUnitor_assoc,
      MonoidalLeftAction.rightUnitor_actionHom, MonoidalRightAction.comp_actionHomLeft,
      ← MonoidalRightAction.comp_actionHomLeft_assoc
        (interchangeIso mn.1 (𝟙_ M ⊙ₗ x) (𝟙_ N)).hom,
      MonoidalBiaction.rightUnit_interchange,
      ← MonoidalRightAction.comp_actionHomLeft_assoc ((αₗ mn.1 (𝟙_ M) x).hom ⊵ᵣ 𝟙_ N),
      ← MonoidalRightAction.actionUnitIso_hom_naturality,
      MonoidalRightAction.comp_actionHomLeft_assoc]
  associator_actionHom mn₁ mn₂ mn₃ x := by
    dsimp [Iso.prod]
    let m₁ := mn₁.1; let m₂ := mn₂.1; let m₃ := mn₃.1
    let n₁ := mn₁.2.unmop; let n₂ := mn₂.2.unmop; let n₃ := mn₃.2.unmop
    change (((α_ m₁ m₂ m₃).hom ⊵ₗ x) ⊙ᵣₘ (α_ n₃ n₂ n₁).inv) ≫
        ((αᵣ ((m₁ ⊗ (m₂ ⊗ m₃)) ⊙ₗ x) (n₃ ⊗ n₂) n₁).hom ≫
          ((((αₗ m₁ (m₂ ⊗ m₃) x).hom ⊵ᵣ (n₃ ⊗ n₂)) ≫
            (interchangeIso m₁ ((m₂ ⊗ m₃) ⊙ₗ x) (n₃ ⊗ n₂)).hom) ⊵ᵣ n₁)) ≫
        ((m₁ ⊴ₗ ((αᵣ ((m₂ ⊗ m₃) ⊙ₗ x) n₃ n₂).hom ≫
          ((((αₗ m₂ m₃ x).hom ⊵ᵣ n₃) ≫ (interchangeIso m₂ (m₃ ⊙ₗ x) n₃).hom) ⊵ᵣ n₂))) ⊵ᵣ n₁) =
      ((αᵣ (((m₁ ⊗ m₂) ⊗ m₃) ⊙ₗ x) n₃ (n₂ ⊗ n₁)).hom ≫
          ((((αₗ (m₁ ⊗ m₂) m₃ x).hom ⊵ᵣ n₃) ≫
            (interchangeIso (m₁ ⊗ m₂) (m₃ ⊙ₗ x) n₃).hom) ⊵ᵣ (n₂ ⊗ n₁))) ≫
        ((αᵣ ((m₁ ⊗ m₂) ⊙ₗ ((m₃ ⊙ₗ x) ⊙ᵣ n₃)) n₂ n₁).hom ≫
          ((((αₗ m₁ m₂ ((m₃ ⊙ₗ x) ⊙ᵣ n₃)).hom ⊵ᵣ n₂) ≫
            (interchangeIso m₁ (m₂ ⊙ₗ ((m₃ ⊙ₗ x) ⊙ᵣ n₃)) n₂).hom) ⊵ᵣ n₁))
    have hassocR :
        ((((m₁ ⊗ m₂) ⊗ m₃) ⊙ₗ x) ⊴ᵣ (α_ n₃ n₂ n₁).inv) ≫
          (αᵣ (((m₁ ⊗ m₂) ⊗ m₃) ⊙ₗ x) (n₃ ⊗ n₂) n₁).hom =
        (αᵣ (((m₁ ⊗ m₂) ⊗ m₃) ⊙ₗ x) n₃ (n₂ ⊗ n₁)).hom ≫
          (αᵣ ((((m₁ ⊗ m₂) ⊗ m₃) ⊙ₗ x) ⊙ᵣ n₃) n₂ n₁).hom ≫
          ((αᵣ (((m₁ ⊗ m₂) ⊗ m₃) ⊙ₗ x) n₃ n₂).inv ⊵ᵣ n₁) := by
      rw [← cancel_epi ((((m₁ ⊗ m₂) ⊗ m₃) ⊙ₗ x) ⊴ᵣ (α_ n₃ n₂ n₁).hom),
        ← cancel_mono ((αᵣ (((m₁ ⊗ m₂) ⊗ m₃) ⊙ₗ x) n₃ n₂).hom ⊵ᵣ n₁)]
      simp
    have slideR {y₁ y₂ : C} (k : y₁ ⟶ y₂) (r₁ r₂ : N) :
        (k ⊵ᵣ (r₁ ⊗ r₂)) ≫ (αᵣ y₂ r₁ r₂).hom = (αᵣ y₁ r₁ r₂).hom ≫ ((k ⊵ᵣ r₁) ⊵ᵣ r₂) := by
      simp
    rw [MonoidalRightAction.actionHom_def']
    simp only [Category.assoc]
    rw [reassoc_of% slideR ((α_ m₁ m₂ m₃).hom ⊵ₗ x) (n₃ ⊗ n₂) n₁]
    rw [← Category.assoc ((((m₁ ⊗ m₂) ⊗ m₃) ⊙ₗ x) ⊴ᵣ (α_ n₃ n₂ n₁).inv), hassocR]
    simp only [Category.assoc]
    rw [reassoc_of% slideR
      (((αₗ (m₁ ⊗ m₂) m₃ x).hom ⊵ᵣ n₃) ≫ (interchangeIso (m₁ ⊗ m₂) (m₃ ⊙ₗ x) n₃).hom) n₂ n₁]
    congr 2
    simp only [← MonoidalRightAction.comp_actionHomLeft]
    congr 1
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [MonoidalBiaction.rightAssoc_interchange_assoc]
    rw [reassoc_of% slideR (αₗ m₁ (m₂ ⊗ m₃) x).hom n₃ n₂,
      reassoc_of% slideR ((α_ m₁ m₂ m₃).hom ⊵ₗ x) n₃ n₂, Iso.inv_hom_id_assoc]
    simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    rw [← MonoidalBiaction.actionHomMiddle_interchangeIso_hom_assoc,
      ← MonoidalBiaction.actionHomMiddle_interchangeIso_hom]
    simp only [← Category.assoc]
    congr 1
    simp only [← MonoidalRightAction.comp_actionHomLeft]
    congr 1
    simp only [Category.assoc]
    rw [← MonoidalBiaction.actionHomMiddle_interchangeIso_hom_assoc,
      MonoidalBiaction.leftAssoc_interchange,
      ← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc,
      Category.assoc, MonoidalLeftAction.associator_actionHom]

section EnvelopeLeftActionLemmas

attribute [local instance] envelopeLeftAction

variable {M N C : Type*} [Category* M] [MonoidalCategory M]
  [Category* N] [MonoidalCategory N] [Category* C]
  [MonoidalLeftAction M C] [MonoidalRightAction N C] [MonoidalBiaction M N C]

/-- Object evaluation of `envelopeLeftAction M N C`. -/
@[simp, grind =]
lemma envelopeLeftAction_actionObj (mn : M × Nᴹᵒᵖ) (x : C) :
    mn ⊙ₗ x = (mn.1 ⊙ₗ x) ⊙ᵣ mn.2.unmop :=
  rfl

/-- Bifunctorial morphism evaluation of `envelopeLeftAction M N C`. -/
@[simp, grind =]
lemma envelopeLeftAction_actionHom {mn mn' : M × Nᴹᵒᵖ} {x x' : C}
    (fg : mn ⟶ mn') (h : x ⟶ x') :
    fg ⊙ₗₘ h = (fg.1 ⊙ₗₘ h) ⊙ᵣₘ fg.2.unmop :=
  rfl

/-- Left morphism action `⊵ₗ` of `envelopeLeftAction M N C`. -/
@[simp, grind =]
lemma envelopeLeftAction_actionHomLeft {mn mn' : M × Nᴹᵒᵖ} (fg : mn ⟶ mn') (x : C) :
    fg ⊵ₗ x = (fg.1 ⊵ₗ x) ⊙ᵣₘ fg.2.unmop :=
  rfl

/-- Right morphism action `⊴ₗ` of `envelopeLeftAction M N C`. -/
@[simp, grind =]
lemma envelopeLeftAction_actionHomRight (mn : M × Nᴹᵒᵖ) {x x' : C} (h : x ⟶ x') :
    mn ⊴ₗ h = (mn.1 ⊴ₗ h) ⊵ᵣ mn.2.unmop :=
  rfl

/-- Definitional unfolding of `actionUnitIso` for `envelopeLeftAction M N C`. -/
lemma envelopeLeftAction_actionUnitIso_def (x : C) :
    λₗ[M × Nᴹᵒᵖ] x = ρᵣ ((𝟙_ M) ⊙ₗ x) ≪≫ λₗ[M] x :=
  rfl

/-- Forward morphism of `actionUnitIso` for `envelopeLeftAction M N C`. -/
@[simp, grind =]
lemma envelopeLeftAction_actionUnitIso_hom (x : C) :
    (λₗ[M × Nᴹᵒᵖ] x).hom = (ρᵣ ((𝟙_ M) ⊙ₗ x)).hom ≫ (λₗ[M] x).hom :=
  rfl

/-- Inverse morphism of `actionUnitIso` for `envelopeLeftAction M N C`. -/
@[simp, grind =]
lemma envelopeLeftAction_actionUnitIso_inv (x : C) :
    (λₗ[M × Nᴹᵒᵖ] x).inv = (λₗ[M] x).inv ≫ (ρᵣ ((𝟙_ M) ⊙ₗ x)).inv :=
  rfl

/-- Definitional unfolding of `actionAssocIso` for `envelopeLeftAction M N C`. -/
lemma envelopeLeftAction_actionAssocIso_def (mn₁ mn₂ : M × Nᴹᵒᵖ) (x : C) :
    αₗ mn₁ mn₂ x =
      αᵣ ((mn₁.1 ⊗ mn₂.1) ⊙ₗ x) mn₂.2.unmop mn₁.2.unmop ≪≫
        MonoidalRightAction.actionHomLeftIso
          (MonoidalRightAction.actionHomLeftIso (αₗ mn₁.1 mn₂.1 x) mn₂.2.unmop ≪≫
            interchangeIso mn₁.1 (mn₂.1 ⊙ₗ x) mn₂.2.unmop)
          mn₁.2.unmop :=
  rfl

/-- Forward morphism of `actionAssocIso` for `envelopeLeftAction M N C`. -/
@[simp, grind =]
lemma envelopeLeftAction_actionAssocIso_hom (mn₁ mn₂ : M × Nᴹᵒᵖ) (x : C) :
    (αₗ mn₁ mn₂ x).hom =
      (αᵣ ((mn₁.1 ⊗ mn₂.1) ⊙ₗ x) mn₂.2.unmop mn₁.2.unmop).hom ≫
        (((αₗ mn₁.1 mn₂.1 x).hom ⊵ᵣ mn₂.2.unmop) ⊵ᵣ mn₁.2.unmop) ≫
        ((interchangeIso mn₁.1 (mn₂.1 ⊙ₗ x) mn₂.2.unmop).hom ⊵ᵣ mn₁.2.unmop) := by
  simp [envelopeLeftAction_actionAssocIso_def]

/-- Inverse morphism of `actionAssocIso` for `envelopeLeftAction M N C`. -/
@[simp, grind =]
lemma envelopeLeftAction_actionAssocIso_inv (mn₁ mn₂ : M × Nᴹᵒᵖ) (x : C) :
    (αₗ mn₁ mn₂ x).inv =
      ((interchangeIso mn₁.1 (mn₂.1 ⊙ₗ x) mn₂.2.unmop).inv ⊵ᵣ mn₁.2.unmop) ≫
        (((αₗ mn₁.1 mn₂.1 x).inv ⊵ᵣ mn₂.2.unmop) ⊵ᵣ mn₁.2.unmop) ≫
        (αᵣ ((mn₁.1 ⊗ mn₂.1) ⊙ₗ x) mn₂.2.unmop mn₁.2.unmop).inv := by
  simp [envelopeLeftAction_actionAssocIso_def]

end EnvelopeLeftActionLemmas

/-- Every monoidal category `C` carries a canonical two-sided left action of `C × Cᴹᵒᵖ` on itself
by sandwiching `(L, mop R) ⊙ₗ X = (L ⊗ X) ⊗ R`, obtained by specializing `envelopeLeftAction` to
`selfBiaction C`. -/
@[expose, instance_reducible]
def twoSidedSelfAction (C : Type*) [Category* C] [MonoidalCategory C] :
    MonoidalLeftAction (C × Cᴹᵒᵖ) C :=
  envelopeLeftAction C C C

/-- Definitional unfolding of `twoSidedSelfAction C` as `envelopeLeftAction C C C`. -/
lemma twoSidedSelfAction_def (C : Type*) [Category* C] [MonoidalCategory C] :
    twoSidedSelfAction C = envelopeLeftAction C C C :=
  rfl

section TwoSidedSelfActionLemmas

open _root_.CategoryTheory.Prod

attribute [local instance] twoSidedSelfAction

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Under `twoSidedSelfAction C`, `(L, mop R) ⊙ₗ X` evaluates to `(L ⊗ X) ⊗ R`. -/
@[grind =]
lemma twoSidedSelfAction_actionObj_mop (L R X : C) :
    (L, mop R) ⊙ₗ X = (L ⊗ X) ⊗ R :=
  rfl

/-- Under `twoSidedSelfAction C`, bifunctorial action of `f ×ₘ g.mop` on `h` evaluates to
`(f ⊗ₘ h) ⊗ₘ g`. -/
@[grind =]
lemma twoSidedSelfAction_actionHom_mop {L L' R R' X X' : C}
    (f : L ⟶ L') (g : R ⟶ R') (h : X ⟶ X') :
    (f ×ₘ g.mop) ⊙ₗₘ h = (f ⊗ₘ h) ⊗ₘ g :=
  rfl

/-- Under `twoSidedSelfAction C`, left morphism action `(f ×ₘ g.mop) ⊵ₗ X` evaluates to
`(f ▷ X) ⊗ₘ g`. -/
@[grind =]
lemma twoSidedSelfAction_actionHomLeft_mop {L L' R R' : C}
    (f : L ⟶ L') (g : R ⟶ R') (X : C) :
    (f ×ₘ g.mop) ⊵ₗ X = (f ▷ X) ⊗ₘ g :=
  rfl

/-- Under `twoSidedSelfAction C`, right morphism action `(L, mop R) ⊴ₗ h` evaluates to
`(L ◁ h) ▷ R`. -/
@[grind =]
lemma twoSidedSelfAction_actionHomRight_mop (L R : C) {X X' : C} (h : X ⟶ X') :
    (L, mop R) ⊴ₗ h = (L ◁ h) ▷ R :=
  rfl

/-- Forward morphism of `actionUnitIso` under `twoSidedSelfAction C`. -/
@[grind =]
lemma twoSidedSelfAction_actionUnitIso_hom (X : C) :
    (λₗ[C × Cᴹᵒᵖ] X).hom = (ρ_ (𝟙_ C ⊗ X)).hom ≫ (λ_ X).hom :=
  rfl

/-- Inverse morphism of `actionUnitIso` under `twoSidedSelfAction C`. -/
@[grind =]
lemma twoSidedSelfAction_actionUnitIso_inv (X : C) :
    (λₗ[C × Cᴹᵒᵖ] X).inv = (λ_ X).inv ≫ (ρ_ (𝟙_ C ⊗ X)).inv :=
  rfl

/-- Forward morphism of `actionAssocIso` on `((L₁, mop R₁), (L₂, mop R₂), X)` under
`twoSidedSelfAction C`. -/
@[grind =]
lemma twoSidedSelfAction_actionAssocIso_hom_mop (L₁ R₁ L₂ R₂ X : C) :
    (αₗ (L₁, mop R₁) (L₂, mop R₂) X).hom =
      (α_ ((L₁ ⊗ L₂) ⊗ X) R₂ R₁).inv ≫
        (((α_ L₁ L₂ X).hom ▷ R₂) ▷ R₁) ≫
        ((α_ L₁ (L₂ ⊗ X) R₂).hom ▷ R₁) := by
  simp

/-- Inverse morphism of `actionAssocIso` on `((L₁, mop R₁), (L₂, mop R₂), X)` under
`twoSidedSelfAction C`. -/
@[grind =]
lemma twoSidedSelfAction_actionAssocIso_inv_mop (L₁ R₁ L₂ R₂ X : C) :
    (αₗ (L₁, mop R₁) (L₂, mop R₂) X).inv =
      ((α_ L₁ (L₂ ⊗ X) R₂).inv ▷ R₁) ≫
        (((α_ L₁ L₂ X).inv ▷ R₂) ▷ R₁) ≫
        (α_ ((L₁ ⊗ L₂) ⊗ X) R₂ R₁).hom := by
  simp

end TwoSidedSelfActionLemmas

end EnvelopeLeftAction

end PaperLib.CategoryTheory.MonoidalCategory

end
