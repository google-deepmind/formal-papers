module

public import PaperLib.GroupTheory.GroupAction.GroupWithAction.Reduced
public import Mathlib.CategoryTheory.Yoneda

/-!
# Derived Actions, Semidirect Products, and Action Representability

Theory of **derived actions**, **split extensions**, **semidirect products**, and **action
representability** in $\mathbf{rGr}^\bullet$, following Borceux–Janelidze–Kelly and
Datuashvili–Şahan, all under standard Lean axioms:

- **Derived actions and simplified $\mathbf{rGr}^\bullet$ axioms**
  (`PaperLib.GroupWithAction.DerivedAction`,
  `PaperLib.GroupWithAction.DerivedAction.smul_eq_self`,
  `PaperLib.GroupWithAction.IsReducedDerivedActionTriple`,
  `PaperLib.GroupWithAction.DerivedAction.ofReducedLaws`,
  `PaperLib.GroupWithAction.isReducedDerivedActionTriple_iff`,
  `PaperLib.GroupWithAction.DerivedAction.comap`,
  `PaperLib.GroupWithAction.derivedActionFunctor`).
- **Split extensions and semidirect products** (`PaperLib.GroupWithAction.SplitExtension`,
  `PaperLib.GroupWithAction.SplitExtension.toDerivedAction`, `PaperLib.GroupWithAction.Semidirect`,
  `PaperLib.GroupWithAction.DerivedAction.toSplitExtension`,
  `PaperLib.GroupWithAction.SplitExtension.Hom`, `PaperLib.GroupWithAction.SplitExtension.Iso`,
  `PaperLib.GroupWithAction.SplExt`, `PaperLib.GroupWithAction.derivedActionEquivSplExt`,
  `PaperLib.GroupWithAction.SplitExtension.pullback`, `PaperLib.GroupWithAction.splExtFunctor`,
  `PaperLib.GroupWithAction.derivedActionFunctorIsoSplExtFunctor`).
- **Action representability and classifiers** (`PaperLib.GroupWithAction.DerivedAction.IsUniversal`,
  `PaperLib.GroupWithAction.ActionRepresenter`, `PaperLib.GroupWithAction.IsActionRepresentable`,
  `PaperLib.GroupWithAction.ActionPreservingHom`,
  `PaperLib.GroupWithAction.ActionPreservingEquiv`,
  `PaperLib.GroupWithAction.ActionRepresenter.uniqueEquiv`,
  `PaperLib.GroupWithAction.SplitExtension.IsUniversal`,
  `PaperLib.GroupWithAction.SplitExtensionClassifier`,
  `PaperLib.GroupWithAction.actionRepresenterEquivSplitExtensionClassifier`,
  `PaperLib.GroupWithAction.isActionRepresentable_iff_isRepresentable_splExtFunctor`,
  `PaperLib.GroupWithAction.ActionRepresenter.punit`,
  `PaperLib.GroupWithAction.isActionRepresentable_punit`).

## Main definitions

* `PaperLib.GroupWithAction.DerivedAction`, `PaperLib.GroupWithAction.IsReducedDerivedActionTriple`,
  `PaperLib.GroupWithAction.DerivedAction.ofReducedLaws`,
  `PaperLib.GroupWithAction.DerivedAction.trivial`, `PaperLib.GroupWithAction.DerivedAction.comap`,
  `PaperLib.GroupWithAction.derivedActionFunctor`.
* `PaperLib.GroupWithAction.SplitExtension`,
  `PaperLib.GroupWithAction.SplitExtension.toDerivedAction`, `PaperLib.GroupWithAction.Semidirect`,
  `PaperLib.GroupWithAction.DerivedAction.toSplitExtension`,
  `PaperLib.GroupWithAction.SplitExtension.Hom`, `PaperLib.GroupWithAction.SplitExtension.Iso`,
  `PaperLib.GroupWithAction.SplitExtension.canonicalIso`, `PaperLib.GroupWithAction.SplExt`,
  `PaperLib.GroupWithAction.derivedActionEquivSplExt`,
  `PaperLib.GroupWithAction.SplitExtension.pullback`, `PaperLib.GroupWithAction.splExtFunctor`,
  `PaperLib.GroupWithAction.derivedActionFunctorIsoSplExtFunctor`.
* `PaperLib.GroupWithAction.DerivedAction.IsUniversal`,
  `PaperLib.GroupWithAction.ActionRepresenter`, `PaperLib.GroupWithAction.IsActionRepresentable`,
  `PaperLib.GroupWithAction.ActionPreservingHom`,
  `PaperLib.GroupWithAction.ActionPreservingEquiv`,
  `PaperLib.GroupWithAction.ActionRepresenter.uniqueEquiv`,
  `PaperLib.GroupWithAction.SplitExtension.IsUniversal`,
  `PaperLib.GroupWithAction.SplitExtensionClassifier`,
  `PaperLib.GroupWithAction.actionRepresenterEquivSplitExtensionClassifier`,
  `PaperLib.GroupWithAction.ActionRepresenter.punit`.

## Main results

* `PaperLib.GroupWithAction.DerivedAction.smul_eq_self`,
  `PaperLib.GroupWithAction.isReducedDerivedActionTriple_iff`.
* `PaperLib.GroupWithAction.SplitExtension.Hom.bijective`,
  `PaperLib.GroupWithAction.SplitExtension.nonempty_iso_iff_toDerivedAction_eq`,
  `PaperLib.GroupWithAction.SplitExtension.toDerivedAction_pullback`.
* `PaperLib.GroupWithAction.ActionRepresenter.eq_uniqueEquiv`,
  `PaperLib.GroupWithAction.DerivedAction.isUniversal_toSplitExtension_iff`,
  `PaperLib.GroupWithAction.isActionRepresentable_iff_isRepresentable_derivedActionFunctor`,
  `PaperLib.GroupWithAction.isActionRepresentable_iff_isRepresentable_splExtFunctor`,
  `PaperLib.GroupWithAction.isActionRepresentable_punit`.

## References

* F. Borceux, G. Janelidze, and G. M. Kelly (2005), *Internal object actions*,
  Comment. Math. Univ. Carolin. **46** (2), 235–255.
* D. Bourn and G. Janelidze (1998), *Protomodularity, descent, and semidirect products*,
  Theory Appl. Categ., doi:10.70930/tac/mzzcbybd.
* T. Datuashvili and T. Şahan (2022a), *Actions and semi-direct products in categories of groups
  with action*, Hacet. J. Math. Stat., doi:10.15672/hujms.1028848.
* T. Datuashvili and T. Şahan (2022b), *Pentactions and action representability in the category of
  reduced groups with action*, Georgian Math. J., doi:10.1515/gmj-2022-2205.
* D. J. S. Robinson (1996), *A Course in the Theory of Groups*, 2nd ed., Grad. Texts in Math.
  **80**, Springer-Verlag, New York, doi:10.1007/978-1-4419-8594-1, ISBN 978-1-4612-6443-9.
* E. Riehl (2017), *Category Theory in Context*, Dover Publications, ISBN 048680903X.

## Tags

derived action, split extension, semidirect product, action representability,
reduced group with action
-/

public section

namespace PaperLib

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u

namespace GroupWithAction

/-! ### 1. Derived Actions, Collapse of the Additive Action, and Simplified Axioms -/

/-- A *derived action* of `B` on `A` in $\mathbf{rGr}^\bullet$ consists of maps `smul : B → A → A`,
`bAct : B → A → A`, and `aAct : A → B → A` satisfying the left additive action laws, the `A`-indexed
and `B`-indexed compatibility laws, `a^0 = a`, and the ten reduced compatibility laws. -/
@[ext]
structure DerivedAction (B A : Type*) [AddGroup B] [GroupWithAction B]
    [AddGroup A] [GroupWithAction A] where
  /-- The additive action `(b, a) ↦ b · a` of `B` on `A`. -/
  smul : B → A → A
  /-- The cross action `(b, a) ↦ b^a` of `A` on `B` landing in `A`. -/
  bAct : B → A → A
  /-- The right action `(a, b) ↦ a^b` of `B` on `A`. -/
  aAct : A → B → A
  /-- Left additive unitality `0 · a = a`. -/
  zero_smul (a : A) : smul 0 a = a
  /-- Left additive associativity `(b₁ + b₂) · a = b₁ · (b₂ · a)`. -/
  add_smul (b₁ b₂ : B) (a : A) : smul (b₁ + b₂) a = smul b₁ (smul b₂ a)
  /-- Left additive distributivity `b · (a₁ + a₂) = b · a₁ + b · a₂`. -/
  smul_add (b : B) (a₁ a₂ : A) : smul b (a₁ + a₂) = smul b a₁ + smul b a₂
  /-- Right `B`-action additivity `(a₁ + a₂)^b = a₁^b + a₂^b`. -/
  add_aAct (a₁ a₂ : A) (b : B) : aAct (a₁ + a₂) b = aAct a₁ b + aAct a₂ b
  /-- Compatibility `(b · a₁)^{a₂} + b^{a₂} = b^{a₂} + b · (a₁^{a₂})`. -/
  act_smul_add_bAct (b : B) (a₁ a₂ : A) :
    act (smul b a₁) a₂ + bAct b a₂ = bAct b a₂ + smul b (act a₁ a₂)
  /-- Cocycle law `b^{a₁ + a₂} = (b^{a₁})^{a₂} + b^{a₂}`. -/
  bAct_add (b : B) (a₁ a₂ : A) : bAct b (a₁ + a₂) = act (bAct b a₁) a₂ + bAct b a₂
  /-- Interchange `(a₁^b)^{a₂} = (a₁^{b · a₂})^b`. -/
  act_aAct (a₁ : A) (b : B) (a₂ : A) : act (aAct a₁ b) a₂ = aAct (act a₁ (smul b a₂)) b
  /-- Twisted additivity `(b₁ + b₂)^a = b₁^a + b₁ · (b₂^a)`. -/
  add_bAct (b₁ b₂ : B) (a : A) : bAct (b₁ + b₂) a = bAct b₁ a + smul b₁ (bAct b₂ a)
  /-- Equivariance `(b₁ · a)^{b₂} = (b₁^{b₂}) · (a^{b₂})`. -/
  aAct_smul (b₁ : B) (a : A) (b₂ : B) : aAct (smul b₁ a) b₂ = smul (act b₁ b₂) (aAct a b₂)
  /-- Right `B`-action associativity `a^{b₁ + b₂} = (a^{b₁})^{b₂}`. -/
  aAct_add (a : A) (b₁ b₂ : B) : aAct a (b₁ + b₂) = aAct (aAct a b₁) b₂
  /-- Compatibility `(b₁^{b₂})^a = (b₁^{b₂ · a})^{b₂}`. -/
  bAct_act (b₁ b₂ : B) (a : A) : bAct (act b₁ b₂) a = aAct (bAct b₁ (smul b₂ a)) b₂
  /-- Right unitality `a^0 = a`. -/
  aAct_zero (a : A) : aAct a 0 = a
  /-- Triviality `b · (a₁^{a₂}) = a₁^{a₂}` for `a₂ ≠ 0`. -/
  smul_act_of_ne_zero (b : B) (a₁ : A) {a₂ : A} (ha₂ : a₂ ≠ 0) : smul b (act a₁ a₂) = act a₁ a₂
  /-- Triviality `b₂ · (a^{b₁}) = a^{b₁}` for `b₁ ≠ 0`. -/
  smul_aAct_of_ne_zero (b₂ : B) (a : A) {b₁ : B} (hb₁ : b₁ ≠ 0) : smul b₂ (aAct a b₁) = aAct a b₁
  /-- Triviality `b₂ · (b₁^a) = b₁^a` for `a ≠ 0`. -/
  smul_bAct_of_ne_zero (b₂ b₁ : B) {a : A} (ha : a ≠ 0) : smul b₂ (bAct b₁ a) = bAct b₁ a
  /-- Triviality `(b₁^{b₂}) · a = a` for `b₂ ≠ 0`. -/
  act_smul_of_ne_zero (b₁ : B) {b₂ : B} (hb₂ : b₂ ≠ 0) (a : A) : smul (act b₁ b₂) a = a
  /-- Stabilization `a₁^{(a₂^b)} = a₁^{a₂}`. -/
  act_aAct_right (a₁ a₂ : A) (b : B) : act a₁ (aAct a₂ b) = act a₁ a₂
  /-- Triviality `a₁^{(b^{a₂})} = a₁`. -/
  act_bAct_right (a₁ : A) (b : B) (a₂ : A) : act a₁ (bAct b a₂) = a₁
  /-- Stabilization `b^{(a₁^{a₂})} = b^{a₁}`. -/
  bAct_act_right (b : B) (a₁ a₂ : A) : bAct b (act a₁ a₂) = bAct b a₁
  /-- Stabilization `a^{(b₁^{b₂})} = a^{b₁}`. -/
  aAct_act_right (a : A) (b₁ b₂ : B) : aAct a (act b₁ b₂) = aAct a b₁
  /-- Stabilization `b₁^{(a^{b₂})} = b₁^a`. -/
  bAct_aAct_right (b₁ : B) (a : A) (b₂ : B) : bAct b₁ (aAct a b₂) = bAct b₁ a
  /-- Vanishing `b₁^{(b₂^a)} = 0`. -/
  bAct_bAct_right (b₁ b₂ : B) (a : A) : bAct b₁ (bAct b₂ a) = 0

attribute [simp, grind =] DerivedAction.add_aAct DerivedAction.bAct_add DerivedAction.aAct_add
  DerivedAction.aAct_zero DerivedAction.act_aAct_right DerivedAction.act_bAct_right
  DerivedAction.bAct_act_right DerivedAction.aAct_act_right DerivedAction.bAct_aAct_right
  DerivedAction.bAct_bAct_right

namespace DerivedAction
section BasicAndComap
variable {B'' B' B A : Type*} [AddGroup B''] [GroupWithAction B'']
  [AddGroup B'] [GroupWithAction B'] [AddGroup B] [GroupWithAction B]
  [AddGroup A] [GroupWithAction A]

/-- Every element of `B` fixes `0 : A` under `smul`. -/
lemma smul_zero (ξ : DerivedAction B A) (b : B) : ξ.smul b 0 = 0 :=
  add_left_cancel (a := ξ.smul b 0) (by rw [← ξ.smul_add, zero_add, add_zero])

/-- Unconditional collapse of the additive action in any `DerivedAction`: `ξ.smul b a = a`. -/
@[simp, grind =] theorem smul_eq_self (ξ : DerivedAction B A) (b : B) (a : A) : ξ.smul b a = a := by
  by_cases h : ∃ y : A, y ≠ 0
  · obtain ⟨y, hy⟩ := h; rw [← act_dualAct_cancel y a, ξ.smul_act_of_ne_zero b (dualAct y a) hy]
  · have ha : a = 0 := by by_contra hne; exact h ⟨a, hne⟩
    rw [ha, ξ.smul_zero]

/-- Vanishing `0^a = 0` for `bAct` in the first argument. -/
@[simp, grind =] theorem zero_bAct (ξ : DerivedAction B A) (a : A) : ξ.bAct 0 a = 0 :=
  add_left_cancel (a := ξ.bAct 0 a) (by
    have h := ξ.add_bAct 0 0 a; rw [zero_add, ξ.zero_smul] at h
    exact h.symm.trans (add_zero _).symm)

/-- Vanishing `b^0 = 0` for `bAct` in the second argument. -/
@[simp, grind =] theorem bAct_zero (ξ : DerivedAction B A) (b : B) : ξ.bAct b 0 = 0 :=
  add_left_cancel (a := ξ.bAct b 0) (by
    have h := ξ.bAct_add b 0 0; rw [zero_add, act_zero] at h
    exact h.symm.trans (add_zero _).symm)

/-- Vanishing `0^b = 0` for `aAct` in the first argument. -/
@[simp, grind =] theorem zero_aAct (ξ : DerivedAction B A) (b : B) : ξ.aAct 0 b = 0 :=
  add_left_cancel (a := ξ.aAct 0 b) (by rw [← ξ.add_aAct, zero_add, add_zero])

/-- `aAct` commutes with negation in `A`: `(-a)^b = -(a^b)`. -/
@[simp, grind =] theorem neg_aAct (ξ : DerivedAction B A) (a : A) (b : B) :
    ξ.aAct (-a) b = -ξ.aAct a b :=
  eq_neg_of_add_eq_zero_left (by rw [← ξ.add_aAct, neg_add_cancel, ξ.zero_aAct])

@[simp, grind =] lemma aAct_neg_cancel (ξ : DerivedAction B A) (a : A) (b : B) :
    ξ.aAct (ξ.aAct a b) (-b) = a := by rw [← ξ.aAct_add, add_neg_cancel, ξ.aAct_zero]

lemma aAct_injective (ξ : DerivedAction B A) (b : B) :
    Function.Injective (fun a : A ↦ ξ.aAct a b) :=
  fun _ _ heq ↦ by simpa [aAct_neg_cancel] using congrArg (fun x ↦ ξ.aAct x (-b)) heq

lemma act_aAct_eq (ξ : DerivedAction B A) (a₁ : A) (b : B) (a₂ : A) :
    act (ξ.aAct a₁ b) a₂ = ξ.aAct (act a₁ a₂) b := by simpa using ξ.act_aAct a₁ b a₂

lemma add_bAct_eq (ξ : DerivedAction B A) (b₁ b₂ : B) (a : A) :
    ξ.bAct (b₁ + b₂) a = ξ.bAct b₁ a + ξ.bAct b₂ a := by simpa using ξ.add_bAct b₁ b₂ a

lemma bAct_act_eq (ξ : DerivedAction B A) (b₁ b₂ : B) (a : A) :
    ξ.bAct (act b₁ b₂) a = ξ.aAct (ξ.bAct b₁ a) b₂ := by simpa using ξ.bAct_act b₁ b₂ a

/-- Two derived actions are equal iff they agree on `bAct` and `aAct`. -/
theorem ext_bAct_aAct {ξ₁ ξ₂ : DerivedAction B A}
    (hb : ∀ (b : B) (a : A), ξ₁.bAct b a = ξ₂.bAct b a)
    (ha : ∀ (a : A) (b : B), ξ₁.aAct a b = ξ₂.aAct a b) : ξ₁ = ξ₂ :=
  DerivedAction.ext
    (funext₂ fun b a ↦ by rw [ξ₁.smul_eq_self, ξ₂.smul_eq_self]) (funext₂ hb) (funext₂ ha)

/-- The trivial derived action `(b · a = a, b^a = 0, a^b = a)` of `B` on `A`. -/
@[expose] def trivial : DerivedAction B A where
  smul _ a := a; bAct _ _ := 0; aAct a _ := a
  zero_smul _ := rfl; add_smul _ _ _ := rfl; smul_add _ _ _ := rfl; add_aAct _ _ _ := rfl
  act_smul_add_bAct _ _ _ := by rw [add_zero, zero_add]
  bAct_add _ _ _ := by rw [zero_act, zero_add]
  act_aAct _ _ _ := rfl; add_bAct _ _ _ := (add_zero 0).symm
  aAct_smul _ _ _ := rfl; aAct_add _ _ _ := rfl; bAct_act _ _ _ := rfl; aAct_zero _ := rfl
  smul_act_of_ne_zero _ _ {_} _ := rfl; smul_aAct_of_ne_zero _ _ {_} _ := rfl
  smul_bAct_of_ne_zero _ _ {_} _ := rfl; act_smul_of_ne_zero _ {_} _ _ := rfl
  act_aAct_right _ _ _ := rfl; act_bAct_right a₁ _ _ := act_zero a₁
  bAct_act_right _ _ _ := rfl; aAct_act_right _ _ _ := rfl
  bAct_aAct_right _ _ _ := rfl; bAct_bAct_right _ _ _ := rfl

/-- `Zero` instance on `DerivedAction B A` given by `DerivedAction.trivial`. -/
instance instZero : Zero (DerivedAction B A) := ⟨trivial⟩

/-- `Inhabited` instance on `DerivedAction B A` via `0`. -/
instance instInhabited : Inhabited (DerivedAction B A) := ⟨0⟩

@[simp, grind =] lemma trivial_bAct (b : B) (a : A) :
    (trivial : DerivedAction B A).bAct b a = 0 := rfl

@[simp, grind =] lemma trivial_aAct (a : A) (b : B) :
    (trivial : DerivedAction B A).aAct a b = a := rfl

@[simp, grind =] lemma zero_bAct_apply (b : B) (a : A) : (0 : DerivedAction B A).bAct b a = 0 := rfl

@[simp, grind =] lemma zero_aAct_apply (a : A) (b : B) : (0 : DerivedAction B A).aAct a b = a := rfl

/-- Pullback `f^*(\xi)` of `ξ : DerivedAction B A` along `f : GroupWithActionHom B' B`. -/
@[expose] def comap (f : GroupWithActionHom B' B) (ξ : DerivedAction B A) :
    DerivedAction B' A where
  smul b' a := ξ.smul (f b') a; bAct b' a := ξ.bAct (f b') a; aAct a b' := ξ.aAct a (f b')
  zero_smul a := by rw [map_zero, ξ.zero_smul]
  add_smul _ _ a := by rw [map_add, ξ.add_smul]
  smul_add b' a₁ a₂ := ξ.smul_add (f b') a₁ a₂; add_aAct a₁ a₂ b' := ξ.add_aAct a₁ a₂ (f b')
  act_smul_add_bAct b' a₁ a₂ := ξ.act_smul_add_bAct (f b') a₁ a₂
  bAct_add b' a₁ a₂ := ξ.bAct_add (f b') a₁ a₂; act_aAct a₁ b' a₂ := ξ.act_aAct a₁ (f b') a₂
  add_bAct _ _ a := by rw [map_add, ξ.add_bAct]
  aAct_smul _ a _ := by rw [map_groupWithAction_act, ξ.aAct_smul]
  aAct_add a _ _ := by rw [map_add, ξ.aAct_add]
  bAct_act _ _ a := by rw [map_groupWithAction_act, ξ.bAct_act]
  aAct_zero a := by rw [map_zero, ξ.aAct_zero]
  smul_act_of_ne_zero b' a₁ {_} ha₂ := ξ.smul_act_of_ne_zero (f b') a₁ ha₂
  smul_aAct_of_ne_zero b₂' a {b₁'} _ := ξ.smul_eq_self (f b₂') (ξ.aAct a (f b₁'))
  smul_bAct_of_ne_zero b₂' b₁' {_} ha := ξ.smul_bAct_of_ne_zero (f b₂') (f b₁') ha
  act_smul_of_ne_zero b₁' {b₂'} _ a := ξ.smul_eq_self (f (act b₁' b₂')) a
  act_aAct_right a₁ a₂ b' := ξ.act_aAct_right a₁ a₂ (f b')
  act_bAct_right a₁ b' a₂ := ξ.act_bAct_right a₁ (f b') a₂
  bAct_act_right b' a₁ a₂ := ξ.bAct_act_right (f b') a₁ a₂
  aAct_act_right a _ _ := by rw [map_groupWithAction_act, ξ.aAct_act_right]
  bAct_aAct_right b₁' a b₂' := ξ.bAct_aAct_right (f b₁') a (f b₂')
  bAct_bAct_right b₁' b₂' a := ξ.bAct_bAct_right (f b₁') (f b₂') a

lemma comap_smul (f : GroupWithActionHom B' B) (ξ : DerivedAction B A) (b' : B') (a : A) :
    (ξ.comap f).smul b' a = ξ.smul (f b') a := rfl

@[simp, grind =] lemma comap_bAct (f : GroupWithActionHom B' B) (ξ : DerivedAction B A)
    (b' : B') (a : A) : (ξ.comap f).bAct b' a = ξ.bAct (f b') a := rfl

@[simp, grind =] lemma comap_aAct (f : GroupWithActionHom B' B) (ξ : DerivedAction B A)
    (a : A) (b' : B') : (ξ.comap f).aAct a b' = ξ.aAct a (f b') := rfl

@[simp, grind =] lemma comap_id (ξ : DerivedAction B A) :
    ξ.comap (GroupWithActionHom.id B) = ξ := by ext <;> rfl

@[simp, grind =] lemma comap_comp (f : GroupWithActionHom B' B) (g : GroupWithActionHom B'' B')
    (ξ : DerivedAction B A) : ξ.comap (f.comp g) = (ξ.comap f).comap g := by ext <;> rfl

end BasicAndComap
end DerivedAction

/-- Simplified Datuashvili–Şahan equational characterization of a derived action triple
`(smul, bAct, aAct)` when `A` is a reduced group with action. -/
structure IsReducedDerivedActionTriple {B A : Type*} [AddGroup B] [GroupWithAction B]
    [AddGroup A] [GroupWithAction A]
    (smul : B → A → A) (bAct : B → A → A) (aAct : A → B → A) : Prop where
  /-- Left additive unitality `0 · a = a`. -/
  zero_smul (a : A) : smul 0 a = a
  /-- Left additive associativity `(b₁ + b₂) · a = b₁ · (b₂ · a)`. -/
  add_smul (b₁ b₂ : B) (a : A) : smul (b₁ + b₂) a = smul b₁ (smul b₂ a)
  /-- Left additive distributivity `b · (a₁ + a₂) = b · a₁ + b · a₂`. -/
  smul_add (b : B) (a₁ a₂ : A) : smul b (a₁ + a₂) = smul b a₁ + smul b a₂
  /-- Condition `(1_A)`: `(a + a')^b = a^b + a'^b`. -/
  add_aAct (a a' : A) (b : B) : aAct (a + a') b = aAct a b + aAct a' b
  /-- Condition `(2_A)`: `(b + b')^a = b^a + b · (b'^a)`. -/
  add_bAct (b b' : B) (a : A) : bAct (b + b') a = bAct b a + smul b (bAct b' a)
  /-- Condition `(3_A)`: `(b · a)^{a'} = a^{a'}` for `a' ≠ 0`. -/
  act_smul_of_ne_zero_right (b : B) (a : A) {a' : A} (ha' : a' ≠ 0) : act (smul b a) a' = act a a'
  /-- Condition `(4_A)`: `(b · a)^{b'} = a^{b'}`. -/
  aAct_smul_eq (b : B) (a : A) (b' : B) : aAct (smul b a) b' = aAct a b'
  /-- Condition `(1_B)`: `b^{a + a'} = (b^a)^{a'} + b^{a'}`. -/
  bAct_add (b : B) (a a' : A) : bAct b (a + a') = act (bAct b a) a' + bAct b a'
  /-- Condition `(2_B)`: `a^{b + b'} = (a^b)^{b'}`. -/
  aAct_add (a : A) (b b' : B) : aAct a (b + b') = aAct (aAct a b) b'
  /-- Condition `(3_B)`: `(a^{b · a'})^b = (a^b)^{a'}`. -/
  aAct_act_smul (a : A) (b : B) (a' : A) : aAct (act a (smul b a')) b = act (aAct a b) a'
  /-- Condition `(4_B)`: `(b^{b' · a})^{b'} = (b^{b'})^a`. -/
  aAct_bAct_smul (b b' : B) (a : A) : aAct (bAct b (smul b' a)) b' = bAct (act b b') a
  /-- Right unitality `a^0 = a`. -/
  aAct_zero (a : A) : aAct a 0 = a
  /-- Condition `a_1`: `b · (a^{a'}) = a^{a'}` for `a' ≠ 0`. -/
  smul_act_of_ne_zero (b : B) (a : A) {a' : A} (ha' : a' ≠ 0) : smul b (act a a') = act a a'
  /-- Condition `a_2`: `b · (a^{b'}) = a^{b'}` for `b' ≠ 0`. -/
  smul_aAct_of_ne_zero (b : B) (a : A) {b' : B} (hb' : b' ≠ 0) : smul b (aAct a b') = aAct a b'
  /-- Condition `a_3`: `(b^{b'}) · a = a` for `b' ≠ 0`. -/
  act_smul_of_ne_zero (b : B) {b' : B} (hb' : b' ≠ 0) (a : A) : smul (act b b') a = a
  /-- Condition `a_4`: `b^{(a^{a'})} = b^a`. -/
  bAct_act_right (b : B) (a a' : A) : bAct b (act a a') = bAct b a
  /-- Condition `a_5`: `a^{(b^{b'})} = a^b`. -/
  aAct_act_right (a : A) (b b' : B) : aAct a (act b b') = aAct a b
  /-- Condition `a_6`: `a^b + a' = a' + a^b` for `b ≠ 0`. -/
  aAct_add_comm_of_ne_zero (a : A) {b : B} (hb : b ≠ 0) (a' : A) : aAct a b + a' = a' + aAct a b
  /-- Condition `a_7`: `a^{(a'^b)} = a^{a'}`. -/
  act_aAct_right (a a' : A) (b : B) : act a (aAct a' b) = act a a'
  /-- Condition `a_8`: `a^{(b^{a'})} = a` for `a' ≠ 0`. -/
  act_bAct_of_ne_zero (a : A) (b : B) {a' : A} (ha' : a' ≠ 0) : act a (bAct b a') = a
  /-- Condition `a_9`: `b^{(b'^a)} = 0`. -/
  bAct_bAct_right (b b' : B) (a : A) : bAct b (bAct b' a) = 0
  /-- Condition `a_{10}`: `b^{(a^{b'})} = b^a`. -/
  bAct_aAct_right (b : B) (a : A) (b' : B) : bAct b (aAct a b') = bAct b a

section ReducedCharacterization
variable {B A : Type*} [AddGroup B] [GroupWithAction B]
  [AddGroup A] [GroupWithAction A] [IsReducedGroupWithAction A]

/-- Every `DerivedAction B A` into a reduced `A` satisfies `IsReducedDerivedActionTriple`. -/
theorem DerivedAction.isReducedDerivedActionTriple (ξ : DerivedAction B A) :
    IsReducedDerivedActionTriple ξ.smul ξ.bAct ξ.aAct where
  zero_smul := ξ.zero_smul; add_smul := ξ.add_smul; smul_add := ξ.smul_add
  add_aAct := ξ.add_aAct; add_bAct := ξ.add_bAct
  act_smul_of_ne_zero_right b a {_} _ := by rw [ξ.smul_eq_self]
  aAct_smul_eq b a b' := by rw [ξ.smul_eq_self]
  bAct_add := ξ.bAct_add; aAct_add := ξ.aAct_add
  aAct_act_smul a b a' := (ξ.act_aAct a b a').symm
  aAct_bAct_smul b b' a := (ξ.bAct_act b b' a).symm; aAct_zero := ξ.aAct_zero
  smul_act_of_ne_zero := ξ.smul_act_of_ne_zero; smul_aAct_of_ne_zero := ξ.smul_aAct_of_ne_zero
  act_smul_of_ne_zero := ξ.act_smul_of_ne_zero; bAct_act_right := ξ.bAct_act_right
  aAct_act_right := ξ.aAct_act_right
  aAct_add_comm_of_ne_zero a {_} _ a' := IsReducedGroupWithAction.add_comm (ξ.aAct a _) a'
  act_aAct_right := ξ.act_aAct_right; act_bAct_of_ne_zero a b {_} _ := ξ.act_bAct_right a b _
  bAct_bAct_right := ξ.bAct_bAct_right; bAct_aAct_right := ξ.bAct_aAct_right

/-- Construct a `DerivedAction B A` into a reduced `A` from `IsReducedDerivedActionTriple`. -/
def DerivedAction.ofReducedLaws {smul : B → A → A} {bAct : B → A → A} {aAct : A → B → A}
    (h : IsReducedDerivedActionTriple smul bAct aAct) : DerivedAction B A :=
  have hsmul0 (b : B) : smul b 0 = 0 :=
    add_left_cancel (a := smul b 0) (by rw [← h.smul_add, zero_add, add_zero])
  have hsmul (b : B) (a : A) : smul b a = a := by
    by_cases hne : ∃ y : A, y ≠ 0
    · obtain ⟨y, hy⟩ := hne; rw [← act_dualAct_cancel y a, h.smul_act_of_ne_zero b (dualAct y a) hy]
    · have ha : a = 0 := by by_contra ha0; exact hne ⟨a, ha0⟩
      rw [ha, hsmul0]
  have hbAct0 (b : B) : bAct b 0 = 0 :=
    add_left_cancel (a := bAct b 0) (by
      have hb := h.bAct_add b 0 0; rw [zero_add, act_zero] at hb
      exact hb.symm.trans (add_zero _).symm)
  { smul := smul, bAct := bAct, aAct := aAct
    zero_smul := h.zero_smul, add_smul := h.add_smul, smul_add := h.smul_add, add_aAct := h.add_aAct
    act_smul_add_bAct := fun b a₁ a₂ ↦ by
      rw [hsmul b a₁, hsmul b (act a₁ a₂)]; exact IsReducedGroupWithAction.add_comm _ _
    bAct_add := h.bAct_add, act_aAct := fun a₁ b a₂ ↦ (h.aAct_act_smul a₁ b a₂).symm
    add_bAct := h.add_bAct, aAct_smul := fun _ _ _ ↦ by rw [h.aAct_smul_eq, hsmul]
    aAct_add := h.aAct_add, bAct_act := fun b₁ b₂ a ↦ (h.aAct_bAct_smul b₁ b₂ a).symm
    aAct_zero := h.aAct_zero, smul_act_of_ne_zero := h.smul_act_of_ne_zero
    smul_aAct_of_ne_zero := h.smul_aAct_of_ne_zero
    smul_bAct_of_ne_zero := fun b₂ b₁ {a} _ ↦ hsmul b₂ (bAct b₁ a)
    act_smul_of_ne_zero := h.act_smul_of_ne_zero, act_aAct_right := h.act_aAct_right
    act_bAct_right := fun a₁ b a₂ ↦ by
      by_cases ha₂ : a₂ = 0; · rw [ha₂, hbAct0, act_zero]
      · exact h.act_bAct_of_ne_zero a₁ b ha₂
    bAct_act_right := h.bAct_act_right, aAct_act_right := h.aAct_act_right
    bAct_aAct_right := h.bAct_aAct_right, bAct_bAct_right := h.bAct_bAct_right }

/-- Equivalence of `IsReducedDerivedActionTriple` and `DerivedAction B A` for reduced `A`. -/
@[grind =] theorem isReducedDerivedActionTriple_iff (smul : B → A → A) (bAct : B → A → A)
    (aAct : A → B → A) :
    IsReducedDerivedActionTriple smul bAct aAct ↔
      ∃ ξ : DerivedAction B A, ξ.smul = smul ∧ ξ.bAct = bAct ∧ ξ.aAct = aAct :=
  ⟨fun h ↦ ⟨DerivedAction.ofReducedLaws h, rfl, rfl, rfl⟩,
   by rintro ⟨ξ, rfl, rfl, rfl⟩; exact ξ.isReducedDerivedActionTriple⟩
end ReducedCharacterization

/-- Contravariant functor $\mathrm{DerAct}(-, A) : (\mathbf{rGr}^\bullet)^{\mathrm{op}} \to
\mathbf{Set}$. -/
@[expose] def derivedActionFunctor (A : ReducedGrpWithActionCat.{u}) :
    ReducedGrpWithActionCat.{u}ᵒᵖ ⥤ Type u where
  obj B := DerivedAction (B.unop : ReducedGrpWithActionCat.{u}) A
  map {X _} f := TypeCat.ofHom fun (ξ : DerivedAction (X.unop : ReducedGrpWithActionCat.{u}) A) ↦
    ξ.comap f.unop.hom
  map_id X := TypeCat.Hom.ext (DFunLike.ext _ _
    fun (ξ : DerivedAction (X.unop : ReducedGrpWithActionCat.{u}) A) ↦ ξ.comap_id)
  map_comp {X _ _} f g := TypeCat.Hom.ext (DFunLike.ext _ _
    fun (ξ : DerivedAction (X.unop : ReducedGrpWithActionCat.{u}) A) ↦
      ξ.comap_comp f.unop.hom g.unop.hom)

@[grind =] lemma derivedActionFunctor_obj (A B : ReducedGrpWithActionCat.{u}) :
    (derivedActionFunctor A).obj (op B) = DerivedAction B A := rfl

@[simp, grind =] lemma derivedActionFunctor_map_apply (A : ReducedGrpWithActionCat.{u})
    {B' B : ReducedGrpWithActionCat.{u}} (f : B' ⟶ B) (ξ : DerivedAction B A) :
    (derivedActionFunctor A).map f.op ξ = ξ.comap f.hom := rfl

/-! ### 2. Split Extensions and Semidirect Products in $\mathbf{rGr}^\bullet$ -/

/-- A *split extension* `0 → A → extObj ⇄ B → 0` in $\mathbf{rGr}^\bullet$. -/
structure SplitExtension (B A : Type u) [AddGroup B] [GroupWithAction B]
    [IsReducedGroupWithAction B] [AddGroup A] [GroupWithAction A]
    [IsReducedGroupWithAction A] where
  /-- The extension object `E` in `ReducedGrpWithActionCat`. -/
  extObj : ReducedGrpWithActionCat.{u}
  /-- The kernel inclusion morphism `i : A → E`. -/
  inl : GroupWithActionHom A extObj
  /-- The projection morphism `p : E → B`. -/
  proj : GroupWithActionHom extObj B
  /-- The splitting morphism `j : B → E`. -/
  sectionHom : GroupWithActionHom B extObj
  /-- Composite `proj ∘ inl = 0`. -/
  proj_comp_inl : proj.comp inl = 0
  /-- Injectivity of `inl`. -/
  inl_injective : Function.Injective inl
  /-- Exactness at `extObj`: `ker(proj) ⊆ im(inl)`. -/
  exact_ker (e : extObj) : proj e = 0 → ∃ a : A, inl a = e
  /-- Splitting identity `proj ∘ sectionHom = id_B`. -/
  proj_comp_sectionHom : proj.comp sectionHom = GroupWithActionHom.id B

namespace SplitExtension
section InducedAndKernel
variable {B A : Type u} [AddGroup B] [GroupWithAction B] [IsReducedGroupWithAction B]
  [AddGroup A] [GroupWithAction A] [IsReducedGroupWithAction A]

@[simp, grind =] lemma proj_inl_apply (S : SplitExtension B A) (a : A) : S.proj (S.inl a) = 0 :=
  DFunLike.congr_fun S.proj_comp_inl a

@[simp, grind =] lemma proj_sectionHom_apply (S : SplitExtension B A) (b : B) :
    S.proj (S.sectionHom b) = b := DFunLike.congr_fun S.proj_comp_sectionHom b

/-- `S.inl` packaged as a morphism in `ReducedGrpWithActionCat`. -/
@[expose] def inlCat (S : SplitExtension B A) : ReducedGrpWithActionCat.of A ⟶ S.extObj := ⟨S.inl⟩

/-- `S.proj` packaged as a morphism in `ReducedGrpWithActionCat`. -/
@[expose] def projCat (S : SplitExtension B A) : S.extObj ⟶ ReducedGrpWithActionCat.of B :=
  ⟨S.proj⟩

lemma inlCat_comp_projCat (S : SplitExtension B A) : S.inlCat ≫ S.projCat = 0 :=
  ReducedGrpWithActionCat.hom_ext S.proj_comp_inl

/-- Every `SplitExtension B A` exhibits `S.inlCat` as a categorical kernel of `S.projCat`. -/
noncomputable def isLimitKernelFork (S : SplitExtension B A) :
    IsLimit (KernelFork.ofι S.inlCat S.inlCat_comp_projCat) :=
  ReducedGrpWithActionCat.isLimitKernelForkOfExact S.inlCat S.projCat S.inlCat_comp_projCat
    S.inl_injective S.exact_ker

/-- Construct a `SplitExtension B A` from a categorical kernel fork and splitting. -/
def ofIsLimitKernelFork {extObj : ReducedGrpWithActionCat.{u}}
    (i : ReducedGrpWithActionCat.of A ⟶ extObj) (p : extObj ⟶ ReducedGrpWithActionCat.of B)
    (j : ReducedGrpWithActionCat.of B ⟶ extObj) (w : i ≫ p = 0)
    (hk : IsLimit (KernelFork.ofι i w))
    (hsec : j ≫ p = 𝟙 (ReducedGrpWithActionCat.of B)) : SplitExtension B A :=
  have hex := (ReducedGrpWithActionCat.nonempty_isLimit_kernelFork_iff i p w).mp ⟨hk⟩
  ⟨extObj, i.hom, p.hom, j.hom, congrArg ReducedGrpWithActionCat.Hom.hom w, hex.1, hex.2,
   congrArg ReducedGrpWithActionCat.Hom.hom hsec⟩

lemma proj_conj_eq_zero (S : SplitExtension B A) (b : B) (a : A) :
    S.proj (S.sectionHom b + S.inl a - S.sectionHom b) = 0 := by
  rw [map_sub, map_add, S.proj_sectionHom_apply, S.proj_inl_apply, add_zero, sub_self]

lemma proj_act_sub_eq_zero (S : SplitExtension B A) (b : B) (a : A) :
    S.proj (act (S.sectionHom b) (S.inl a) - S.sectionHom b) = 0 := by
  rw [map_sub, map_groupWithAction_act, S.proj_sectionHom_apply, S.proj_inl_apply, act_zero,
    sub_self]

lemma proj_act_inl_eq_zero (S : SplitExtension B A) (a : A) (b : B) :
    S.proj (act (S.inl a) (S.sectionHom b)) = 0 := by
  rw [map_groupWithAction_act, S.proj_inl_apply, zero_act]

/-- The derived action `ξ(S) : DerivedAction B A` induced by a split extension `S`. -/
noncomputable def toDerivedAction (S : SplitExtension B A) : DerivedAction B A :=
  let smulFun (b : B) (a : A) : A := (S.exact_ker _ (S.proj_conj_eq_zero b a)).choose
  let bActFun (b : B) (a : A) : A := (S.exact_ker _ (S.proj_act_sub_eq_zero b a)).choose
  let aActFun (a : A) (b : B) : A := (S.exact_ker _ (S.proj_act_inl_eq_zero a b)).choose
  have hsmul_inl (b : B) (a : A) := (S.exact_ker _ (S.proj_conj_eq_zero b a)).choose_spec
  have hbAct_sec (b : B) (a : A) :
      act (S.sectionHom b) (S.inl a) = S.inl (bActFun b a) + S.sectionHom b := by
    rw [(S.exact_ker _ (S.proj_act_sub_eq_zero b a)).choose_spec, sub_add_cancel]
  have haAct_inl (a : A) (b : B) := (S.exact_ker _ (S.proj_act_inl_eq_zero a b)).choose_spec
  have hsmul_eq (b : B) (a : A) : smulFun b a = a := S.inl_injective <| by
    rw [hsmul_inl, IsReducedGroupWithAction.add_comm (S.sectionHom b) (S.inl a),
      add_sub_cancel_right]
  have haAct_add (a : A) (b₁ b₂ : B) : aActFun a (b₁ + b₂) = aActFun (aActFun a b₁) b₂ :=
    S.inl_injective <| by rw [haAct_inl, map_add, act_add, ← haAct_inl, ← haAct_inl]
  have haAct_zero (a : A) : aActFun a 0 = a :=
    S.inl_injective (by rw [haAct_inl, map_zero, act_zero])
  have haAct_inj (b : B) : Function.Injective (fun a : A ↦ aActFun a b) := fun _ _ hx ↦ by
    simpa only [← haAct_add, add_neg_cancel, haAct_zero] using congrArg (fun z ↦ aActFun z (-b)) hx
  { smul := smulFun, bAct := bActFun, aAct := aActFun
    zero_smul := fun a ↦ hsmul_eq 0 a
    add_smul := fun _ _ _ ↦ by rw [hsmul_eq, hsmul_eq, hsmul_eq]
    smul_add := fun _ _ _ ↦ by rw [hsmul_eq, hsmul_eq, hsmul_eq]
    add_aAct := fun _ _ _ ↦ S.inl_injective <| by
      rw [haAct_inl, map_add, add_act, map_add, haAct_inl, haAct_inl]
    act_smul_add_bAct := fun _ _ _ ↦ by
      rw [hsmul_eq, hsmul_eq]; exact IsReducedGroupWithAction.add_comm _ _
    bAct_add := fun b _ _ ↦ S.inl_injective <| add_right_cancel (b := S.sectionHom b) <| by
      rw [← hbAct_sec, map_add, act_add, hbAct_sec, add_act, ← map_groupWithAction_act, hbAct_sec,
        ← add_assoc, ← map_add]
    act_aAct := fun _ b a₂ ↦ S.inl_injective <| by
      rw [hsmul_eq, map_groupWithAction_act, haAct_inl, ← act_add,
        IsReducedGroupWithAction.add_comm (S.sectionHom b) (S.inl a₂), act_add,
        ← map_groupWithAction_act, haAct_inl]
    add_bAct := fun b₁ b₂ a ↦
        S.inl_injective <| add_right_cancel (b := S.sectionHom (b₁ + b₂)) <| by
      rw [hsmul_eq, ← hbAct_sec, map_add S.sectionHom, add_act, hbAct_sec, hbAct_sec, map_add S.inl,
        add_assoc, ← add_assoc (S.sectionHom b₁),
        IsReducedGroupWithAction.add_comm (S.sectionHom b₁) (S.inl (bActFun b₂ a)),
        add_assoc, ← add_assoc]
    aAct_smul := fun _ _ _ ↦ by rw [hsmul_eq, hsmul_eq], aAct_add := haAct_add
    bAct_act := fun b₁ b₂ a ↦
        S.inl_injective <| add_right_cancel (b := S.sectionHom (act b₁ b₂)) <| by
      rw [hsmul_eq, ← hbAct_sec, map_groupWithAction_act S.sectionHom, ← act_add,
        IsReducedGroupWithAction.add_comm (S.sectionHom b₂) (S.inl a), act_add, hbAct_sec,
        add_act, ← haAct_inl]
    aAct_zero := haAct_zero
    smul_act_of_ne_zero := fun b a₁ {_} _ ↦ hsmul_eq b (act a₁ _)
    smul_aAct_of_ne_zero := fun b₂ a {_} _ ↦ hsmul_eq b₂ (aActFun a _)
    smul_bAct_of_ne_zero := fun b₂ b₁ {_} _ ↦ hsmul_eq b₂ (bActFun b₁ _)
    act_smul_of_ne_zero := fun b₁ {_} _ a ↦ hsmul_eq (act b₁ _) a
    act_aAct_right := fun _ _ _ ↦ S.inl_injective <| by
      rw [map_groupWithAction_act, haAct_inl, act_act_self, ← map_groupWithAction_act]
    act_bAct_right := fun _ b _ ↦ haAct_inj b <| S.inl_injective <| by
      dsimp only
      rw [haAct_inl, map_groupWithAction_act, ← act_add, ← hbAct_sec, act_act_self, ← haAct_inl]
    bAct_act_right := fun b _ _ ↦ S.inl_injective <| add_right_cancel (b := S.sectionHom b) <| by
      rw [← hbAct_sec, map_groupWithAction_act, act_act_self, hbAct_sec]
    aAct_act_right := fun _ _ _ ↦ S.inl_injective <| by
      rw [haAct_inl, map_groupWithAction_act, act_act_self, ← haAct_inl]
    bAct_aAct_right := fun b₁ _ _ ↦ S.inl_injective <| add_right_cancel (b := S.sectionHom b₁) <| by
      rw [← hbAct_sec, haAct_inl, act_act_self, hbAct_sec]
    bAct_bAct_right := fun b₁ b₂ a ↦ haAct_inj b₂ <| S.inl_injective <|
        add_right_cancel (b := S.sectionHom (act b₁ b₂)) <| by
      have h0 : aActFun 0 b₂ = 0 := S.inl_injective (by rw [haAct_inl, map_zero, zero_act])
      dsimp only; rw [h0, map_zero, zero_add, haAct_inl, map_groupWithAction_act S.sectionHom,
        ← add_act, ← hbAct_sec, ← act_add, ← hbAct_sec, act_act_self] }

lemma inl_toDerivedAction_smul (S : SplitExtension B A) (b : B) (a : A) :
    S.inl (S.toDerivedAction.smul b a) = S.sectionHom b + S.inl a - S.sectionHom b :=
  (S.exact_ker _ (S.proj_conj_eq_zero b a)).choose_spec

@[simp, grind =] lemma inl_toDerivedAction_bAct (S : SplitExtension B A) (b : B) (a : A) :
    S.inl (S.toDerivedAction.bAct b a) = act (S.sectionHom b) (S.inl a) - S.sectionHom b :=
  (S.exact_ker _ (S.proj_act_sub_eq_zero b a)).choose_spec

@[simp, grind =] lemma inl_toDerivedAction_aAct (S : SplitExtension B A) (a : A) (b : B) :
    S.inl (S.toDerivedAction.aAct a b) = act (S.inl a) (S.sectionHom b) :=
  (S.exact_ker _ (S.proj_act_inl_eq_zero a b)).choose_spec

/-- Uniqueness of the derived action induced by a split extension `S`. -/
theorem eq_toDerivedAction_of_inl_eq (S : SplitExtension B A) {ξ : DerivedAction B A}
    (hb : ∀ (b : B) (a : A), S.inl (ξ.bAct b a) = act (S.sectionHom b) (S.inl a) - S.sectionHom b)
    (ha : ∀ (a : A) (b : B), S.inl (ξ.aAct a b) = act (S.inl a) (S.sectionHom b)) :
    ξ = S.toDerivedAction :=
  DerivedAction.ext_bAct_aAct
    (fun b a ↦ S.inl_injective ((hb b a).trans (S.inl_toDerivedAction_bAct b a).symm))
    (fun a b ↦ S.inl_injective ((ha a b).trans (S.inl_toDerivedAction_aAct a b).symm))
end InducedAndKernel
end SplitExtension

/-- The *semidirect product* $A \rtimes_\xi B$ associated to `ξ : DerivedAction B A`. -/
@[ext]
structure Semidirect {B A : Type*} [AddGroup B] [GroupWithAction B]
    [AddGroup A] [GroupWithAction A] (ξ : DerivedAction B A) where
  /-- Normal-fiber coordinate in `A`. -/
  fst : A
  /-- Base coordinate in `B`. -/
  snd : B

namespace Semidirect
section Ops
variable {B A : Type*} [AddGroup B] [GroupWithAction B] [AddGroup A] [GroupWithAction A]
  (ξ : DerivedAction B A)

/-- Coordinatewise zero `⟨0, 0⟩` on `Semidirect ξ`. -/
instance instZero : Zero (Semidirect ξ) := ⟨⟨0, 0⟩⟩

/-- Semidirect addition `(a₁, b₁) + (a₂, b₂) = (a₁ + b₁ · a₂, b₁ + b₂)` on `Semidirect ξ`. -/
instance instAdd : Add (Semidirect ξ) := ⟨fun x y ↦ ⟨x.fst + ξ.smul x.snd y.fst, x.snd + y.snd⟩⟩

/-- Semidirect negation `-(a, b) = ((-b) · (-a), -b)` on `Semidirect ξ`. -/
instance instNeg : Neg (Semidirect ξ) := ⟨fun x ↦ ⟨ξ.smul (-x.snd) (-x.fst), -x.snd⟩⟩

/-- Semidirect subtraction on `Semidirect ξ`. -/
instance instSub : Sub (Semidirect ξ) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

/-- Coordinatewise `ℕ`-scalar multiplication on `Semidirect ξ`. -/
instance instSMulNat : SMul ℕ (Semidirect ξ) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩

/-- Coordinatewise `ℤ`-scalar multiplication on `Semidirect ξ`. -/
instance instSMulInt : SMul ℤ (Semidirect ξ) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩

@[simp, grind =] lemma zero_fst : (0 : Semidirect ξ).fst = 0 := rfl

@[simp, grind =] lemma zero_snd : (0 : Semidirect ξ).snd = 0 := rfl

@[simp, grind =] lemma add_fst (x y : Semidirect ξ) : (x + y).fst = x.fst + y.fst :=
  congrArg (x.fst + ·) (ξ.smul_eq_self x.snd y.fst)

@[simp, grind =] lemma add_snd (x y : Semidirect ξ) : (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] lemma neg_fst (x : Semidirect ξ) : (-x).fst = -x.fst :=
  ξ.smul_eq_self (-x.snd) (-x.fst)

@[simp, grind =] lemma neg_snd (x : Semidirect ξ) : (-x).snd = -x.snd := rfl

@[simp, grind =] lemma sub_fst (x y : Semidirect ξ) : (x - y).fst = x.fst - y.fst := rfl

@[simp, grind =] lemma sub_snd (x y : Semidirect ξ) : (x - y).snd = x.snd - y.snd := rfl

@[simp, grind =] lemma nsmul_fst (n : ℕ) (x : Semidirect ξ) : (n • x).fst = n • x.fst := rfl

@[simp, grind =] lemma nsmul_snd (n : ℕ) (x : Semidirect ξ) : (n • x).snd = n • x.snd := rfl

@[simp, grind =] lemma zsmul_fst (n : ℤ) (x : Semidirect ξ) : (n • x).fst = n • x.fst := rfl

@[simp, grind =] lemma zsmul_snd (n : ℤ) (x : Semidirect ξ) : (n • x).snd = n • x.snd := rfl
end Ops

section ReducedSemidirect
variable {B A : Type*} [AddGroup B] [GroupWithAction B] [IsReducedGroupWithAction B]
  [AddGroup A] [GroupWithAction A] [IsReducedGroupWithAction A] (ξ : DerivedAction B A)

/-- Abelian group structure `(a₁, b₁) + (a₂, b₂) = (a₁ + b₁ · a₂, b₁ + b₂)` on `Semidirect ξ`. -/
instance instAddCommGroup : AddCommGroup (Semidirect ξ) where
  nsmul := (· • ·); zsmul := (· • ·)
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  neg_add_cancel _ := by ext <;> simp
  add_comm x y := Semidirect.ext
    (by simp [IsReducedGroupWithAction.add_comm x.fst y.fst])
    (IsReducedGroupWithAction.add_comm x.snd y.snd)
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul_zero _ := by ext <;> simp
  nsmul_succ _ _ := by ext <;> simp [succ_nsmul]
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' n x := Semidirect.ext
    (by rw [zsmul_fst, add_fst, zsmul_fst, SubNegMonoid.zsmul_succ'])
    (SubNegMonoid.zsmul_succ' n x.snd)
  zsmul_neg' n x := Semidirect.ext
    (by rw [zsmul_fst, neg_fst, zsmul_fst, SubNegMonoid.zsmul_neg'])
    (SubNegMonoid.zsmul_neg' n x.snd)

/-- Semidirect `GroupWithAction` structure on `Semidirect ξ`. -/
instance instGroupWithAction : GroupWithAction (Semidirect ξ) where
  act x y := ⟨ξ.aAct (act x.fst y.fst + ξ.bAct x.snd y.fst) y.snd, act x.snd y.snd⟩
  add_act x₁ x₂ y := Semidirect.ext
    (by
      dsimp; rw [add_fst, add_fst, add_act, ξ.add_bAct_eq, ← ξ.add_aAct, add_assoc,
        ← add_assoc (act x₂.fst y.fst),
        IsReducedGroupWithAction.add_comm (act x₂.fst y.fst) (ξ.bAct x₁.snd y.fst),
        add_assoc, ← add_assoc])
    (add_act x₁.snd x₂.snd y.snd)
  act_add x y₁ y₂ := Semidirect.ext
    (by
      dsimp; rw [add_fst, act_add, ξ.bAct_add, ← add_assoc, ← add_act, ξ.aAct_add, ξ.add_aAct,
        ← ξ.act_aAct_eq, ← ξ.bAct_act_eq])
    (act_add x.snd y₁.snd y₂.snd)
  act_zero x := Semidirect.ext
    (by dsimp; rw [act_zero, ξ.bAct_zero, add_zero, ξ.aAct_zero]) (act_zero x.snd)

@[simp, grind =] lemma act_fst (x y : Semidirect ξ) :
    (act x y).fst = ξ.aAct (act x.fst y.fst + ξ.bAct x.snd y.fst) y.snd := rfl

@[simp, grind =] lemma act_snd (x y : Semidirect ξ) : (act x y).snd = act x.snd y.snd := rfl

/-- The semidirect product `Semidirect ξ` of reduced groups with action is reduced. -/
instance instIsReducedGroupWithAction : IsReducedGroupWithAction (Semidirect ξ) where
  act_add_comm_of_ne_zero _ x z := add_comm (act x _) z
  act_act_self x y z := Semidirect.ext
    (by
      have hu := ξ.add_aAct (act y.fst z.fst) (ξ.bAct y.snd z.fst) z.snd
      have h₁ : act x.fst (ξ.aAct (act y.fst z.fst) z.snd + ξ.aAct (ξ.bAct y.snd z.fst) z.snd) =
          act x.fst y.fst := by
        rw [act_add, ξ.act_aAct_right, ξ.act_bAct_right, ξ.act_aAct_right, act_act_self]
      have h₂ : ξ.bAct x.snd (ξ.aAct (act y.fst z.fst) z.snd +
          ξ.aAct (ξ.bAct y.snd z.fst) z.snd) = ξ.bAct x.snd y.fst := by
        rw [ξ.bAct_add, ξ.bAct_aAct_right, ξ.bAct_act_right, ξ.act_aAct_right, ξ.act_bAct_right,
          ξ.bAct_aAct_right, ξ.bAct_bAct_right, add_zero]
      rw [act_fst, act_snd, act_fst, ξ.aAct_act_right, hu, h₁, h₂, ← act_fst])
    (act_act_self x.snd y.snd z.snd)

/-- Canonical kernel inclusion `a ↦ ⟨a, 0⟩` into `Semidirect ξ`. -/
@[expose] def inlHom : GroupWithActionHom A (Semidirect ξ) where
  toFun a := ⟨a, 0⟩; map_zero' := rfl; map_add' _ _ := by ext <;> simp
  map_act' _ _ := by ext <;> simp

/-- Canonical projection `x ↦ x.snd` from `Semidirect ξ` onto `B`. -/
@[expose] def sndHom : GroupWithActionHom (Semidirect ξ) B where
  toFun x := x.snd; map_zero' := rfl; map_add' _ _ := rfl; map_act' _ _ := rfl

/-- Canonical splitting `b ↦ ⟨0, b⟩` from `B` into `Semidirect ξ`. -/
@[expose] def inrHom : GroupWithActionHom B (Semidirect ξ) where
  toFun b := ⟨0, b⟩; map_zero' := rfl; map_add' _ _ := by ext <;> simp
  map_act' _ _ := by ext <;> simp

@[simp, grind =] lemma inlHom_apply (a : A) : inlHom ξ a = ⟨a, 0⟩ := rfl

@[simp, grind =] lemma sndHom_apply (x : Semidirect ξ) : sndHom ξ x = x.snd := rfl

@[simp, grind =] lemma inrHom_apply (b : B) : inrHom ξ b = ⟨0, b⟩ := rfl

lemma inlHom_injective : Function.Injective (inlHom ξ) := fun _ _ h ↦ congrArg fst h

@[simp] lemma sndHom_comp_inlHom : (sndHom ξ).comp (inlHom ξ) = 0 := by ext; rfl

@[simp] lemma sndHom_comp_inrHom : (sndHom ξ).comp (inrHom ξ) = GroupWithActionHom.id B := by
  ext; rfl
end ReducedSemidirect
end Semidirect

namespace DerivedAction
variable {B A : Type u} [AddGroup B] [GroupWithAction B] [IsReducedGroupWithAction B]
  [AddGroup A] [GroupWithAction A] [IsReducedGroupWithAction A]

/-- Canonical split extension `0 → A → A ⋊_ξ B ⇄ B → 0` associated to `ξ : DerivedAction B A`. -/
@[expose] def toSplitExtension (ξ : DerivedAction B A) : SplitExtension B A where
  extObj := ReducedGrpWithActionCat.of (Semidirect ξ)
  inl := Semidirect.inlHom ξ; proj := Semidirect.sndHom ξ; sectionHom := Semidirect.inrHom ξ
  proj_comp_inl := Semidirect.sndHom_comp_inlHom ξ
  inl_injective := Semidirect.inlHom_injective ξ
  exact_ker x hx := ⟨x.fst, Semidirect.ext rfl hx.symm⟩
  proj_comp_sectionHom := Semidirect.sndHom_comp_inrHom ξ

/-- The derived action induced by `ξ.toSplitExtension` equals `ξ`. -/
@[simp, grind =] theorem toDerivedAction_toSplitExtension (ξ : DerivedAction B A) :
    ξ.toSplitExtension.toDerivedAction = ξ :=
  (ξ.toSplitExtension.eq_toDerivedAction_of_inl_eq
    (fun b a ↦ Semidirect.ext
      (by
        change ξ.bAct b a = (act (Semidirect.mk 0 b : Semidirect ξ) ⟨a, 0⟩ - ⟨0, b⟩).fst
        simp)
      (by
        change (0 : B) = (act (Semidirect.mk 0 b : Semidirect ξ) ⟨a, 0⟩ - ⟨0, b⟩).snd
        simp))
    (fun a b ↦ Semidirect.ext
      (by change ξ.aAct a b = (act (Semidirect.mk a 0 : Semidirect ξ) ⟨0, b⟩).fst; simp)
      (by change (0 : B) = (act (Semidirect.mk a 0 : Semidirect ξ) ⟨0, b⟩).snd; simp))).symm
end DerivedAction

/-! ### 3. Morphisms of Split Extensions, `SplExt`, Equivalence, and Pullbacks -/

namespace SplitExtension
section MorphismsAndIso
variable {B A : Type u} [AddGroup B] [GroupWithAction B] [IsReducedGroupWithAction B]
  [AddGroup A] [GroupWithAction A] [IsReducedGroupWithAction A]

/-- A morphism of split extensions of `B` by `A` (fixing `A` and `B`). -/
@[ext]
structure Hom (S₁ S₂ : SplitExtension B A) where
  /-- Underlying homomorphism between extension objects. -/
  hom : GroupWithActionHom S₁.extObj S₂.extObj
  /-- Compatibility `hom ∘ S₁.inl = S₂.inl`. -/
  hom_comp_inl : hom.comp S₁.inl = S₂.inl
  /-- Compatibility `S₂.proj ∘ hom = S₁.proj`. -/
  proj_comp_hom : S₂.proj.comp hom = S₁.proj
  /-- Compatibility `hom ∘ S₁.sectionHom = S₂.sectionHom`. -/
  hom_comp_sectionHom : hom.comp S₁.sectionHom = S₂.sectionHom

/-- `FunLike` instance on `SplitExtension.Hom S₁ S₂`. -/
instance Hom.instFunLike {S₁ S₂ : SplitExtension B A} :
    FunLike (Hom S₁ S₂) S₁.extObj S₂.extObj where
  coe θ := θ.hom; coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)

@[simp, grind =] lemma Hom.coe_hom {S₁ S₂ : SplitExtension B A} (θ : Hom S₁ S₂) : ⇑θ.hom = θ := rfl

@[simp, grind =] lemma Hom.hom_inl {S₁ S₂ : SplitExtension B A} (θ : Hom S₁ S₂) (a : A) :
    θ (S₁.inl a) = S₂.inl a := DFunLike.congr_fun θ.hom_comp_inl a

@[simp, grind =] lemma Hom.proj_hom {S₁ S₂ : SplitExtension B A} (θ : Hom S₁ S₂) (e : S₁.extObj) :
    S₂.proj (θ e) = S₁.proj e := DFunLike.congr_fun θ.proj_comp_hom e

@[simp, grind =] lemma Hom.hom_sectionHom {S₁ S₂ : SplitExtension B A} (θ : Hom S₁ S₂) (b : B) :
    θ (S₁.sectionHom b) = S₂.sectionHom b := DFunLike.congr_fun θ.hom_comp_sectionHom b

/-- Identity morphism of a split extension. -/
@[expose] def Hom.id (S : SplitExtension B A) : Hom S S :=
  ⟨GroupWithActionHom.id S.extObj, GroupWithActionHom.id_comp S.inl,
   GroupWithActionHom.comp_id S.proj, GroupWithActionHom.id_comp S.sectionHom⟩

@[simp, grind =] lemma Hom.id_apply (S : SplitExtension B A) (e : S.extObj) : Hom.id S e = e := rfl

/-- Composition of morphisms of split extensions. -/
@[expose] def Hom.comp {S₁ S₂ S₃ : SplitExtension B A} (θ₂ : Hom S₂ S₃) (θ₁ : Hom S₁ S₂) :
    Hom S₁ S₃ where
  hom := θ₂.hom.comp θ₁.hom
  hom_comp_inl := by rw [GroupWithActionHom.comp_assoc, θ₁.hom_comp_inl, θ₂.hom_comp_inl]
  proj_comp_hom := by rw [← GroupWithActionHom.comp_assoc, θ₂.proj_comp_hom, θ₁.proj_comp_hom]
  hom_comp_sectionHom := by
    rw [GroupWithActionHom.comp_assoc, θ₁.hom_comp_sectionHom, θ₂.hom_comp_sectionHom]

@[simp, grind =] lemma Hom.comp_apply {S₁ S₂ S₃ : SplitExtension B A}
    (θ₂ : Hom S₂ S₃) (θ₁ : Hom S₁ S₂) (e : S₁.extObj) : θ₂.comp θ₁ e = θ₂ (θ₁ e) := rfl

/-- Short five lemma for split extensions in $\mathbf{rGr}^\bullet$: every morphism is bijective. -/
theorem Hom.bijective {S₁ S₂ : SplitExtension B A} (θ : Hom S₁ S₂) :
    Function.Bijective θ.hom := by
  refine ⟨fun e₁ e₂ h ↦ ?_, fun e' ↦ ?_⟩
  · have hsub : θ (e₁ - e₂) = 0 := by change θ.hom (e₁ - e₂) = 0; rw [map_sub, h, sub_self]
    obtain ⟨a, ha⟩ := S₁.exact_ker (e₁ - e₂) (by rw [← θ.proj_hom, hsub, map_zero])
    have ha0 : S₂.inl a = S₂.inl 0 := by rw [← θ.hom_inl, ha, hsub, map_zero]
    exact sub_eq_zero.mp (ha.symm.trans (by rw [S₂.inl_injective ha0, map_zero]))
  · obtain ⟨a, ha⟩ := S₂.exact_ker (e' - S₂.sectionHom (S₂.proj e'))
      (by rw [map_sub, S₂.proj_sectionHom_apply, sub_self])
    exact ⟨S₁.inl a + S₁.sectionHom (S₂.proj e'), by
      rw [map_add, Hom.coe_hom, θ.hom_inl, θ.hom_sectionHom, ha, sub_add_cancel]⟩

/-- Any morphism `θ : Hom S₁ S₂` identifies the induced derived actions. -/
theorem Hom.toDerivedAction_eq {S₁ S₂ : SplitExtension B A} (θ : Hom S₁ S₂) :
    S₁.toDerivedAction = S₂.toDerivedAction :=
  S₂.eq_toDerivedAction_of_inl_eq
    (fun b a ↦ by
      rw [← θ.hom_inl]; change θ.hom (S₁.inl (S₁.toDerivedAction.bAct b a)) = _
      rw [S₁.inl_toDerivedAction_bAct, map_sub, map_groupWithAction_act, Hom.coe_hom,
        θ.hom_sectionHom, θ.hom_inl])
    (fun a b ↦ by
      rw [← θ.hom_inl]; change θ.hom (S₁.inl (S₁.toDerivedAction.aAct a b)) = _
      rw [S₁.inl_toDerivedAction_aAct, map_groupWithAction_act, Hom.coe_hom, θ.hom_inl,
        θ.hom_sectionHom])

/-- An isomorphism of split extensions of `B` by `A` (fixing `A` and `B`). -/
@[ext]
structure Iso (S₁ S₂ : SplitExtension B A) where
  /-- Forward morphism of split extensions. -/
  hom : Hom S₁ S₂
  /-- Inverse morphism of split extensions. -/
  inv : Hom S₂ S₁
  /-- Left inverse identity `inv ∘ hom = id`. -/
  hom_inv_id : inv.comp hom = Hom.id S₁
  /-- Right inverse identity `hom ∘ inv = id`. -/
  inv_hom_id : hom.comp inv = Hom.id S₂

/-- Reflexivity of `SplitExtension.Iso`. -/
def Iso.refl (S : SplitExtension B A) : Iso S S := ⟨Hom.id S, Hom.id S, rfl, rfl⟩

/-- Symmetry of `SplitExtension.Iso`. -/
def Iso.symm {S₁ S₂ : SplitExtension B A} (e : Iso S₁ S₂) : Iso S₂ S₁ :=
  ⟨e.inv, e.hom, e.inv_hom_id, e.hom_inv_id⟩

/-- Transitivity of `SplitExtension.Iso`. -/
def Iso.trans {S₁ S₂ S₃ : SplitExtension B A} (e₁ : Iso S₁ S₂) (e₂ : Iso S₂ S₃) : Iso S₁ S₃ where
  hom := e₂.hom.comp e₁.hom; inv := e₁.inv.comp e₂.inv
  hom_inv_id := Hom.ext <| GroupWithActionHom.ext fun x ↦
    (congrArg e₁.inv (DFunLike.congr_fun e₂.hom_inv_id (e₁.hom x))).trans
      (DFunLike.congr_fun e₁.hom_inv_id x)
  inv_hom_id := Hom.ext <| GroupWithActionHom.ext fun y ↦
    (congrArg e₂.hom (DFunLike.congr_fun e₁.inv_hom_id (e₂.inv y))).trans
      (DFunLike.congr_fun e₂.inv_hom_id y)

/-- Underlying `GroupWithActionEquiv` of an isomorphism of split extensions. -/
def Iso.toGroupWithActionEquiv {S₁ S₂ : SplitExtension B A} (e : Iso S₁ S₂) :
    GroupWithActionEquiv S₁.extObj S₂.extObj where
  toFun := e.hom.hom; invFun := e.inv.hom
  left_inv x := DFunLike.congr_fun e.hom_inv_id x
  right_inv y := DFunLike.congr_fun e.inv_hom_id y
  map_add' := map_add e.hom.hom; map_act' := e.hom.hom.map_act'

/-- Every morphism of split extensions fixing `A` and `B` is an isomorphism. -/
noncomputable def Iso.ofHom {S₁ S₂ : SplitExtension B A} (θ : Hom S₁ S₂) : Iso S₁ S₂ :=
  let eqv := GroupWithActionEquiv.ofBijective θ.hom θ.bijective
  { hom := θ
    inv :=
      { hom := eqv.symm.toGroupWithActionHom
        hom_comp_inl := GroupWithActionHom.ext fun a ↦ eqv.toAddEquiv.injective <| by
          change eqv (eqv.symm (S₂.inl a)) = θ (S₁.inl a); rw [eqv.apply_symm_apply, θ.hom_inl]
        proj_comp_hom := GroupWithActionHom.ext fun y ↦ by
          change S₁.proj (eqv.symm y) = S₂.proj y
          rw [← θ.proj_hom]; exact congrArg S₂.proj (eqv.apply_symm_apply y)
        hom_comp_sectionHom := GroupWithActionHom.ext fun b ↦ eqv.toAddEquiv.injective <| by
          change eqv (eqv.symm (S₂.sectionHom b)) = θ (S₁.sectionHom b)
          rw [eqv.apply_symm_apply, θ.hom_sectionHom] }
    hom_inv_id := Hom.ext <| GroupWithActionHom.ext fun x ↦ eqv.symm_apply_apply x
    inv_hom_id := Hom.ext <| GroupWithActionHom.ext fun y ↦ eqv.apply_symm_apply y }

/-- Canonical morphism `S.toDerivedAction.toSplitExtension → S` of split extensions. -/
noncomputable def canonicalHom (S : SplitExtension B A) :
    Hom S.toDerivedAction.toSplitExtension S where
  hom :=
    { toFun := fun (x : Semidirect S.toDerivedAction) ↦ S.inl x.fst + S.sectionHom x.snd
      map_zero' := by change S.inl 0 + S.sectionHom 0 = 0; simp
      map_add' := fun (x y : Semidirect S.toDerivedAction) ↦ by
        change S.inl (x + y).fst + S.sectionHom (x + y).snd = _
        rw [Semidirect.add_fst, Semidirect.add_snd, map_add, map_add, add_assoc,
          ← add_assoc (S.inl y.fst),
          IsReducedGroupWithAction.add_comm (S.inl y.fst) (S.sectionHom x.snd),
          add_assoc, ← add_assoc]
      map_act' := fun (x y : Semidirect S.toDerivedAction) ↦ by
        change S.inl (act x y).fst + S.sectionHom (act x y).snd = _
        rw [Semidirect.act_fst, Semidirect.act_snd, S.inl_toDerivedAction_aAct, map_add,
          map_groupWithAction_act S.inl, map_groupWithAction_act S.sectionHom, ← add_act, add_assoc,
          S.inl_toDerivedAction_bAct, sub_add_cancel, ← add_act, ← act_add] }
  hom_comp_inl := GroupWithActionHom.ext fun a ↦ by
    change S.inl a + S.sectionHom 0 = S.inl a; rw [map_zero, add_zero]
  proj_comp_hom := GroupWithActionHom.ext fun (x : Semidirect S.toDerivedAction) ↦ by
    change S.proj (S.inl x.fst + S.sectionHom x.snd) = x.snd
    rw [map_add, S.proj_inl_apply, S.proj_sectionHom_apply, zero_add]
  hom_comp_sectionHom := GroupWithActionHom.ext fun b ↦ by
    change S.inl 0 + S.sectionHom b = S.sectionHom b; rw [map_zero, zero_add]

/-- Canonical isomorphism `S.toDerivedAction.toSplitExtension ≅ S`. -/
noncomputable def canonicalIso (S : SplitExtension B A) :
    Iso S.toDerivedAction.toSplitExtension S := Iso.ofHom (canonicalHom S)

/-- Two split extensions of `B` by `A` are isomorphic iff they induce the same derived action. -/
theorem nonempty_iso_iff_toDerivedAction_eq (S₁ S₂ : SplitExtension B A) :
    Nonempty (Iso S₁ S₂) ↔ S₁.toDerivedAction = S₂.toDerivedAction :=
  ⟨fun ⟨e⟩ ↦ e.hom.toDerivedAction_eq,
   fun h ↦ ⟨S₁.canonicalIso.symm.trans (h ▸ S₂.canonicalIso)⟩⟩
end MorphismsAndIso

/-- Isomorphism setoid on `SplitExtension B A`. -/
instance instSetoid (B A : Type u) [AddGroup B] [GroupWithAction B] [IsReducedGroupWithAction B]
    [AddGroup A] [GroupWithAction A] [IsReducedGroupWithAction A] :
    Setoid (SplitExtension B A) where
  r S₁ S₂ := Nonempty (Iso S₁ S₂)
  iseqv := ⟨fun S ↦ ⟨Iso.refl S⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

section Pullback
variable {B' B A : Type u} [AddGroup B'] [GroupWithAction B'] [IsReducedGroupWithAction B']
  [AddGroup B] [GroupWithAction B] [IsReducedGroupWithAction B]
  [AddGroup A] [GroupWithAction A] [IsReducedGroupWithAction A]

/-- Pullback $f^*(S)$ of `S : SplitExtension B A` along `f : GroupWithActionHom B' B`. -/
def pullback (f : GroupWithActionHom B' B) (S : SplitExtension B A) : SplitExtension B' A :=
  let pbSub := ReducedGrpWithActionCat.pullbackSubobj S.projCat (ReducedGrpWithActionCat.ofHom f)
  { extObj := ReducedGrpWithActionCat.of ↥pbSub
    inl :=
      { toFun := fun a ↦ ⟨(S.inl a, 0), by
          change S.proj (S.inl a) = f 0; rw [S.proj_inl_apply, map_zero]⟩
        map_zero' := Subtype.ext (Prod.ext (by dsimp; exact map_zero S.inl) rfl)
        map_add' := fun a₁ a₂ ↦
          Subtype.ext (Prod.ext (by dsimp; exact map_add S.inl a₁ a₂) (add_zero 0).symm)
        map_act' := fun a₁ a₂ ↦ Subtype.ext
          (Prod.ext (by dsimp; exact map_groupWithAction_act S.inl a₁ a₂) (zero_act 0).symm) }
    proj := (GroupWithActionHom.snd S.extObj B').comp pbSub.subtypeHom
    sectionHom :=
      { toFun := fun b' ↦ ⟨(S.sectionHom (f b'), b'), S.proj_sectionHom_apply (f b')⟩
        map_zero' := Subtype.ext (Prod.ext (by dsimp; rw [map_zero, map_zero]) rfl)
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (by dsimp; rw [map_add, map_add]) rfl)
        map_act' := fun _ _ ↦ Subtype.ext
          (Prod.ext (by dsimp; rw [map_groupWithAction_act, map_groupWithAction_act]) rfl) }
    proj_comp_inl := by ext; rfl
    inl_injective := fun _ _ h ↦ S.inl_injective (congrArg (fun z ↦ z.val.1) h)
    exact_ker := fun ⟨⟨e, b'⟩, hp⟩ hb' ↦ by
      have hb0 : b' = 0 := hb'
      have he0 : S.proj e = 0 := by have hpe : S.proj e = f b' := hp; rw [hpe, hb0, map_zero]
      obtain ⟨a, rfl⟩ := S.exact_ker e he0
      exact ⟨a, Subtype.ext (Prod.ext rfl hb0.symm)⟩
    proj_comp_sectionHom := by ext; rfl }

/-- Pulling back a split extension `S` along `f` commutes with `toDerivedAction`. -/
@[simp, grind =] theorem toDerivedAction_pullback (f : GroupWithActionHom B' B)
    (S : SplitExtension B A) : (S.pullback f).toDerivedAction = S.toDerivedAction.comap f :=
  ((S.pullback f).eq_toDerivedAction_of_inl_eq
    (fun b' a ↦ Subtype.ext <| Prod.ext
      (by
        change S.inl (S.toDerivedAction.bAct (f b') a) =
          act (S.sectionHom (f b')) (S.inl a) - S.sectionHom (f b')
        exact S.inl_toDerivedAction_bAct (f b') a)
      (by change (0 : B') = act b' 0 - b'; rw [act_zero, sub_self]))
    (fun a b' ↦ Subtype.ext <| Prod.ext
      (by
        change S.inl (S.toDerivedAction.aAct a (f b')) = act (S.inl a) (S.sectionHom (f b'))
        exact S.inl_toDerivedAction_aAct a (f b'))
      (by change (0 : B') = act (0 : B') b'; rw [zero_act]))).symm

/-- Isomorphic split extensions have isomorphic pullbacks along `f`. -/
noncomputable def pullbackIso (f : GroupWithActionHom B' B) {S₁ S₂ : SplitExtension B A}
    (e : Iso S₁ S₂) : Iso (S₁.pullback f) (S₂.pullback f) :=
  Classical.choice <| (nonempty_iso_iff_toDerivedAction_eq _ _).mpr <| by
    rw [toDerivedAction_pullback, toDerivedAction_pullback, e.hom.toDerivedAction_eq]
end Pullback
end SplitExtension

/-- Isomorphism classes $\mathrm{SplExt}(B, A)$ of split extensions of `B` by `A` in
$\mathbf{rGr}^\bullet$. -/
@[expose] def SplExt (B A : Type u) [AddGroup B] [GroupWithAction B] [IsReducedGroupWithAction B]
    [AddGroup A] [GroupWithAction A] [IsReducedGroupWithAction A] : Type (u + 1) :=
  Quotient (SplitExtension.instSetoid B A)

namespace SplExt
variable {B'' B' B A : Type u} [AddGroup B''] [GroupWithAction B''] [IsReducedGroupWithAction B'']
  [AddGroup B'] [GroupWithAction B'] [IsReducedGroupWithAction B']
  [AddGroup B] [GroupWithAction B] [IsReducedGroupWithAction B]
  [AddGroup A] [GroupWithAction A] [IsReducedGroupWithAction A]

/-- Isomorphism class `[S] : SplExt B A` of `S : SplitExtension B A`. -/
@[expose] def mk (S : SplitExtension B A) : SplExt B A := Quotient.mk'' S

/-- `Inhabited` instance on `SplExt B A` via the trivial semidirect split extension. -/
instance instInhabited : Inhabited (SplExt B A) := ⟨mk (0 : DerivedAction B A).toSplitExtension⟩

@[simp, grind =] theorem mk_eq_mk_iff {S₁ S₂ : SplitExtension B A} :
    mk S₁ = mk S₂ ↔ Nonempty (SplitExtension.Iso S₁ S₂) := Quotient.eq''

/-- Well-defined derived action associated to an isomorphism class `c : SplExt B A`. -/
@[expose] noncomputable def toDerivedAction : SplExt B A → DerivedAction B A :=
  Quotient.lift SplitExtension.toDerivedAction fun _ _ ⟨e⟩ ↦ e.hom.toDerivedAction_eq

@[simp, grind =] lemma toDerivedAction_mk (S : SplitExtension B A) :
    (mk S).toDerivedAction = S.toDerivedAction := rfl

/-- Pullback of isomorphism classes of split extensions along `f : GroupWithActionHom B' B`. -/
@[expose] def comap (f : GroupWithActionHom B' B) : SplExt B A → SplExt B' A :=
  Quotient.map' (SplitExtension.pullback f) fun _ _ ⟨e⟩ ↦ ⟨SplitExtension.pullbackIso f e⟩

@[simp, grind =] lemma comap_mk (f : GroupWithActionHom B' B) (S : SplitExtension B A) :
    comap f (mk S) = mk (S.pullback f) := rfl

@[simp, grind =] lemma toDerivedAction_comap (f : GroupWithActionHom B' B) (c : SplExt B A) :
    (comap f c).toDerivedAction = c.toDerivedAction.comap f :=
  Quotient.inductionOn c fun S ↦ S.toDerivedAction_pullback f

@[simp, grind =] lemma comap_id (c : SplExt B A) : comap (GroupWithActionHom.id B) c = c :=
  Quotient.inductionOn c fun S ↦
    mk_eq_mk_iff.mpr <| (SplitExtension.nonempty_iso_iff_toDerivedAction_eq _ _).mpr <| by
      rw [SplitExtension.toDerivedAction_pullback, DerivedAction.comap_id]

@[simp, grind =] lemma comap_comp (f : GroupWithActionHom B' B) (g : GroupWithActionHom B'' B')
    (c : SplExt B A) : comap (f.comp g) c = comap g (comap f c) :=
  Quotient.inductionOn c fun S ↦
    mk_eq_mk_iff.mpr <| (SplitExtension.nonempty_iso_iff_toDerivedAction_eq _ _).mpr <| by
      rw [SplitExtension.toDerivedAction_pullback, SplitExtension.toDerivedAction_pullback,
        SplitExtension.toDerivedAction_pullback, DerivedAction.comap_comp]
end SplExt

section SplExtEquivalence
variable {B' B A : Type u} [AddGroup B'] [GroupWithAction B'] [IsReducedGroupWithAction B']
  [AddGroup B] [GroupWithAction B] [IsReducedGroupWithAction B]
  [AddGroup A] [GroupWithAction A] [IsReducedGroupWithAction A]

/-- Canonical bijection `DerivedAction B A ≃ SplExt B A` sending `ξ` to `[ξ.toSplitExtension]`. -/
@[expose] noncomputable def derivedActionEquivSplExt : DerivedAction B A ≃ SplExt B A where
  toFun ξ := SplExt.mk ξ.toSplitExtension; invFun := SplExt.toDerivedAction
  left_inv ξ := ξ.toDerivedAction_toSplitExtension
  right_inv c := Quotient.inductionOn c fun S ↦ SplExt.mk_eq_mk_iff.mpr ⟨S.canonicalIso⟩

@[simp, grind =] lemma derivedActionEquivSplExt_apply (ξ : DerivedAction B A) :
    derivedActionEquivSplExt ξ = SplExt.mk ξ.toSplitExtension := rfl

@[simp, grind =] lemma derivedActionEquivSplExt_symm_apply (c : SplExt B A) :
    derivedActionEquivSplExt.symm c = c.toDerivedAction := rfl

/-- Naturality of `derivedActionEquivSplExt` with respect to pullback along morphisms. -/
theorem derivedActionEquivSplExt_comap (f : GroupWithActionHom B' B) (ξ : DerivedAction B A) :
    SplExt.comap f (derivedActionEquivSplExt ξ) = derivedActionEquivSplExt (ξ.comap f) :=
  derivedActionEquivSplExt.symm.injective (by simp)
end SplExtEquivalence

/-- Contravariant split-extension functor $\mathrm{SplExt}(-, A) :
(\mathbf{rGr}^\bullet)^{\mathrm{op}} \to \mathbf{Set}$. -/
@[expose] def splExtFunctor (A : ReducedGrpWithActionCat.{u}) :
    ReducedGrpWithActionCat.{u}ᵒᵖ ⥤ Type (u + 1) where
  obj B := SplExt (B.unop : ReducedGrpWithActionCat.{u}) A
  map {X _} f := TypeCat.ofHom fun (c : SplExt (X.unop : ReducedGrpWithActionCat.{u}) A) ↦
    SplExt.comap (A := A) f.unop.hom c
  map_id X := TypeCat.Hom.ext (DFunLike.ext _ _
    fun (c : SplExt (X.unop : ReducedGrpWithActionCat.{u}) A) ↦ SplExt.comap_id c)
  map_comp {X _ _} f g := TypeCat.Hom.ext (DFunLike.ext _ _
    fun (c : SplExt (X.unop : ReducedGrpWithActionCat.{u}) A) ↦
      SplExt.comap_comp f.unop.hom g.unop.hom c)

@[grind =] lemma splExtFunctor_obj (A B : ReducedGrpWithActionCat.{u}) :
    (splExtFunctor A).obj (op B) = SplExt B A := rfl

@[simp, grind =] lemma splExtFunctor_map_apply (A : ReducedGrpWithActionCat.{u})
    {B' B : ReducedGrpWithActionCat.{u}} (f : B' ⟶ B) (c : SplExt B A) :
    (splExtFunctor A).map f.op c = SplExt.comap f.hom c := rfl

/-- Natural isomorphism `derivedActionFunctor A ⋙ uliftFunctor.{u + 1, u} ≅ splExtFunctor A`. -/
noncomputable def derivedActionFunctorIsoSplExtFunctor (A : ReducedGrpWithActionCat.{u}) :
    derivedActionFunctor A ⋙ uliftFunctor.{u + 1, u} ≅ splExtFunctor A :=
  NatIso.ofComponents
    (fun B ↦ (Equiv.ulift.{u + 1, u}.trans
      (derivedActionEquivSplExt (B := (B.unop : ReducedGrpWithActionCat.{u})) (A := A))).toIso)
    (fun {X _} f ↦ TypeCat.Hom.ext (DFunLike.ext _ _
      fun (x : ULift.{u + 1, u} (DerivedAction (X.unop : ReducedGrpWithActionCat.{u}) A)) ↦
        (derivedActionEquivSplExt_comap f.unop.hom x.down).symm))

/-! ### 4. Action Representability, Classifiers, Uniqueness, and Zero Base Case -/

/-- A derived action `ξUniv : DerivedAction R A` is *universal* in $\mathbf{rGr}^\bullet$ if every
`ξ : DerivedAction B A` on a reduced `B` pulls back from `ξUniv` along a unique `φ : B → R`. -/
@[expose] def DerivedAction.IsUniversal {R A : Type u} [AddGroup R] [GroupWithAction R]
    [AddGroup A] [GroupWithAction A] (ξUniv : DerivedAction R A) : Prop :=
  ∀ {B : Type u} [AddGroup B] [GroupWithAction B] [IsReducedGroupWithAction B]
    (ξ : DerivedAction B A), ∃! φ : GroupWithActionHom B R, ξUniv.comap φ = ξ

namespace DerivedAction
section Universal
variable {R A : Type u} [AddGroup R] [GroupWithAction R] [AddGroup A] [GroupWithAction A]

/-- Characterization of universality for a derived action `ξUniv : DerivedAction R A`. -/
@[grind =] theorem isUniversal_iff (ξUniv : DerivedAction R A) :
    ξUniv.IsUniversal ↔
      ∀ {B : Type u} [AddGroup B] [GroupWithAction B] [IsReducedGroupWithAction B]
        (ξ : DerivedAction B A), ∃! φ : GroupWithActionHom B R, ξUniv.comap φ = ξ := Iff.rfl

/-- Unique classifying homomorphism `B → R` associated to `ξ : DerivedAction B A`. -/
noncomputable def IsUniversal.classify {ξUniv : DerivedAction R A} (hUniv : ξUniv.IsUniversal)
    {B : Type u} [AddGroup B] [GroupWithAction B] [IsReducedGroupWithAction B]
    (ξ : DerivedAction B A) : GroupWithActionHom B R := (hUniv ξ).choose

@[simp, grind =] theorem IsUniversal.comap_classify {ξUniv : DerivedAction R A}
    (hUniv : ξUniv.IsUniversal) {B : Type u} [AddGroup B] [GroupWithAction B]
    [IsReducedGroupWithAction B] (ξ : DerivedAction B A) :
    ξUniv.comap (IsUniversal.classify hUniv ξ) = ξ := (hUniv ξ).choose_spec.1

/-- Uniqueness of `IsUniversal.classify`. -/
theorem IsUniversal.eq_classify_of_comap_eq {ξUniv : DerivedAction R A}
    (hUniv : ξUniv.IsUniversal) {B : Type u} [AddGroup B] [GroupWithAction B]
    [IsReducedGroupWithAction B] {ξ : DerivedAction B A} {φ : GroupWithActionHom B R}
    (hφ : ξUniv.comap φ = ξ) : φ = IsUniversal.classify hUniv ξ := (hUniv ξ).choose_spec.2 φ hφ

/-- Bijection `GroupWithActionHom B R ≃ DerivedAction B A` induced by a universal derived action. -/
noncomputable def IsUniversal.homEquivDerivedAction {ξUniv : DerivedAction R A}
    (hUniv : ξUniv.IsUniversal) (B : Type u) [AddGroup B] [GroupWithAction B]
    [IsReducedGroupWithAction B] : GroupWithActionHom B R ≃ DerivedAction B A where
  toFun φ := ξUniv.comap φ; invFun ξ := IsUniversal.classify hUniv ξ
  left_inv _ := (IsUniversal.eq_classify_of_comap_eq hUniv rfl).symm
  right_inv ξ := IsUniversal.comap_classify hUniv ξ

/-- Categorical `Functor.RepresentableBy` witness for `derivedActionFunctor` from `IsUniversal`. -/
noncomputable def IsUniversal.representableBy [IsReducedGroupWithAction R]
    [IsReducedGroupWithAction A] {ξUniv : DerivedAction R A} (hUniv : ξUniv.IsUniversal) :
    (derivedActionFunctor (ReducedGrpWithActionCat.of A)).RepresentableBy
      (ReducedGrpWithActionCat.of R) where
  homEquiv :=
    { toFun := fun f ↦ ξUniv.comap f.hom, invFun := fun ξ ↦ ⟨IsUniversal.classify hUniv ξ⟩
      left_inv := fun _ ↦
        ReducedGrpWithActionCat.hom_ext (IsUniversal.eq_classify_of_comap_eq hUniv rfl).symm
      right_inv := fun ξ ↦ IsUniversal.comap_classify hUniv ξ }
  homEquiv_comp f g := ξUniv.comap_comp g.hom f.hom
end Universal
end DerivedAction

/-- Bundled *action representer* $(R, \xi_{\mathrm{univ}})$ for `A` in $\mathbf{rGr}^\bullet$. -/
structure ActionRepresenter (A : Type u) [AddGroup A] [GroupWithAction A]
    [IsReducedGroupWithAction A] where
  /-- The representing reduced group with action $\mathbb{AR}(A)$. -/
  repObj : ReducedGrpWithActionCat.{u}
  /-- The universal derived action of `repObj` on `A`. -/
  univAct : DerivedAction repObj A
  /-- Universality of `univAct`. -/
  isUniversal : univAct.IsUniversal

/-- A reduced group with action `A` is *action representable* if `ActionRepresenter A` is
nonempty. -/
def IsActionRepresentable (A : Type u) [AddGroup A] [GroupWithAction A]
    [IsReducedGroupWithAction A] : Prop := Nonempty (ActionRepresenter A)

@[simp, grind =] theorem isActionRepresentable_iff (A : Type u) [AddGroup A] [GroupWithAction A]
    [IsReducedGroupWithAction A] :
    IsActionRepresentable A ↔ Nonempty (ActionRepresenter A) := Iff.rfl

/-- An *action-preserving homomorphism* `(R₁, ξ₁) → (R₂, ξ₂)` pulling `ξ₂` back to `ξ₁`. -/
@[ext]
structure ActionPreservingHom {R₁ R₂ A : Type*} [AddGroup R₁] [GroupWithAction R₁]
    [AddGroup R₂] [GroupWithAction R₂] [AddGroup A] [GroupWithAction A]
    (ξ₁ : DerivedAction R₁ A) (ξ₂ : DerivedAction R₂ A) where
  /-- Underlying `GroupWithActionHom`. -/
  toGroupWithActionHom : GroupWithActionHom R₁ R₂
  /-- Action compatibility `ξ₂.comap toGroupWithActionHom = ξ₁`. -/
  comap_eq : ξ₂.comap toGroupWithActionHom = ξ₁

/-- `FunLike` instance on `ActionPreservingHom ξ₁ ξ₂`. -/
instance ActionPreservingHom.instFunLike {R₁ R₂ A : Type*} [AddGroup R₁] [GroupWithAction R₁]
    [AddGroup R₂] [GroupWithAction R₂] [AddGroup A] [GroupWithAction A]
    {ξ₁ : DerivedAction R₁ A} {ξ₂ : DerivedAction R₂ A} :
    FunLike (ActionPreservingHom ξ₁ ξ₂) R₁ R₂ where
  coe ψ := ψ.toGroupWithActionHom
  coe_injective _ _ h := ActionPreservingHom.ext (DFunLike.coe_injective h)

/-- An *action-preserving equivalence* `(R₁, ξ₁) ≃ (R₂, ξ₂)` pulling `ξ₂` back to `ξ₁`. -/
@[ext]
structure ActionPreservingEquiv {R₁ R₂ A : Type*} [AddGroup R₁] [GroupWithAction R₁]
    [AddGroup R₂] [GroupWithAction R₂] [AddGroup A] [GroupWithAction A]
    (ξ₁ : DerivedAction R₁ A) (ξ₂ : DerivedAction R₂ A) where
  /-- Underlying `GroupWithActionEquiv`. -/
  toGroupWithActionEquiv : GroupWithActionEquiv R₁ R₂
  /-- Action compatibility `ξ₂.comap toGroupWithActionEquiv.toGroupWithActionHom = ξ₁`. -/
  comap_eq : ξ₂.comap toGroupWithActionEquiv.toGroupWithActionHom = ξ₁

namespace ActionPreservingEquiv
variable {R₁ R₂ R₃ A : Type*} [AddGroup R₁] [GroupWithAction R₁]
  [AddGroup R₂] [GroupWithAction R₂] [AddGroup R₃] [GroupWithAction R₃]
  [AddGroup A] [GroupWithAction A]

/-- `EquivLike` instance on `ActionPreservingEquiv ξ₁ ξ₂`. -/
instance instEquivLike {ξ₁ : DerivedAction R₁ A} {ξ₂ : DerivedAction R₂ A} :
    EquivLike (ActionPreservingEquiv ξ₁ ξ₂) R₁ R₂ where
  coe e := e.toGroupWithActionEquiv; inv e := e.toGroupWithActionEquiv.symm
  left_inv e := e.toGroupWithActionEquiv.symm_apply_apply
  right_inv e := e.toGroupWithActionEquiv.apply_symm_apply
  coe_injective' _ _ h _ := ActionPreservingEquiv.ext (DFunLike.coe_injective h)

/-- Underlying `ActionPreservingHom` of an `ActionPreservingEquiv`. -/
def toActionPreservingHom {ξ₁ : DerivedAction R₁ A} {ξ₂ : DerivedAction R₂ A}
    (e : ActionPreservingEquiv ξ₁ ξ₂) : ActionPreservingHom ξ₁ ξ₂ :=
  ⟨e.toGroupWithActionEquiv.toGroupWithActionHom, e.comap_eq⟩

/-- Identity action-preserving equivalence on `(R₁, ξ₁)`. -/
def refl (ξ₁ : DerivedAction R₁ A) : ActionPreservingEquiv ξ₁ ξ₁ :=
  ⟨GroupWithActionEquiv.refl R₁, ξ₁.comap_id⟩

/-- Inverse action-preserving equivalence `(R₂, ξ₂) ≃ (R₁, ξ₁)`. -/
def symm {ξ₁ : DerivedAction R₁ A} {ξ₂ : DerivedAction R₂ A}
    (e : ActionPreservingEquiv ξ₁ ξ₂) : ActionPreservingEquiv ξ₂ ξ₁ :=
  ⟨e.toGroupWithActionEquiv.symm,
   (congrArg (DerivedAction.comap e.toGroupWithActionEquiv.symm.toGroupWithActionHom)
     e.comap_eq.symm).trans <| (ξ₂.comap_comp _ _).symm.trans <|
       (congrArg ξ₂.comap e.toGroupWithActionEquiv.toGroupWithActionHom_comp_symm).trans
         ξ₂.comap_id⟩

/-- Composition of action-preserving equivalences. -/
def trans {ξ₁ : DerivedAction R₁ A} {ξ₂ : DerivedAction R₂ A} {ξ₃ : DerivedAction R₃ A}
    (e₁ : ActionPreservingEquiv ξ₁ ξ₂) (e₂ : ActionPreservingEquiv ξ₂ ξ₃) :
    ActionPreservingEquiv ξ₁ ξ₃ :=
  ⟨e₁.toGroupWithActionEquiv.trans e₂.toGroupWithActionEquiv, by
    have hcomp : (e₁.toGroupWithActionEquiv.trans e₂.toGroupWithActionEquiv).toGroupWithActionHom =
        e₂.toGroupWithActionEquiv.toGroupWithActionHom.comp
          e₁.toGroupWithActionEquiv.toGroupWithActionHom := by ext; rfl
    rw [hcomp, ξ₃.comap_comp, e₂.comap_eq, e₁.comap_eq]⟩
end ActionPreservingEquiv

namespace ActionRepresenter
variable {A : Type u} [AddGroup A] [GroupWithAction A] [IsReducedGroupWithAction A]

/-- Canonical action-preserving isomorphism between any two action representers `R₁, R₂` of `A`. -/
noncomputable def uniqueEquiv (R₁ R₂ : ActionRepresenter A) :
    ActionPreservingEquiv R₁.univAct R₂.univAct :=
  let ψ := DerivedAction.IsUniversal.classify R₂.isUniversal R₁.univAct
  let θ := DerivedAction.IsUniversal.classify R₁.isUniversal R₂.univAct
  have hθψ : θ.comp ψ = GroupWithActionHom.id R₁.repObj := by
    have h₁ : R₁.univAct.comap (θ.comp ψ) = R₁.univAct := by
      rw [R₁.univAct.comap_comp, DerivedAction.IsUniversal.comap_classify,
        DerivedAction.IsUniversal.comap_classify]
    exact (DerivedAction.IsUniversal.eq_classify_of_comap_eq R₁.isUniversal h₁).trans
      (DerivedAction.IsUniversal.eq_classify_of_comap_eq R₁.isUniversal R₁.univAct.comap_id).symm
  have hψθ : ψ.comp θ = GroupWithActionHom.id R₂.repObj := by
    have h₁ : R₂.univAct.comap (ψ.comp θ) = R₂.univAct := by
      rw [R₂.univAct.comap_comp, DerivedAction.IsUniversal.comap_classify,
        DerivedAction.IsUniversal.comap_classify]
    exact (DerivedAction.IsUniversal.eq_classify_of_comap_eq R₂.isUniversal h₁).trans
      (DerivedAction.IsUniversal.eq_classify_of_comap_eq R₂.isUniversal R₂.univAct.comap_id).symm
  ⟨{ toFun := ψ, invFun := θ
     left_inv := fun x ↦ DFunLike.congr_fun hθψ x, right_inv := fun y ↦ DFunLike.congr_fun hψθ y
     map_add' := map_add ψ, map_act' := ψ.map_act' },
   DerivedAction.IsUniversal.comap_classify R₂.isUniversal R₁.univAct⟩

/-- Every action-preserving equivalence between `R₁` and `R₂` coincides with `uniqueEquiv R₁ R₂`. -/
theorem eq_uniqueEquiv (R₁ R₂ : ActionRepresenter A)
    (e : ActionPreservingEquiv R₁.univAct R₂.univAct) : e = R₁.uniqueEquiv R₂ := by
  have hhom := DerivedAction.IsUniversal.eq_classify_of_comap_eq R₂.isUniversal e.comap_eq
  ext x; exact DFunLike.congr_fun hhom x

/-- `Unique` instance witnessing canonical uniqueness of `ActionPreservingEquiv`. -/
noncomputable instance instUniqueActionPreservingEquiv (R₁ R₂ : ActionRepresenter A) :
    Unique (ActionPreservingEquiv R₁.univAct R₂.univAct) :=
  ⟨⟨R₁.uniqueEquiv R₂⟩, R₁.eq_uniqueEquiv R₂⟩

/-- Existence and uniqueness of an action-preserving equivalence between `R₁` and `R₂`. -/
theorem existsUnique_equiv (R₁ R₂ : ActionRepresenter A) :
    ∃! e : GroupWithActionEquiv R₁.repObj R₂.repObj,
      R₂.univAct.comap e.toGroupWithActionHom = R₁.univAct :=
  ⟨(R₁.uniqueEquiv R₂).toGroupWithActionEquiv, (R₁.uniqueEquiv R₂).comap_eq,
   fun e he ↦ congrArg ActionPreservingEquiv.toGroupWithActionEquiv
     (R₁.eq_uniqueEquiv R₂ ⟨e, he⟩)⟩
end ActionRepresenter

section ClassifierEquivalence
variable {R A : Type u} [AddGroup R] [GroupWithAction R] [IsReducedGroupWithAction R]
  [AddGroup A] [GroupWithAction A] [IsReducedGroupWithAction A]

/-- An isomorphism class `cUniv : SplExt R A` is *universal* if every `c : SplExt B A` arises by
pullback along a unique morphism `φ : GroupWithActionHom B R`. -/
@[expose] def SplExt.IsUniversal (cUniv : SplExt R A) : Prop :=
  ∀ {B : Type u} [AddGroup B] [GroupWithAction B] [IsReducedGroupWithAction B]
    (c : SplExt B A), ∃! φ : GroupWithActionHom B R, SplExt.comap φ cUniv = c

/-- A split extension `SUniv : SplitExtension R A` is *universal* if `[SUniv]` is universal. -/
@[expose] def SplitExtension.IsUniversal (SUniv : SplitExtension R A) : Prop :=
  (SplExt.mk SUniv).IsUniversal

/-- Characterization of `SplitExtension.IsUniversal` directly on concrete split extensions. -/
theorem SplitExtension.isUniversal_iff_forall_splitExtension (SUniv : SplitExtension R A) :
    SUniv.IsUniversal ↔
      ∀ {B : Type u} [AddGroup B] [GroupWithAction B] [IsReducedGroupWithAction B]
        (S : SplitExtension B A),
        ∃! φ : GroupWithActionHom B R, Nonempty (SplitExtension.Iso (SUniv.pullback φ) S) :=
  ⟨fun h {_} _ _ _ S ↦ by simpa only [SplExt.comap_mk, SplExt.mk_eq_mk_iff] using h (SplExt.mk S),
   fun h {_} _ _ _ c ↦ Quotient.inductionOn c fun S ↦ by
     change ∃! φ : GroupWithActionHom _ R, SplExt.comap φ (SplExt.mk SUniv) = SplExt.mk S
     simpa only [SplExt.comap_mk, SplExt.mk_eq_mk_iff] using h S⟩

/-- Universality of `cUniv : SplExt R A` is equivalent to that of `cUniv.toDerivedAction`. -/
@[simp, grind =] theorem SplExt.isUniversal_iff_toDerivedAction (cUniv : SplExt R A) :
    cUniv.IsUniversal ↔ cUniv.toDerivedAction.IsUniversal :=
  ⟨fun h {_} _ _ _ ξ ↦
    let ⟨φ, hφ, huniq⟩ := h (derivedActionEquivSplExt ξ)
    ⟨φ, by simpa using congrArg SplExt.toDerivedAction hφ,
     fun ψ hψ ↦ huniq ψ (derivedActionEquivSplExt.symm.injective (by simpa using hψ))⟩,
   fun h {_} _ _ _ c ↦
    let ⟨φ, hφ, huniq⟩ := h c.toDerivedAction
    ⟨φ, derivedActionEquivSplExt.symm.injective (by simpa using hφ),
     fun ψ hψ ↦ huniq ψ (by simpa using congrArg SplExt.toDerivedAction hψ)⟩⟩

@[simp, grind =] theorem SplitExtension.isUniversal_iff_toDerivedAction
    (SUniv : SplitExtension R A) : SUniv.IsUniversal ↔ SUniv.toDerivedAction.IsUniversal :=
  SplExt.isUniversal_iff_toDerivedAction (SplExt.mk SUniv)

/-- If `ξUniv : DerivedAction R A` is universal, then `ξUniv.toSplitExtension` is universal. -/
theorem DerivedAction.IsUniversal.toSplitExtension {ξUniv : DerivedAction R A}
    (h : ξUniv.IsUniversal) : ξUniv.toSplitExtension.IsUniversal := by
  rwa [SplitExtension.isUniversal_iff_toDerivedAction, ξUniv.toDerivedAction_toSplitExtension]

/-- If `SUniv : SplitExtension R A` is universal, then `SUniv.toDerivedAction` is universal. -/
theorem SplitExtension.IsUniversal.toDerivedAction {SUniv : SplitExtension R A}
    (h : SUniv.IsUniversal) : SUniv.toDerivedAction.IsUniversal :=
  (SplitExtension.isUniversal_iff_toDerivedAction SUniv).mp h

/-- `ξUniv.toSplitExtension` is universal iff `ξUniv` is universal. -/
@[grind =] theorem DerivedAction.isUniversal_toSplitExtension_iff
    (ξUniv : DerivedAction R A) : ξUniv.toSplitExtension.IsUniversal ↔ ξUniv.IsUniversal := by
  rw [SplitExtension.isUniversal_iff_toDerivedAction, ξUniv.toDerivedAction_toSplitExtension]
end ClassifierEquivalence

/-- Bundled Borceux–Janelidze–Kelly *split-extension classifier* for `A` in
$\mathbf{rGr}^\bullet$. -/
structure SplitExtensionClassifier (A : Type u) [AddGroup A] [GroupWithAction A]
    [IsReducedGroupWithAction A] where
  /-- The classifying reduced group with action $R$. -/
  repObj : ReducedGrpWithActionCat.{u}
  /-- The universal split-extension isomorphism class in `SplExt repObj A`. -/
  univClass : SplExt repObj A
  /-- Universality of `univClass`. -/
  isUniversal : univClass.IsUniversal

/-- Construct a `SplitExtensionClassifier A` from a concrete universal `SplitExtension R A`. -/
@[expose] def SplitExtensionClassifier.ofSplitExtension {R A : Type u} [AddGroup R]
    [GroupWithAction R] [IsReducedGroupWithAction R] [AddGroup A] [GroupWithAction A]
    [IsReducedGroupWithAction A] (SUniv : SplitExtension R A) (hUniv : SUniv.IsUniversal) :
    SplitExtensionClassifier A :=
  ⟨ReducedGrpWithActionCat.of R, SplExt.mk SUniv, hUniv⟩

/-- Canonical equivalence `ActionRepresenter A ≃ SplitExtensionClassifier A` in
$\mathbf{rGr}^\bullet$. -/
noncomputable def actionRepresenterEquivSplitExtensionClassifier (A : Type u)
    [AddGroup A] [GroupWithAction A] [IsReducedGroupWithAction A] :
    ActionRepresenter A ≃ SplitExtensionClassifier A where
  toFun R := ⟨R.repObj, derivedActionEquivSplExt R.univAct,
    DerivedAction.IsUniversal.toSplitExtension R.isUniversal⟩
  invFun C := ⟨C.repObj, C.univClass.toDerivedAction,
    (SplExt.isUniversal_iff_toDerivedAction C.univClass).mp C.isUniversal⟩
  left_inv R := by cases R; simp
  right_inv C := by
    rcases C with ⟨repObj, univClass, isUniv⟩; dsimp only
    have hmk : ∀ (c₁ c₂ : SplExt repObj A) (h₁ : c₁.IsUniversal) (h₂ : c₂.IsUniversal),
        c₁ = c₂ → SplitExtensionClassifier.mk repObj c₁ h₁ = ⟨repObj, c₂, h₂⟩ := by
      rintro c _ _ _ rfl; rfl
    exact hmk _ univClass _ isUniv (derivedActionEquivSplExt.apply_symm_apply univClass)

/-- `A` is action representable iff `derivedActionFunctor (ReducedGrpWithActionCat.of A)` is
representable. -/
theorem isActionRepresentable_iff_isRepresentable_derivedActionFunctor (A : Type u)
    [AddGroup A] [GroupWithAction A] [IsReducedGroupWithAction A] :
    IsActionRepresentable A ↔
      (derivedActionFunctor (ReducedGrpWithActionCat.of A)).IsRepresentable := by
  constructor
  · rintro ⟨R⟩; exact ⟨R.repObj, ⟨DerivedAction.IsUniversal.representableBy R.isUniversal⟩⟩
  · rintro ⟨R, ⟨rep⟩⟩
    refine ⟨⟨R, rep.homEquiv (𝟙 R), fun {B} _ _ _ ξ ↦ ?_⟩⟩
    let eB := rep.homEquiv (X := ReducedGrpWithActionCat.of B)
    refine ⟨(eB.symm ξ).hom, ?_, fun φ hφ ↦ ?_⟩
    · have hcomp := rep.homEquiv_comp (eB.symm ξ) (𝟙 R); rw [Category.comp_id] at hcomp
      exact hcomp.symm.trans (eB.apply_symm_apply ξ)
    · have hcomp := rep.homEquiv_comp (ReducedGrpWithActionCat.ofHom φ) (𝟙 R)
      rw [Category.comp_id] at hcomp
      exact congrArg ReducedGrpWithActionCat.Hom.hom (eB.eq_symm_apply.mpr (hcomp.trans hφ))

/-- `A` is action representable iff `splExtFunctor (ReducedGrpWithActionCat.of A)` is
representable. -/
theorem isActionRepresentable_iff_isRepresentable_splExtFunctor (A : Type u)
    [AddGroup A] [GroupWithAction A] [IsReducedGroupWithAction A] :
    IsActionRepresentable A ↔ (splExtFunctor (ReducedGrpWithActionCat.of A)).IsRepresentable := by
  rw [isActionRepresentable_iff_isRepresentable_derivedActionFunctor]
  let F := derivedActionFunctor (ReducedGrpWithActionCat.of A)
  let iso := derivedActionFunctorIsoSplExtFunctor (ReducedGrpWithActionCat.of A)
  exact ⟨fun hF ↦
      let _ : (F ⋙ uliftFunctor.{u + 1, u}).IsRepresentable :=
        Functor.isRepresentable_comp_uliftFunctor_iff.mpr hF
      isRepresentable_of_natIso (F ⋙ uliftFunctor.{u + 1, u}) iso,
    fun _ ↦ Functor.isRepresentable_comp_uliftFunctor_iff.mp
      (isRepresentable_of_natIso (splExtFunctor (ReducedGrpWithActionCat.of A)) iso.symm)⟩

/-- When `A` is a subsingleton, `DerivedAction B A` has a unique element `0`. -/
instance DerivedAction.instUniqueOfSubsingleton {B A : Type*} [AddGroup B] [GroupWithAction B]
    [AddGroup A] [GroupWithAction A] [Subsingleton A] : Unique (DerivedAction B A) :=
  ⟨⟨0⟩, fun _ ↦ DerivedAction.ext_bAct_aAct
    (fun _ _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)⟩

/-- For any subsingleton group with action `A`, `(0 : DerivedAction PUnit A)` is universal. -/
theorem DerivedAction.isUniversal_zero_punit_of_subsingleton (A : Type u)
    [AddGroup A] [GroupWithAction A] [Subsingleton A] :
    (0 : DerivedAction PUnit.{u + 1} A).IsUniversal :=
  fun _ ↦ ⟨0, Subsingleton.elim _ _, fun _ _ ↦ GroupWithActionHom.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- Canonical action representer `PUnit` for any subsingleton reduced group with action `A`. -/
@[expose] def ActionRepresenter.ofSubsingleton (A : Type u) [AddGroup A] [GroupWithAction A]
    [IsReducedGroupWithAction A] [Subsingleton A] : ActionRepresenter A :=
  ⟨ReducedGrpWithActionCat.of PUnit.{u + 1}, 0,
   DerivedAction.isUniversal_zero_punit_of_subsingleton A⟩

/-- Every subsingleton reduced group with action is action representable. -/
theorem isActionRepresentable_of_subsingleton (A : Type u) [AddGroup A] [GroupWithAction A]
    [IsReducedGroupWithAction A] [Subsingleton A] : IsActionRepresentable A :=
  ⟨ActionRepresenter.ofSubsingleton A⟩

/-- Canonical action representer $\mathbb{AR}(\{0\}) = \{0\}$ (`PUnit`). -/
@[expose] def ActionRepresenter.punit : ActionRepresenter PUnit.{u + 1} :=
  ActionRepresenter.ofSubsingleton PUnit.{u + 1}

@[simp, grind =] lemma ActionRepresenter.punit_repObj :
    ActionRepresenter.punit.{u}.repObj = ReducedGrpWithActionCat.of PUnit.{u + 1} := rfl

/-- The zero object `PUnit` in $\mathbf{rGr}^\bullet$ is action representable. -/
theorem isActionRepresentable_punit : IsActionRepresentable PUnit.{u + 1} :=
  ⟨ActionRepresenter.punit⟩

end GroupWithAction

end PaperLib
