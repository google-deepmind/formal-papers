module

public import PaperLib.AlgebraicTopology.ModelCategory.Basic.Extremal
public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Basic

/-!
# Extremal Properness and Four-Element Boolean Square Lattice Separation

This module proves properness of the three canonical extremal model structures and constructs
explicit four-element Boolean square model categories separating all four properness regimes on
finite `[Nontrivial]` categories:

- **Extremal properness**: `DiscreteHomotopy C`, `LeftIndiscreteHomotopy C`, and
  `RightIndiscreteHomotopy C` are proper model categories for any finitely bicomplete category `C`.
- **Boolean square separation**: explicit model categories `BoolSquareLeftProper` (left proper and
  not right proper) and `BoolSquareRightProper` (right proper and not left proper) on
  `Bool × Bool`, together with their product `BoolSquareLeftProper × BoolSquareRightProper`
  (neither left proper nor right proper), establishing complete four-regime separation.

## Main declarations

- `HomotopicalAlgebra.DiscreteHomotopy.instIsProper`,
  `HomotopicalAlgebra.LeftIndiscreteHomotopy.instIsProper`,
  `HomotopicalAlgebra.RightIndiscreteHomotopy.instIsProper`.
- `HomotopicalAlgebra.BoolSquareLeftProper`, `HomotopicalAlgebra.BoolSquareRightProper`,
  `HomotopicalAlgebra.not_isLeftProper_and_not_isRightProper_boolSquareProd`,
  `HomotopicalAlgebra.properness_four_regime_separation`.

## References

* Reid Barton, *A short proof of the Frobenius property for generic fibrations*,
  arXiv:2402.04227 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe v u

open CategoryTheory Category Limits MorphismProperty

namespace HomotopicalAlgebra

/-! ### Extremal Properness and Four-Element Boolean Square Lattice Separation -/

section ExtremalProperness

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]

namespace DiscreteHomotopy

/-- `DiscreteHomotopy C` is left proper because isomorphisms are stable under cobase change. -/
instance instIsLeftProper : IsLeftProper (DiscreteHomotopy C) :=
  ⟨fun {_ _ _ _ _ w w' _} _ hw sq ↦ by
    have : IsIso w := (weakEquivalence_iff' w).mp hw
    have : IsIso w' := sq.isIso_inl_of_isIso
    exact (weakEquivalence_iff' w').mpr inferInstance⟩

/-- `DiscreteHomotopy C` is right proper because isomorphisms are stable under base change. -/
instance instIsRightProper : IsRightProper (DiscreteHomotopy C) :=
  ⟨fun {_ _ _ _ w' _ _ w} _ hw sq ↦ by
    have : IsIso w := (weakEquivalence_iff' w).mp hw
    have : IsIso w' := sq.isIso_fst_of_isIso
    exact (weakEquivalence_iff' w').mpr inferInstance⟩

/-- `DiscreteHomotopy C` is a proper model category for any finitely bicomplete category `C`. -/
instance instIsProper : IsProper (DiscreteHomotopy C) where

end DiscreteHomotopy

namespace LeftIndiscreteHomotopy

/-- `LeftIndiscreteHomotopy C` is left proper because every morphism is a weak equivalence. -/
instance instIsLeftProper : IsLeftProper (LeftIndiscreteHomotopy C) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- `LeftIndiscreteHomotopy C` is right proper because every morphism is a weak equivalence. -/
instance instIsRightProper : IsRightProper (LeftIndiscreteHomotopy C) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- `LeftIndiscreteHomotopy C` is a proper model category. -/
instance instIsProper : IsProper (LeftIndiscreteHomotopy C) where

end LeftIndiscreteHomotopy

namespace RightIndiscreteHomotopy

/-- `RightIndiscreteHomotopy C` is left proper because every morphism is a weak equivalence. -/
instance instIsLeftProper : IsLeftProper (RightIndiscreteHomotopy C) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- `RightIndiscreteHomotopy C` is right proper because every morphism is a weak equivalence. -/
instance instIsRightProper : IsRightProper (RightIndiscreteHomotopy C) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- `RightIndiscreteHomotopy C` is a proper model category. -/
instance instIsProper : IsProper (RightIndiscreteHomotopy C) where

end RightIndiscreteHomotopy

end ExtremalProperness

private lemma isStableUnderRetracts_of_partialOrder {P : Type u} [PartialOrder P]
    (W : MorphismProperty P) : W.IsStableUnderRetracts where
  of_retract {X Y Z T f g} r hg := by
    have hXZ : X = Z := le_antisymm (leOfHom r.i.left) (leOfHom r.r.left)
    have hYT : Y = T := le_antisymm (leOfHom r.i.right) (leOfHom r.r.right)
    subst hXZ; subst hYT; rwa [Subsingleton.elim f g]

private lemma isIso_iff_eq_of_partialOrder {P : Type u} [PartialOrder P] {X Y : P} (f : X ⟶ Y) :
    IsIso f ↔ X = Y :=
  ⟨fun _ ↦ le_antisymm (leOfHom f) (leOfHom (inv f)),
    fun h ↦ by subst h; rw [Subsingleton.elim f (𝟙 X)]; infer_instance⟩

/-- The four-element Boolean square poset `Bool × Bool` equipped with the model category structure
`(cofibrations, fibrations, weakEquivalences) = (⊤, Mor \ {b → ⊤}, Iso ∪ {b → ⊤})` where
`b = (false, true)` and `⊤ = (true, true)`, which is left proper and not right proper. -/
def BoolSquareLeftProper : Type := Bool × Bool

namespace BoolSquareLeftProper

/-- Views a pair in `Bool × Bool` as an object of `BoolSquareLeftProper`. -/
def of (p : Bool × Bool) : BoolSquareLeftProper := p

/-- Underlying pair in `Bool × Bool` of an object of `BoolSquareLeftProper`. -/
def toPair (X : BoolSquareLeftProper) : Bool × Bool := X

/-- Applying `toPair` after `of` recovers the original pair in `Bool × Bool`. -/
@[simp, grind =] lemma toPair_of (p : Bool × Bool) : toPair (of p) = p := rfl

/-- Applying `of` after `toPair` recovers the original object of `BoolSquareLeftProper`. -/
@[simp, grind =] lemma of_toPair (X : BoolSquareLeftProper) : of (toPair X) = X := rfl

/-- Extensionality of objects in `BoolSquareLeftProper` via `toPair`. -/
@[ext] theorem ext {X Y : BoolSquareLeftProper} (h : toPair X = toPair Y) : X = Y := h

/-- Injectivity of `toPair` on `BoolSquareLeftProper`. -/
@[simp, grind =]
lemma toPair_inj {X Y : BoolSquareLeftProper} : toPair X = toPair Y ↔ X = Y :=
  ⟨ext, congrArg toPair⟩

/-- `BoolSquareLeftProper` inherits `DistribLattice (Bool × Bool)`, providing its poset
`SmallCategory`, binary products (`⊓`), and binary coproducts (`⊔`). -/
instance instDistribLattice : DistribLattice BoolSquareLeftProper :=
  inferInstanceAs (DistribLattice (Bool × Bool))

/-- `BoolSquareLeftProper` inherits `BoundedOrder (Bool × Bool)`, providing `⊥`, `⊤`,
`HasFiniteLimits`, and `HasFiniteColimits`. -/
instance instBoundedOrder : BoundedOrder BoolSquareLeftProper :=
  inferInstanceAs (BoundedOrder (Bool × Bool))

/-- `BoolSquareLeftProper` is finite with four elements. -/
instance instFintype : Fintype BoolSquareLeftProper := inferInstanceAs (Fintype (Bool × Bool))

/-- Decidable equality on `BoolSquareLeftProper`. -/
instance instDecidableEq : DecidableEq BoolSquareLeftProper :=
  inferInstanceAs (DecidableEq (Bool × Bool))

/-- Decidable order relation on `BoolSquareLeftProper`. -/
instance instDecidableLE : DecidableLE BoolSquareLeftProper :=
  inferInstanceAs (DecidableLE (Bool × Bool))

/-- `BoolSquareLeftProper` is nontrivial. -/
instance instNontrivial : Nontrivial BoolSquareLeftProper :=
  inferInstanceAs (Nontrivial (Bool × Bool))

/-- Bottom element `(false, false)` of `BoolSquareLeftProper`. -/
def bot : BoolSquareLeftProper := of (false, false)

/-- Atom `a = (true, false)` of `BoolSquareLeftProper`. -/
def elA : BoolSquareLeftProper := of (true, false)

/-- Atom `b = (false, true)` of `BoolSquareLeftProper`. -/
def elB : BoolSquareLeftProper := of (false, true)

/-- Top element `(true, true)` of `BoolSquareLeftProper`. -/
def top : BoolSquareLeftProper := of (true, true)

/-- Definitional unfolding of `bot`. -/
lemma bot_def : bot = of (false, false) := rfl

/-- Definitional unfolding of `elA`. -/
lemma elA_def : elA = of (true, false) := rfl

/-- Definitional unfolding of `elB`. -/
lemma elB_def : elB = of (false, true) := rfl

/-- Definitional unfolding of `top`. -/
lemma top_def : top = of (true, true) := rfl

/-- Underlying pair of `bot`. -/
@[simp, grind =] lemma toPair_bot : toPair bot = (false, false) := rfl

/-- Underlying pair of `elA`. -/
@[simp, grind =] lemma toPair_elA : toPair elA = (true, false) := rfl

/-- Underlying pair of `elB`. -/
@[simp, grind =] lemma toPair_elB : toPair elB = (false, true) := rfl

/-- Underlying pair of `top`. -/
@[simp, grind =] lemma toPair_top : toPair top = (true, true) := rfl

/-- Underlying pair of `⊥ : BoolSquareLeftProper`. -/
@[simp, grind =]
lemma toPair_bot_lattice : toPair (⊥ : BoolSquareLeftProper) = (false, false) := rfl

/-- Underlying pair of `⊤ : BoolSquareLeftProper`. -/
@[simp, grind =] lemma toPair_top_lattice : toPair (⊤ : BoolSquareLeftProper) = (true, true) := rfl

/-- `toPair` commutes with infima `⊓`. -/
@[simp, grind =]
lemma toPair_inf (X Y : BoolSquareLeftProper) : toPair (X ⊓ Y) = toPair X ⊓ toPair Y := rfl

/-- `toPair` commutes with suprema `⊔`. -/
@[simp, grind =]
lemma toPair_sup (X Y : BoolSquareLeftProper) : toPair (X ⊔ Y) = toPair X ⊔ toPair Y := rfl

/-- `of` commutes with infima `⊓`. -/
@[simp, grind =] lemma of_inf (p q : Bool × Bool) : of (p ⊓ q) = of p ⊓ of q := rfl

/-- `of` commutes with suprema `⊔`. -/
@[simp, grind =] lemma of_sup (p q : Bool × Bool) : of (p ⊔ q) = of p ⊔ of q := rfl

/-- Order comparison on `of p ≤ of q` reduces to `Bool × Bool`. -/
@[simp, grind =] lemma of_le_of {p q : Bool × Bool} : of p ≤ of q ↔ p ≤ q := Iff.rfl

/-- Order comparison on `toPair X ≤ toPair Y` reduces to `BoolSquareLeftProper`. -/
@[simp, grind =]
lemma toPair_le_toPair {X Y : BoolSquareLeftProper} : toPair X ≤ toPair Y ↔ X ≤ Y := Iff.rfl

/-- Every morphism in `BoolSquareLeftProper` is a cofibration. -/
instance instCategoryWithCofibrations : CategoryWithCofibrations BoolSquareLeftProper where
  cofibrations := ⊤

/-- Every morphism in `BoolSquareLeftProper` except `elB ⟶ top` is a fibration. -/
instance instCategoryWithFibrations : CategoryWithFibrations BoolSquareLeftProper where
  fibrations X Y _ := ¬ (toPair X = (false, true) ∧ toPair Y = (true, true))

/-- Weak equivalences in `BoolSquareLeftProper` are the isomorphisms together with `elB ⟶ top`. -/
instance instCategoryWithWeakEquivalences : CategoryWithWeakEquivalences BoolSquareLeftProper where
  weakEquivalences := isomorphisms BoolSquareLeftProper ⊔
    fun X Y _ ↦ toPair X = (false, true) ∧ toPair Y = (true, true)

/-- Definitional unfolding of `cofibrations BoolSquareLeftProper`. -/
lemma cofibrations_def : cofibrations BoolSquareLeftProper = ⊤ := rfl

/-- Definitional unfolding of `fibrations BoolSquareLeftProper`. -/
lemma fibrations_def :
    fibrations BoolSquareLeftProper =
      fun X Y _ ↦ ¬ (toPair X = (false, true) ∧ toPair Y = (true, true)) := rfl

/-- Definitional unfolding of `weakEquivalences BoolSquareLeftProper`. -/
lemma weakEquivalences_def :
    weakEquivalences BoolSquareLeftProper =
      (isomorphisms BoolSquareLeftProper ⊔
        fun X Y _ ↦ toPair X = (false, true) ∧ toPair Y = (true, true)) := rfl

/-- Every morphism in `BoolSquareLeftProper` is a cofibration. -/
@[simp, grind =]
lemma cofibration_iff' {X Y : BoolSquareLeftProper} (f : X ⟶ Y) : Cofibration f ↔ True := by
  rw [cofibration_iff, cofibrations_def]; rfl

/-- A morphism in `BoolSquareLeftProper` is a fibration iff it is not `elB ⟶ top`. -/
@[simp, grind =]
lemma fibration_iff' {X Y : BoolSquareLeftProper} (f : X ⟶ Y) :
    Fibration f ↔ ¬ (toPair X = (false, true) ∧ toPair Y = (true, true)) := by
  rw [fibration_iff, fibrations_def]

/-- A morphism in `BoolSquareLeftProper` is a weak equivalence iff it is an identity or
`elB ⟶ top`. -/
@[simp, grind =]
lemma weakEquivalence_iff' {X Y : BoolSquareLeftProper} (f : X ⟶ Y) :
    WeakEquivalence f ↔ X = Y ∨ (toPair X = (false, true) ∧ toPair Y = (true, true)) := by
  rw [weakEquivalence_iff, weakEquivalences_def]
  change (IsIso f ∨ _) ↔ _; rw [isIso_iff_eq_of_partialOrder]

/-- Every morphism in `BoolSquareLeftProper` is a cofibration. -/
instance instCofibration {X Y : BoolSquareLeftProper} (f : X ⟶ Y) : Cofibration f :=
  (cofibration_iff' f).mpr trivial

private def collapse (p : Bool × Bool) : Bool × Bool :=
  if p.2 then (true, true) else (p.1, false)

private lemma mem_weq_iff_collapse {X Y : BoolSquareLeftProper} (f : X ⟶ Y) :
    weakEquivalences BoolSquareLeftProper f ↔ collapse (toPair X) = collapse (toPair Y) := by
  rw [← weakEquivalence_iff, weakEquivalence_iff', ← toPair_inj]
  have hle : toPair X ≤ toPair Y := leOfHom f
  generalize toPair X = p, toPair Y = q at hle ⊢
  revert p q hle; decide

private lemma lift_top_le_of_not_special :
    ∀ px py : Bool × Bool, (false, true) ≤ px → (true, true) ≤ py →
      ¬ (px = (false, true) ∧ py = (true, true)) → (true, true) ≤ px := by decide

/-- Closed model category structure on `BoolSquareLeftProper`. -/
instance instModelCategory : ModelCategory BoolSquareLeftProper where
  cm2 := by
    refine { comp_mem := ?_, of_precomp := ?_, of_postcomp := ?_ }
    · intro _ _ _ f g hf hg
      exact (mem_weq_iff_collapse (f ≫ g)).mpr
        (((mem_weq_iff_collapse f).mp hf).trans ((mem_weq_iff_collapse g).mp hg))
    · intro _ _ _ f g hg hfg
      exact (mem_weq_iff_collapse f).mpr
        (((mem_weq_iff_collapse (f ≫ g)).mp hfg).trans ((mem_weq_iff_collapse g).mp hg).symm)
    · intro _ _ _ f g hf hfg
      exact (mem_weq_iff_collapse g).mpr
        (((mem_weq_iff_collapse f).mp hf).symm.trans ((mem_weq_iff_collapse (f ≫ g)).mp hfg))
  cm3a := by exact isStableUnderRetracts_of_partialOrder _
  cm3b := by exact isStableUnderRetracts_of_partialOrder _
  cm3c := by exact isStableUnderRetracts_of_partialOrder _
  cm4a {A B X Y} i p _ hwi hfp := by
    refine ⟨fun {u v} _ ↦ ?_⟩
    rcases (weakEquivalence_iff' i).mp hwi with rfl | ⟨hA, hB⟩
    · exact ⟨⟨{ l := u }⟩⟩
    · exact ⟨⟨{ l := homOfLE (by
        rw [← toPair_le_toPair, hB]
        exact lift_top_le_of_not_special (toPair X) (toPair Y)
          (hA ▸ leOfHom u) (hB ▸ leOfHom v) ((fibration_iff' p).mp hfp)) }⟩⟩
  cm4b {A B X Y} _ p _ hfp hwp := by
    refine ⟨fun {u v} _ ↦ ?_⟩
    rcases (weakEquivalence_iff' p).mp hwp with rfl | hspec
    · exact ⟨⟨{ l := v }⟩⟩
    · exact False.elim (((fibration_iff' p).mp hfp) hspec)
  cm5a :=
    { nonempty_mapFactorizationData := fun {X Y} f ↦ by
        by_cases h : toPair X = (false, true) ∧ toPair Y = (true, true)
        · refine ⟨{
            Z := Y
            i := f
            p := 𝟙 Y
            fac := comp_id f
            hi := ⟨trivial, (weakEquivalence_iff f).mp ((weakEquivalence_iff' f).mpr (Or.inr h))⟩
            hp := ?_ }⟩
          rw [← fibration_iff, fibration_iff', h.2]; decide
        · exact ⟨{
            Z := X
            i := 𝟙 X
            p := f
            fac := id_comp f
            hi := ⟨trivial,
              (weakEquivalence_iff (𝟙 X)).mp ((weakEquivalence_iff' (𝟙 X)).mpr (Or.inl rfl))⟩
            hp := h }⟩ }
  cm5b :=
    { nonempty_mapFactorizationData := fun {X Y} f ↦ by
        refine ⟨{
          Z := Y
          i := f
          p := 𝟙 Y
          fac := comp_id f
          hi := trivial
          hp := ⟨?_,
            (weakEquivalence_iff (𝟙 Y)).mp ((weakEquivalence_iff' (𝟙 Y)).mpr (Or.inl rfl))⟩ }⟩
        rw [← fibration_iff, fibration_iff']
        rintro ⟨h₁, h₂⟩
        exact Bool.false_ne_true (congrArg _root_.Prod.fst (h₁.symm.trans h₂)) }

private lemma cobase_top_aux :
    ∀ pb pp : Bool × Bool, (false, true) ≤ pb → (true, true) ≤ pp →
      pb = pp ∨ pb = (false, true) ∧ pp = (true, true) := by decide

/-- `BoolSquareLeftProper` is left proper: every pushout along `elB ⟶ top` is either `elB ⟶ top`
or `𝟙 top`. -/
instance instIsLeftProper : IsLeftProper BoolSquareLeftProper := by
  rw [isLeftProper_iff_pushout]; intro A B X i w _ hw
  rcases (weakEquivalence_iff' w).mp hw with rfl | ⟨hA, hX⟩
  · have : IsIso w := (isIso_iff_eq_of_partialOrder w).mpr rfl
    have : IsIso (pushout.inl i w) := (IsPushout.of_hasPushout i w).isIso_inl_of_isIso
    infer_instance
  · rw [weakEquivalence_iff', ← toPair_inj]
    exact cobase_top_aux (toPair B) (toPair (pushout i w))
      (hA ▸ leOfHom i) (hX ▸ leOfHom (pushout.inr i w))

private lemma le_bot_of_le_elA_elB :
    ∀ pt : Bool × Bool, pt ≤ (true, false) → pt ≤ (false, true) → pt ≤ (false, false) := by decide

/-- `BoolSquareLeftProper` is *not* right proper: pulling back `elB ⟶ top` along `elA ⟶ top`
yields `bot ⟶ elA`, which is not a weak equivalence. -/
theorem not_isRightProper : ¬ IsRightProper BoolSquareLeftProper := by
  intro hRP
  let p : elA ⟶ top := homOfLE (by rw [← toPair_le_toPair, toPair_elA, toPair_top]; decide)
  let w : elB ⟶ top := homOfLE (by rw [← toPair_le_toPair, toPair_elB, toPair_top]; decide)
  let w' : bot ⟶ elA := homOfLE (by rw [← toPair_le_toPair, toPair_bot, toPair_elA]; decide)
  let p' : bot ⟶ elB := homOfLE (by rw [← toPair_le_toPair, toPair_bot, toPair_elB]; decide)
  have hp : Fibration p := by rw [fibration_iff', toPair_elA, toPair_top]; decide
  have hw : WeakEquivalence w := by
    rw [weakEquivalence_iff', toPair_elB, toPair_top]; exact Or.inr ⟨rfl, rfl⟩
  have sq : IsPullback w' p' p w :=
    IsPullback.mk' (Subsingleton.elim _ _) (fun _ _ _ _ _ ↦ Subsingleton.elim _ _) fun T a b _ ↦
      ⟨homOfLE (by
          rw [← toPair_le_toPair, toPair_bot]
          exact le_bot_of_le_elA_elB (toPair T) (leOfHom a) (leOfHom b)),
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hw' := @weakEquivalence_of_isPullback _ _ _ hRP _ _ _ _ w' p' p w hp hw sq
  rw [weakEquivalence_iff', ← toPair_inj, toPair_bot, toPair_elA] at hw'
  revert hw'; decide

/-- `BoolSquareLeftProper` is not proper. -/
theorem not_isProper : ¬ IsProper BoolSquareLeftProper :=
  fun h ↦ not_isRightProper h.toIsRightProper

end BoolSquareLeftProper

/-- The four-element Boolean square poset `Bool × Bool` equipped with the dual model category
structure `(cofibrations, fibrations, weakEquivalences) = (Mor \ {⊥ → a}, ⊤, Iso ∪ {⊥ → a})` where
`⊥ = (false, false)` and `a = (true, false)`, which is right proper and not left proper. -/
def BoolSquareRightProper : Type := Bool × Bool

namespace BoolSquareRightProper

/-- Views a pair in `Bool × Bool` as an object of `BoolSquareRightProper`. -/
def of (p : Bool × Bool) : BoolSquareRightProper := p

/-- Underlying pair in `Bool × Bool` of an object of `BoolSquareRightProper`. -/
def toPair (X : BoolSquareRightProper) : Bool × Bool := X

/-- Applying `toPair` after `of` recovers the original pair in `Bool × Bool`. -/
@[simp, grind =] lemma toPair_of (p : Bool × Bool) : toPair (of p) = p := rfl

/-- Applying `of` after `toPair` recovers the original object of `BoolSquareRightProper`. -/
@[simp, grind =] lemma of_toPair (X : BoolSquareRightProper) : of (toPair X) = X := rfl

/-- Extensionality of objects in `BoolSquareRightProper` via `toPair`. -/
@[ext] theorem ext {X Y : BoolSquareRightProper} (h : toPair X = toPair Y) : X = Y := h

/-- Injectivity of `toPair` on `BoolSquareRightProper`. -/
@[simp, grind =]
lemma toPair_inj {X Y : BoolSquareRightProper} : toPair X = toPair Y ↔ X = Y :=
  ⟨ext, congrArg toPair⟩

/-- `BoolSquareRightProper` inherits `DistribLattice (Bool × Bool)`. -/
instance instDistribLattice : DistribLattice BoolSquareRightProper :=
  inferInstanceAs (DistribLattice (Bool × Bool))

/-- `BoolSquareRightProper` inherits `BoundedOrder (Bool × Bool)`. -/
instance instBoundedOrder : BoundedOrder BoolSquareRightProper :=
  inferInstanceAs (BoundedOrder (Bool × Bool))

/-- `BoolSquareRightProper` is finite with four elements. -/
instance instFintype : Fintype BoolSquareRightProper := inferInstanceAs (Fintype (Bool × Bool))

/-- Decidable equality on `BoolSquareRightProper`. -/
instance instDecidableEq : DecidableEq BoolSquareRightProper :=
  inferInstanceAs (DecidableEq (Bool × Bool))

/-- Decidable order relation on `BoolSquareRightProper`. -/
instance instDecidableLE : DecidableLE BoolSquareRightProper :=
  inferInstanceAs (DecidableLE (Bool × Bool))

/-- `BoolSquareRightProper` is nontrivial. -/
instance instNontrivial : Nontrivial BoolSquareRightProper :=
  inferInstanceAs (Nontrivial (Bool × Bool))

/-- Every morphism in `BoolSquareRightProper` except `(false, false) ⟶ (true, false)` is a
cofibration. -/
instance instCategoryWithCofibrations : CategoryWithCofibrations BoolSquareRightProper where
  cofibrations X Y _ := ¬ (toPair X = (false, false) ∧ toPair Y = (true, false))

/-- Every morphism in `BoolSquareRightProper` is a fibration. -/
instance instCategoryWithFibrations : CategoryWithFibrations BoolSquareRightProper where
  fibrations := ⊤

/-- Weak equivalences in `BoolSquareRightProper` are isomorphisms together with
`(false, false) ⟶ (true, false)`. -/
instance instCategoryWithWeakEquivalences : CategoryWithWeakEquivalences BoolSquareRightProper where
  weakEquivalences := isomorphisms BoolSquareRightProper ⊔
    fun X Y _ ↦ toPair X = (false, false) ∧ toPair Y = (true, false)

/-- Definitional unfolding of `cofibrations BoolSquareRightProper`. -/
lemma cofibrations_def :
    cofibrations BoolSquareRightProper =
      fun X Y _ ↦ ¬ (toPair X = (false, false) ∧ toPair Y = (true, false)) := rfl

/-- Definitional unfolding of `fibrations BoolSquareRightProper`. -/
lemma fibrations_def : fibrations BoolSquareRightProper = ⊤ := rfl

/-- Definitional unfolding of `weakEquivalences BoolSquareRightProper`. -/
lemma weakEquivalences_def :
    weakEquivalences BoolSquareRightProper =
      (isomorphisms BoolSquareRightProper ⊔
        fun X Y _ ↦ toPair X = (false, false) ∧ toPair Y = (true, false)) := rfl

/-- A morphism in `BoolSquareRightProper` is a cofibration iff it is not
`(false, false) ⟶ (true, false)`. -/
@[simp, grind =]
lemma cofibration_iff' {X Y : BoolSquareRightProper} (f : X ⟶ Y) :
    Cofibration f ↔ ¬ (toPair X = (false, false) ∧ toPair Y = (true, false)) := by
  rw [cofibration_iff, cofibrations_def]

/-- Every morphism in `BoolSquareRightProper` is a fibration. -/
@[simp, grind =]
lemma fibration_iff' {X Y : BoolSquareRightProper} (f : X ⟶ Y) : Fibration f ↔ True := by
  rw [fibration_iff, fibrations_def]; rfl

/-- A morphism in `BoolSquareRightProper` is a weak equivalence iff it is an identity or
`(false, false) ⟶ (true, false)`. -/
@[simp, grind =]
lemma weakEquivalence_iff' {X Y : BoolSquareRightProper} (f : X ⟶ Y) :
    WeakEquivalence f ↔ X = Y ∨ (toPair X = (false, false) ∧ toPair Y = (true, false)) := by
  rw [weakEquivalence_iff, weakEquivalences_def]
  change (IsIso f ∨ _) ↔ _; rw [isIso_iff_eq_of_partialOrder]

/-- Every morphism in `BoolSquareRightProper` is a fibration. -/
instance instFibration {X Y : BoolSquareRightProper} (f : X ⟶ Y) : Fibration f :=
  (fibration_iff' f).mpr trivial

private lemma compl_antitone :
    ∀ p q : Bool × Bool, p ≤ q → (!q.1, !q.2) ≤ (!p.1, !p.2) := by decide

private lemma compl_involutive : ∀ p : Bool × Bool, (!(!p.1), !(!p.2)) = p := by decide

private lemma cof_iff_compl :
    ∀ p q : Bool × Bool, (¬ (p = (false, false) ∧ q = (true, false))) ↔
      ¬ ((!q.1, !q.2) = (false, true) ∧ (!p.1, !p.2) = (true, true)) := by decide

private lemma weq_iff_compl :
    ∀ p q : Bool × Bool, (p = q ∨ p = (false, false) ∧ q = (true, false)) ↔
      ((!q.1, !q.2) = (!p.1, !p.2) ∨
        (!q.1, !q.2) = (false, true) ∧ (!p.1, !p.2) = (true, true)) := by decide

/-- Order-reversing Boolean-complement categorical equivalence between `BoolSquareRightProper` and
`BoolSquareLeftProperᵒᵖ`, sending `(x₁, x₂)` to `Opposite.op (!x₁, !x₂)`. -/
def dualEquiv : BoolSquareRightProper ≌ BoolSquareLeftProperᵒᵖ where
  functor :=
    { obj := fun X ↦ Opposite.op (BoolSquareLeftProper.of (!(toPair X).1, !(toPair X).2))
      map := fun f ↦ Quiver.Hom.op (homOfLE (by exact compl_antitone _ _ (leOfHom f))) }
  inverse :=
    { obj := fun X ↦ of (!(BoolSquareLeftProper.toPair X.unop).1,
        !(BoolSquareLeftProper.toPair X.unop).2)
      map := fun f ↦ homOfLE (by exact compl_antitone _ _ (leOfHom f.unop)) }
  unitIso := NatIso.ofComponents
    (fun X ↦ eqToIso (ext (compl_involutive (toPair X)).symm))
  counitIso := NatIso.ofComponents
    (fun X ↦ Iso.op (eqToIso (BoolSquareLeftProper.ext
      (compl_involutive (BoolSquareLeftProper.toPair X.unop)).symm)))
  functor_unitIso_comp X := Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- Action of `dualEquiv.functor` on objects. -/
@[simp, grind =]
lemma dualEquiv_functor_obj (X : BoolSquareRightProper) :
    dualEquiv.functor.obj X =
      Opposite.op (BoolSquareLeftProper.of (!(toPair X).1, !(toPair X).2)) := rfl

/-- Action of `dualEquiv.inverse` on objects. -/
@[simp, grind =]
lemma dualEquiv_inverse_obj (X : BoolSquareLeftProperᵒᵖ) :
    dualEquiv.inverse.obj X =
      of (!(BoolSquareLeftProper.toPair X.unop).1, !(BoolSquareLeftProper.toPair X.unop).2) := rfl

private lemma cofibrations_eq_inverseImage :
    cofibrations BoolSquareRightProper =
      (cofibrations BoolSquareLeftProperᵒᵖ).inverseImage dualEquiv.functor := by
  ext X Y f
  change cofibrations BoolSquareRightProper f ↔
    cofibrations BoolSquareLeftProperᵒᵖ (dualEquiv.functor.map f)
  rw [← cofibration_iff, ← cofibration_iff, cofibration_iff', ← fibration_unop_iff,
    BoolSquareLeftProper.fibration_iff']
  exact cof_iff_compl (toPair X) (toPair Y)

private lemma fibrations_eq_inverseImage :
    fibrations BoolSquareRightProper =
      (fibrations BoolSquareLeftProperᵒᵖ).inverseImage dualEquiv.functor := by
  ext X Y f
  change fibrations BoolSquareRightProper f ↔
    fibrations BoolSquareLeftProperᵒᵖ (dualEquiv.functor.map f)
  rw [← fibration_iff, ← fibration_iff, fibration_iff', ← cofibration_unop_iff,
    BoolSquareLeftProper.cofibration_iff']

private lemma weakEquivalences_eq_inverseImage :
    weakEquivalences BoolSquareRightProper =
      (weakEquivalences BoolSquareLeftProperᵒᵖ).inverseImage dualEquiv.functor := by
  ext X Y f
  change weakEquivalences BoolSquareRightProper f ↔
    weakEquivalences BoolSquareLeftProperᵒᵖ (dualEquiv.functor.map f)
  rw [← weakEquivalence_iff, ← weakEquivalence_iff, weakEquivalence_iff',
    ← weakEquivalences_unop_iff, BoolSquareLeftProper.weakEquivalence_iff',
    ← toPair_inj, ← BoolSquareLeftProper.toPair_inj]
  exact weq_iff_compl (toPair X) (toPair Y)

/-- Closed model category structure on `BoolSquareRightProper`, transported from
`BoolSquareLeftProperᵒᵖ` along `dualEquiv`. -/
instance instModelCategory : ModelCategory BoolSquareRightProper :=
  ModelCategory.transport dualEquiv
    (by exact cofibrations_eq_inverseImage) (by exact fibrations_eq_inverseImage)
    (by exact weakEquivalences_eq_inverseImage)

/-- `BoolSquareRightProper` is right proper. -/
instance instIsRightProper : IsRightProper BoolSquareRightProper :=
  ModelCategory.isRightProper_transport dualEquiv
    cofibrations_eq_inverseImage fibrations_eq_inverseImage weakEquivalences_eq_inverseImage

/-- `BoolSquareRightProper` is *not* left proper. -/
theorem not_isLeftProper : ¬ IsLeftProper BoolSquareRightProper := by
  rw [ModelCategory.isLeftProper_transport_iff dualEquiv
      cofibrations_eq_inverseImage fibrations_eq_inverseImage weakEquivalences_eq_inverseImage,
    isLeftProper_op_iff]
  exact BoolSquareLeftProper.not_isRightProper

/-- `BoolSquareRightProper` is not proper. -/
theorem not_isProper : ¬ IsProper BoolSquareRightProper := fun h ↦ not_isLeftProper h.toIsLeftProper

end BoolSquareRightProper

/-- The discrete homotopy model structure on `Bool × Bool` is proper. -/
theorem isProper_discreteHomotopy_boolProd : IsProper (DiscreteHomotopy (Bool × Bool)) :=
  inferInstance

/-- The product model category `BoolSquareLeftProper × BoolSquareRightProper` is neither left
proper nor right proper. -/
theorem not_isLeftProper_and_not_isRightProper_boolSquareProd :
    ¬ IsLeftProper (BoolSquareLeftProper × BoolSquareRightProper) ∧
      ¬ IsRightProper (BoolSquareLeftProper × BoolSquareRightProper) := by
  rw [isLeftProper_prod_iff, isRightProper_prod_iff]
  exact ⟨fun h ↦ BoolSquareRightProper.not_isLeftProper h.2,
    fun h ↦ BoolSquareLeftProper.not_isRightProper h.1⟩

/-- Complete separation of the four properness regimes (`IsProper`,
`IsLeftProper ∧ ¬ IsRightProper`, `¬ IsLeftProper ∧ IsRightProper`, and
`¬ IsLeftProper ∧ ¬ IsRightProper`) on finite `[Nontrivial]` model categories. -/
theorem properness_four_regime_separation :
    (Nontrivial (DiscreteHomotopy (Bool × Bool)) ∧
      IsProper (DiscreteHomotopy (Bool × Bool))) ∧
    (Nontrivial BoolSquareLeftProper ∧
      IsLeftProper BoolSquareLeftProper ∧ ¬ IsRightProper BoolSquareLeftProper) ∧
    (Nontrivial BoolSquareRightProper ∧
      ¬ IsLeftProper BoolSquareRightProper ∧ IsRightProper BoolSquareRightProper) ∧
    (Nontrivial (BoolSquareLeftProper × BoolSquareRightProper) ∧
      ¬ IsLeftProper (BoolSquareLeftProper × BoolSquareRightProper) ∧
      ¬ IsRightProper (BoolSquareLeftProper × BoolSquareRightProper)) :=
  ⟨⟨inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, BoolSquareLeftProper.not_isRightProper⟩,
    ⟨inferInstance, BoolSquareRightProper.not_isLeftProper, inferInstance⟩,
    ⟨inferInstance, not_isLeftProper_and_not_isRightProper_boolSquareProd.1,
      not_isLeftProper_and_not_isRightProper_boolSquareProd.2⟩⟩

end HomotopicalAlgebra
