module

public import PaperLib.CategoryTheory.Logic.ToposExactness
public import Mathlib.CategoryTheory.EquivalenceRelation

/-!
# Internal Relations, Preorders, Adjunctions, and Sup-Lattices

This module develops the calculus of internal relations, preordered objects, internal adjunctions,
monads, comonads, and segment morphisms on power objects in categories with finite limits (in
particular regular categories and elementary topoi):

- **Internal relation calculus**: pullback characterization `Subobject.factors_iff_pullback_eq_top`,
  opposite relation `Subobject.relOp`, relational composition `Subobject.relComp`, reflexivity
  `Subobject.IsReflexiveRel`, symmetry `Subobject.IsSymmetricRel`, transitivity
  `Subobject.IsTransitiveRel`, preorders `Subobject.IsPreorderRel`, equivalence relations
  `Subobject.IsEquivRel`, equivalence with Mathlib's `CategoryTheory.EquivalenceRelation`
  (`Subobject.isEquivRel_iff_isEquivalenceRelation`), classifying predicates `Subobject.relPred`,
  and `PowerObject.leRelSubobject`.
- **Upsegment and downsegment morphisms and membership characterization**:
  `PowerObject.prod_lift_memPred_eq_trueConst_iff`,
  `PowerObject.prod_lift_comp_memPred_eq_trueConst_iff`, `PowerObject.downsegment`,
  `PowerObject.upsegment`, `PowerObject.downsegment_diag_eq_singleton`, and
  `PowerObject.IsSymmetricRel.upsegment_eq_downsegment`.
- **Internal monotonicity, adjunctions, monads, comonads, and sup-lattices**:
  `Subobject.IsInternalMonotone`, `Subobject.IsInternalAdjunction`, `Subobject.IsInternalComonad`,
  `Subobject.IsInternalMonad`, functoriality and internal adjunctions `∃_f ⊣ P(f) ⊣ ∀_f` on power
  objects, and internal sup-lattices and sup-lattice homomorphisms
  (`Subobject.IsInternalSupLattice`, `Subobject.IsInternalSupLatticeHom`).

## Main declarations

- `CategoryTheory.Subobject.factors_iff_pullback_eq_top`, `CategoryTheory.Subobject.relOp`,
  `CategoryTheory.Subobject.relComp`, `CategoryTheory.Subobject.IsReflexiveRel`,
  `CategoryTheory.Subobject.IsSymmetricRel`, `CategoryTheory.Subobject.IsTransitiveRel`,
  `CategoryTheory.Subobject.IsPreorderRel`, `CategoryTheory.Subobject.IsEquivRel`,
  `CategoryTheory.Subobject.isEquivRel_iff_isEquivalenceRelation`,
  `CategoryTheory.Subobject.relPred`, `CategoryTheory.Subobject.prod_lift_relPred_eq_trueConst_iff`,
  `CategoryTheory.PowerObject.leRelSubobject`,
  `CategoryTheory.PowerObject.isPreorderRel_leRelSubobject`
- `CategoryTheory.PowerObject.prod_lift_memPred_eq_trueConst_iff`,
  `CategoryTheory.PowerObject.prod_lift_comp_memPred_eq_trueConst_iff`,
  `CategoryTheory.PowerObject.downsegment`, `CategoryTheory.PowerObject.upsegment`,
  `CategoryTheory.PowerObject.downsegment_diag_eq_singleton`,
  `CategoryTheory.PowerObject.IsSymmetricRel.upsegment_eq_downsegment`
- `CategoryTheory.Subobject.IsInternalMonotone`, `CategoryTheory.Subobject.IsInternalAdjunction`,
  `CategoryTheory.Subobject.IsInternalComonad`, `CategoryTheory.Subobject.IsInternalMonad`,
  `CategoryTheory.Subobject.IsInternalSupLattice`,
  `CategoryTheory.Subobject.IsInternalSupLatticeHom`
- `CategoryTheory.PowerObject.invImage_isInternalMonotone`,
  `CategoryTheory.PowerObject.downsegment_isInternalMonotone`,
  `CategoryTheory.PowerObject.upsegment_isInternalMonotone`,
  `CategoryTheory.PowerObject.existsImage_isInternalMonotone`,
  `CategoryTheory.PowerObject.forallImage_isInternalMonotone`,
  `CategoryTheory.PowerObject.isInternalAdjunction_existsImage_invImage`,
  `CategoryTheory.PowerObject.isInternalAdjunction_invImage_forallImage`

## References

* Michael J. Lambert, *A Topos-Theoretic Semantics of Intuitionistic Modal Logic with an
  Application to the Logic of Branching Spacetime*, arXiv:2410.13078 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Category Limits

/-! ### 1. Internal Relation Calculus and Preorders -/

namespace Subobject

section InternalRelations

variable {C : Type u} [Category.{v} C]

section DiagProducts

variable [HasBinaryProducts C]

/-- A relation `r : Subobject (Limits.prod X X)` is internally reflexive if the diagonal
`Limits.diag X` factors through `r` (equivalently `Subobject.mk (Limits.diag X) ≤ r`). -/
def IsReflexiveRel {X : C} (r : Subobject (Limits.prod X X)) : Prop :=
  Subobject.mk (Limits.diag X) ≤ r

/-- Definitional unfolding of `Subobject.IsReflexiveRel`. -/
@[grind =]
theorem isReflexiveRel_iff {X : C} (r : Subobject (Limits.prod X X)) :
    r.IsReflexiveRel ↔ Subobject.mk (Limits.diag X) ≤ r := Iff.rfl

/-- Reflexivity in terms of generalized elements: `r.IsReflexiveRel` iff `r.Factors ⟨a, a⟩` for all
generalized elements `a : W ⟶ X`. -/
theorem isReflexiveRel_iff_factors {X : C} (r : Subobject (Limits.prod X X)) :
    r.IsReflexiveRel ↔ ∀ ⦃W : C⦄ (a : W ⟶ X), r.Factors (Limits.prod.lift a a) := by
  constructor
  · intro hr W a
    have hdiag : Limits.prod.lift a a = a ≫ Limits.diag X := by
      apply Limits.prod.hom_ext <;> simp
    rw [hdiag]
    exact Subobject.factors_of_factors_right a
      (Subobject.factors_of_le _ hr (Subobject.mk_factors_self (Limits.diag X)))
  · intro h
    refine Subobject.le_of_factors ?_
    rw [← Subobject.underlyingIso_hom_comp_eq_mk]
    exact Subobject.factors_of_factors_right _ (by simpa only [Limits.diag] using h (𝟙 X))

/-- The diagonal relation `Subobject.mk (Limits.diag X)` is reflexive. -/
theorem isReflexiveRel_diag (X : C) : (Subobject.mk (Limits.diag X)).IsReflexiveRel := le_rfl

end DiagProducts

section PullbacksOnly

variable [HasPullbacks C]

/-- A morphism `f : W ⟶ X` factors through a subobject `S : Subobject X` if and only if
the pullback `(Subobject.pullback f).obj S` equals `⊤`. -/
theorem factors_iff_pullback_eq_top {X W : C} (S : Subobject X) (f : W ⟶ X) :
    S.Factors f ↔ (Subobject.pullback f).obj S = ⊤ := by
  constructor
  · intro h
    rw [eq_top_iff]
    refine Subobject.le_of_factors ((pullback_factors_iff f S _).mpr ?_)
    exact Subobject.factors_of_factors_right _ h
  · intro heq
    have htop : ((Subobject.pullback f).obj S).Factors (𝟙 W) := by
      rw [heq, Subobject.top_eq_id]
      exact Subobject.mk_factors_self (𝟙 W)
    simpa using (pullback_factors_iff f S (𝟙 W)).mp htop

end PullbacksOnly

section Pullbacks

variable [HasPullbacks C] [HasBinaryProducts C]

/-- The opposite (converse) relation `r† : Subobject (Limits.prod Y X)` of a relation
`r : Subobject (Limits.prod X Y)`. -/
noncomputable def relOp {X Y : C} (r : Subobject (Limits.prod X Y)) :
    Subobject (Limits.prod Y X) :=
  (Subobject.pullback (Limits.prod.braiding Y X).hom).obj r

/-- Definitional unfolding of `Subobject.relOp r`. -/
theorem relOp_def {X Y : C} (r : Subobject (Limits.prod X Y)) :
    r.relOp = (Subobject.pullback (Limits.prod.braiding Y X).hom).obj r := rfl

/-- Double opposite of a relation recovers the original relation: `r.relOp.relOp = r`. -/
@[simp, grind =]
theorem relOp_relOp {X Y : C} (r : Subobject (Limits.prod X Y)) : r.relOp.relOp = r := by
  rw [relOp_def, relOp_def, ← Subobject.pullback_comp]
  have hid : (Limits.prod.braiding X Y).hom ≫ (Limits.prod.braiding Y X).hom =
      𝟙 (Limits.prod X Y) := by
    apply Limits.prod.hom_ext <;> simp
  rw [hid, Subobject.pullback_id]

/-- Monotonicity of `Subobject.relOp`. -/
theorem relOp_mono {X Y : C} {r s : Subobject (Limits.prod X Y)} (h : r ≤ s) :
    r.relOp ≤ s.relOp :=
  (Subobject.pullback _).monotone h

/-- Inclusion of opposite relations: `r.relOp ≤ s.relOp ↔ r ≤ s`. -/
@[simp, grind =]
theorem relOp_le_relOp_iff {X Y : C} (r s : Subobject (Limits.prod X Y)) :
    r.relOp ≤ s.relOp ↔ r ≤ s :=
  ⟨fun h ↦ by simpa only [relOp_relOp] using relOp_mono h, relOp_mono⟩

/-- Factorization through `r.relOp` swaps the pair components. -/
@[simp, grind =]
theorem relOp_factors_prod_lift_iff {X Y W : C} (r : Subobject (Limits.prod X Y))
    (b : W ⟶ Y) (a : W ⟶ X) :
    r.relOp.Factors (Limits.prod.lift b a) ↔ r.Factors (Limits.prod.lift a b) := by
  rw [relOp_def, pullback_factors_iff]
  have hbraid : Limits.prod.lift b a ≫ (Limits.prod.braiding Y X).hom = Limits.prod.lift a b := by
    apply Limits.prod.hom_ext <;> simp
  rw [hbraid]

/-- A relation `r : Subobject (Limits.prod X X)` is internally symmetric if `r.relOp ≤ r`. -/
def IsSymmetricRel {X : C} (r : Subobject (Limits.prod X X)) : Prop :=
  r.relOp ≤ r

/-- Definitional unfolding of `Subobject.IsSymmetricRel`. -/
@[grind =]
theorem isSymmetricRel_iff {X : C} (r : Subobject (Limits.prod X X)) :
    r.IsSymmetricRel ↔ r.relOp ≤ r := Iff.rfl

/-- Symmetry forces `r.relOp = r`. -/
theorem IsSymmetricRel.relOp_eq {X : C} {r : Subobject (Limits.prod X X)}
    (hr : r.IsSymmetricRel) : r.relOp = r := by
  refine le_antisymm hr ?_
  have h1 : r.relOp.relOp ≤ r.relOp := relOp_mono hr
  simpa only [relOp_relOp] using h1

/-- Symmetry characterization: `r.IsSymmetricRel ↔ r.relOp = r`. -/
theorem isSymmetricRel_iff_relOp_eq {X : C} (r : Subobject (Limits.prod X X)) :
    r.IsSymmetricRel ↔ r.relOp = r :=
  ⟨IsSymmetricRel.relOp_eq, fun h ↦ h.le⟩

/-- Symmetry in terms of generalized elements: `r.IsSymmetricRel` iff `r.Factors ⟨a, b⟩ →
r.Factors ⟨b, a⟩` for all `a, b : W ⟶ X`. -/
theorem isSymmetricRel_iff_factors {X : C} (r : Subobject (Limits.prod X X)) :
    r.IsSymmetricRel ↔
      ∀ ⦃W : C⦄ (a b : W ⟶ X),
        r.Factors (Limits.prod.lift a b) → r.Factors (Limits.prod.lift b a) := by
  constructor
  · intro hr W a b hab
    have h1 : r.relOp.Factors (Limits.prod.lift b a) := (relOp_factors_prod_lift_iff r b a).mpr hab
    exact Subobject.factors_of_le _ hr h1
  · intro h
    refine Subobject.le_of_factors ?_
    have har : r.relOp.arrow =
        Limits.prod.lift (r.relOp.arrow ≫ Limits.prod.fst) (r.relOp.arrow ≫ Limits.prod.snd) := by
      apply Limits.prod.hom_ext <;> simp
    rw [har]
    refine h _ _ ?_
    rw [← relOp_factors_prod_lift_iff, ← har]
    exact Subobject.factors_self r.relOp

/-- The diagonal relation `Subobject.mk (Limits.diag X)` is symmetric. -/
theorem isSymmetricRel_diag (X : C) : (Subobject.mk (Limits.diag X)).IsSymmetricRel := by
  rw [isSymmetricRel_iff_factors]
  intro W a b h
  change ∃ k : W ⟶ X, k ≫ Limits.diag X = Limits.prod.lift a b at h
  obtain ⟨k, hk⟩ := h
  have hk1 : k = a := by
    have h1 := hk =≫ Limits.prod.fst
    rw [assoc] at h1
    simpa [Limits.diag] using h1
  have hk2 : k = b := by
    have h2 := hk =≫ Limits.prod.snd
    rw [assoc] at h2
    simpa [Limits.diag] using h2
  have hfac : k ≫ Limits.diag X = Limits.prod.lift b a := by
    apply Limits.prod.hom_ext
    · rw [assoc]; simpa [Limits.diag] using hk2
    · rw [assoc]; simpa [Limits.diag] using hk1
  rw [← hfac]
  exact Subobject.factors_of_factors_right k (Subobject.mk_factors_self (Limits.diag X))

end Pullbacks

section Composition

variable [HasFiniteLimits C] [HasImages C]

/-- Relational composition `r ⊗ s : Subobject (Limits.prod X Z)` of
`r : Subobject (Limits.prod X Y)` and `s : Subobject (Limits.prod Y Z)`, formed as the image of
`⟨fst ≫ r₁, snd ≫ s₂⟩` on the pullback of `r₂ : r ⟶ Y` and `s₁ : s ⟶ Y`. -/
noncomputable def relComp {X Y Z : C} (r : Subobject (Limits.prod X Y))
    (s : Subobject (Limits.prod Y Z)) : Subobject (Limits.prod X Z) :=
  imageSubobject
    (Limits.prod.lift
      (Limits.pullback.fst (r.arrow ≫ Limits.prod.snd) (s.arrow ≫ Limits.prod.fst) ≫
        r.arrow ≫ Limits.prod.fst)
      (Limits.pullback.snd (r.arrow ≫ Limits.prod.snd) (s.arrow ≫ Limits.prod.fst) ≫
        s.arrow ≫ Limits.prod.snd))

/-- Definitional unfolding of `Subobject.relComp r s`. -/
theorem relComp_def {X Y Z : C} (r : Subobject (Limits.prod X Y))
    (s : Subobject (Limits.prod Y Z)) :
    r.relComp s = imageSubobject
      (Limits.prod.lift
        (Limits.pullback.fst (r.arrow ≫ Limits.prod.snd) (s.arrow ≫ Limits.prod.fst) ≫
          r.arrow ≫ Limits.prod.fst)
        (Limits.pullback.snd (r.arrow ≫ Limits.prod.snd) (s.arrow ≫ Limits.prod.fst) ≫
          s.arrow ≫ Limits.prod.snd)) := rfl

/-- If `⟨a, b⟩` factors through `r` and `⟨b, c⟩` factors through `s`, then `⟨a, c⟩` factors
through `r.relComp s`. -/
theorem relComp_factors_of_factors {X Y Z W : C} {r : Subobject (Limits.prod X Y)}
    {s : Subobject (Limits.prod Y Z)} {a : W ⟶ X} {b : W ⟶ Y} {c : W ⟶ Z}
    (hr : r.Factors (Limits.prod.lift a b)) (hs : s.Factors (Limits.prod.lift b c)) :
    (r.relComp s).Factors (Limits.prod.lift a c) := by
  let p : W ⟶ Limits.pullback (r.arrow ≫ Limits.prod.snd) (s.arrow ≫ Limits.prod.fst) :=
    Limits.pullback.lift (r.factorThru _ hr) (s.factorThru _ hs) (by
      calc r.factorThru _ hr ≫ r.arrow ≫ Limits.prod.snd
        _ = (r.factorThru _ hr ≫ r.arrow) ≫ Limits.prod.snd := (assoc _ _ _).symm
        _ = b := by rw [Subobject.factorThru_arrow, Limits.prod.lift_snd]
        _ = (s.factorThru _ hs ≫ s.arrow) ≫ Limits.prod.fst := by
              rw [Subobject.factorThru_arrow, Limits.prod.lift_fst]
        _ = s.factorThru _ hs ≫ s.arrow ≫ Limits.prod.fst := assoc _ _ _)
  have hcomp : p ≫ Limits.prod.lift
      (Limits.pullback.fst (r.arrow ≫ Limits.prod.snd) (s.arrow ≫ Limits.prod.fst) ≫
        r.arrow ≫ Limits.prod.fst)
      (Limits.pullback.snd (r.arrow ≫ Limits.prod.snd) (s.arrow ≫ Limits.prod.fst) ≫
        s.arrow ≫ Limits.prod.snd) = Limits.prod.lift a c := by
    apply Limits.prod.hom_ext
    · simp only [p, assoc, Limits.prod.lift_fst, Limits.pullback.lift_fst_assoc]
      rw [← assoc (r.factorThru _ hr) r.arrow, Subobject.factorThru_arrow]
      simp
    · simp only [p, assoc, Limits.prod.lift_snd, Limits.pullback.lift_snd_assoc]
      rw [← assoc (s.factorThru _ hs) s.arrow, Subobject.factorThru_arrow]
      simp
  rw [relComp_def, ← hcomp]
  exact factors_of_factors_right p
    (by simpa only [id_comp] using imageSubobject_factors_comp_self _ (𝟙 _))

/-- Monotonicity of relational composition `Subobject.relComp`. -/
theorem relComp_mono {X Y Z : C} {r₁ r₂ : Subobject (Limits.prod X Y)}
    {s₁ s₂ : Subobject (Limits.prod Y Z)} (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) :
    r₁.relComp s₁ ≤ r₂.relComp s₂ := by
  let P := Limits.pullback (r₁.arrow ≫ Limits.prod.snd) (s₁.arrow ≫ Limits.prod.fst)
  let k : P ⟶ Limits.pullback (r₂.arrow ≫ Limits.prod.snd) (s₂.arrow ≫ Limits.prod.fst) :=
    Limits.pullback.lift
      (Limits.pullback.fst _ _ ≫ Subobject.ofLE r₁ r₂ hr)
      (Limits.pullback.snd _ _ ≫ Subobject.ofLE s₁ s₂ hs)
      (by
        simp only [assoc, Subobject.ofLE_arrow_assoc]
        exact Limits.pullback.condition)
  rw [relComp_def, relComp_def]
  refine imageSubobject_le _ (k ≫ factorThruImageSubobject _) ?_
  rw [assoc, imageSubobject_arrow_comp]
  apply Limits.prod.hom_ext
  · simp [k]
  · simp [k]

/-- A relation `r : Subobject (Limits.prod X X)` is internally transitive if `r.relComp r ≤ r`. -/
def IsTransitiveRel {X : C} (r : Subobject (Limits.prod X X)) : Prop :=
  r.relComp r ≤ r

/-- Definitional unfolding of `Subobject.IsTransitiveRel`. -/
@[grind =]
theorem isTransitiveRel_iff {X : C} (r : Subobject (Limits.prod X X)) :
    r.IsTransitiveRel ↔ r.relComp r ≤ r := Iff.rfl

/-- Generalized-element form of transitivity: if `r.IsTransitiveRel` and `r.Factors ⟨a, b⟩` and
`r.Factors ⟨b, c⟩`, then `r.Factors ⟨a, c⟩`. -/
theorem IsTransitiveRel.factors_trans {X W : C} {r : Subobject (Limits.prod X X)}
    (ht : r.IsTransitiveRel) {a b c : W ⟶ X} (hab : r.Factors (Limits.prod.lift a b))
    (hbc : r.Factors (Limits.prod.lift b c)) : r.Factors (Limits.prod.lift a c) :=
  Subobject.factors_of_le _ ht (relComp_factors_of_factors hab hbc)

/-- Characterization of `r.IsTransitiveRel` via generalized elements. -/
theorem isTransitiveRel_iff_factors {X : C} (r : Subobject (Limits.prod X X)) :
    r.IsTransitiveRel ↔
      ∀ ⦃W : C⦄ (a b c : W ⟶ X),
        r.Factors (Limits.prod.lift a b) → r.Factors (Limits.prod.lift b c) →
        r.Factors (Limits.prod.lift a c) := by
  refine ⟨fun ht W a b c hab hbc ↦ ht.factors_trans hab hbc, fun h ↦ ?_⟩
  rw [isTransitiveRel_iff, relComp_def]
  let a : Limits.pullback (r.arrow ≫ Limits.prod.snd) (r.arrow ≫ Limits.prod.fst) ⟶ X :=
    Limits.pullback.fst _ _ ≫ r.arrow ≫ Limits.prod.fst
  let b : Limits.pullback (r.arrow ≫ Limits.prod.snd) (r.arrow ≫ Limits.prod.fst) ⟶ X :=
    Limits.pullback.fst _ _ ≫ r.arrow ≫ Limits.prod.snd
  let c : Limits.pullback (r.arrow ≫ Limits.prod.snd) (r.arrow ≫ Limits.prod.fst) ⟶ X :=
    Limits.pullback.snd _ _ ≫ r.arrow ≫ Limits.prod.snd
  have hab : r.Factors (Limits.prod.lift a b) := by
    have heq : Limits.prod.lift a b = Limits.pullback.fst _ _ ≫ r.arrow := by
      apply Limits.prod.hom_ext <;> simp [a, b]
    rw [heq]
    exact Subobject.factors_of_factors_right _ (Subobject.factors_self r)
  have hbc : r.Factors (Limits.prod.lift b c) := by
    have hb : b = Limits.pullback.snd _ _ ≫ r.arrow ≫ Limits.prod.fst := Limits.pullback.condition
    have heq : Limits.prod.lift b c = Limits.pullback.snd _ _ ≫ r.arrow := by
      apply Limits.prod.hom_ext
      · simp [hb]
      · simp [c]
    rw [heq]
    exact Subobject.factors_of_factors_right _ (Subobject.factors_self r)
  have hac := h a b c hab hbc
  exact imageSubobject_le _ (r.factorThru _ hac) (r.factorThru_arrow _ hac)

/-- An internal preorder is a reflexive and transitive relation
`r : Subobject (Limits.prod X X)`. -/
def IsPreorderRel {X : C} (r : Subobject (Limits.prod X X)) : Prop :=
  r.IsReflexiveRel ∧ r.IsTransitiveRel

/-- Definitional unfolding of `Subobject.IsPreorderRel`. -/
@[grind =]
theorem isPreorderRel_iff {X : C} (r : Subobject (Limits.prod X X)) :
    r.IsPreorderRel ↔ r.IsReflexiveRel ∧ r.IsTransitiveRel := Iff.rfl

/-- An internal equivalence relation is a reflexive, symmetric, and transitive relation
`r : Subobject (Limits.prod X X)`. -/
def IsEquivRel {X : C} (r : Subobject (Limits.prod X X)) : Prop :=
  r.IsReflexiveRel ∧ r.IsSymmetricRel ∧ r.IsTransitiveRel

/-- Definitional unfolding of `Subobject.IsEquivRel`. -/
@[grind =]
theorem isEquivRel_iff {X : C} (r : Subobject (Limits.prod X X)) :
    r.IsEquivRel ↔ r.IsReflexiveRel ∧ r.IsSymmetricRel ∧ r.IsTransitiveRel := Iff.rfl

/-- Every internal equivalence relation is an internal preorder. -/
theorem IsEquivRel.toIsPreorderRel {X : C} {r : Subobject (Limits.prod X X)}
    (hr : r.IsEquivRel) : r.IsPreorderRel :=
  ⟨hr.1, hr.2.2⟩

/-- The diagonal relation `Subobject.mk (Limits.diag X)` is transitive. -/
theorem isTransitiveRel_diag (X : C) : (Subobject.mk (Limits.diag X)).IsTransitiveRel := by
  rw [isTransitiveRel_iff_factors]
  intro W a b c hab hbc
  change ∃ k₁ : W ⟶ X, k₁ ≫ Limits.diag X = Limits.prod.lift a b at hab
  change ∃ k₂ : W ⟶ X, k₂ ≫ Limits.diag X = Limits.prod.lift b c at hbc
  obtain ⟨k₁, hk₁⟩ := hab
  obtain ⟨k₂, hk₂⟩ := hbc
  have ha : k₁ = a := by
    have h := hk₁ =≫ Limits.prod.fst
    rw [assoc] at h
    simpa [Limits.diag] using h
  have hb₁ : k₁ = b := by
    have h := hk₁ =≫ Limits.prod.snd
    rw [assoc] at h
    simpa [Limits.diag] using h
  have hb₂ : k₂ = b := by
    have h := hk₂ =≫ Limits.prod.fst
    rw [assoc] at h
    simpa [Limits.diag] using h
  have hc : k₂ = c := by
    have h := hk₂ =≫ Limits.prod.snd
    rw [assoc] at h
    simpa [Limits.diag] using h
  have hfac : k₁ ≫ Limits.diag X = Limits.prod.lift a c := by
    apply Limits.prod.hom_ext
    · rw [assoc]; simpa [Limits.diag] using ha
    · rw [assoc]; simpa [Limits.diag] using hb₁.trans (hb₂.symm.trans hc)
  rw [← hfac]
  exact Subobject.factors_of_factors_right k₁ (Subobject.mk_factors_self (Limits.diag X))

/-- The diagonal relation `Subobject.mk (Limits.diag X)` is an internal equivalence relation. -/
theorem isEquivRel_diag (X : C) : (Subobject.mk (Limits.diag X)).IsEquivRel :=
  ⟨isReflexiveRel_diag X, isSymmetricRel_diag X, isTransitiveRel_diag X⟩

/-- Bridge to Mathlib's `CategoryTheory.EquivalenceRelation`: an internal relation
`r : Subobject (Limits.prod X X)` satisfies `r.IsEquivRel` if and only if its coordinate
projections `(r.arrow ≫ Limits.prod.fst, r.arrow ≫ Limits.prod.snd)` form a
`CategoryTheory.IsEquivalenceRelation`. -/
theorem isEquivRel_iff_isEquivalenceRelation {X : C} (r : Subobject (Limits.prod X X)) :
    r.IsEquivRel ↔
      IsEquivalenceRelation (r.arrow ≫ Limits.prod.fst) (r.arrow ≫ Limits.prod.snd) := by
  let p₁ : (r : C) ⟶ X := r.arrow ≫ Limits.prod.fst
  let p₂ : (r : C) ⟶ X := r.arrow ≫ Limits.prod.snd
  have hjm : JointlyMono₂ p₁ p₂ :=
    ⟨fun Y f g h₁ h₂ ↦ (cancel_mono r.arrow).mp (Limits.prod.hom_ext (by simpa [p₁] using h₁)
      (by simpa [p₂] using h₂))⟩
  constructor
  · rintro ⟨hrefl, hsymm, htrans⟩
    rw [isReflexiveRel_iff_factors] at hrefl
    have hrefl' : ReflexiveRelation p₁ p₂ :=
      { __ := hjm
        r := r.factorThru (Limits.diag X) (hrefl (𝟙 X))
        reflexivity₁ := by
          change r.factorThru (Limits.diag X) _ ≫ r.arrow ≫ Limits.prod.fst = 𝟙 X
          rw [← assoc, r.factorThru_arrow]
          simp [Limits.diag]
        reflexivity₂ := by
          change r.factorThru (Limits.diag X) _ ≫ r.arrow ≫ Limits.prod.snd = 𝟙 X
          rw [← assoc, r.factorThru_arrow]
          simp [Limits.diag] }
    have hsymm_fac : r.Factors (Limits.prod.lift p₂ p₁) := by
      have hs := (isSymmetricRel_iff_factors r).mp hsymm p₁ p₂
      have har : Limits.prod.lift p₁ p₂ = r.arrow := by
        apply Limits.prod.hom_ext <;> simp [p₁, p₂]
      rw [har] at hs
      exact hs (Subobject.factors_self r)
    have hsymm' : SymmetricRelation p₁ p₂ :=
      { __ := hjm
        s := r.factorThru _ hsymm_fac
        symmetry₁ := by
          change r.factorThru _ hsymm_fac ≫ r.arrow ≫ Limits.prod.fst = p₂
          rw [← assoc, r.factorThru_arrow, Limits.prod.lift_fst]
        symmetry₂ := by
          change r.factorThru _ hsymm_fac ≫ r.arrow ≫ Limits.prod.snd = p₁
          rw [← assoc, r.factorThru_arrow, Limits.prod.lift_snd] }
    have htrans_fac : r.Factors (Limits.prod.lift (Limits.pullback.fst p₂ p₁ ≫ p₁)
        (Limits.pullback.snd p₂ p₁ ≫ p₂)) := by
      rw [isTransitiveRel_iff_factors] at htrans
      have h1 : r.Factors (Limits.prod.lift (Limits.pullback.fst p₂ p₁ ≫ p₁)
          (Limits.pullback.fst p₂ p₁ ≫ p₂)) := by
        have heq : Limits.prod.lift (Limits.pullback.fst p₂ p₁ ≫ p₁)
              (Limits.pullback.fst p₂ p₁ ≫ p₂) = Limits.pullback.fst p₂ p₁ ≫ r.arrow := by
          apply Limits.prod.hom_ext <;> simp [p₁, p₂]
        rw [heq]
        exact Subobject.factors_of_factors_right _ (Subobject.factors_self r)
      have h2 : r.Factors (Limits.prod.lift (Limits.pullback.fst p₂ p₁ ≫ p₂)
          (Limits.pullback.snd p₂ p₁ ≫ p₂)) := by
        have heq : Limits.prod.lift (Limits.pullback.fst p₂ p₁ ≫ p₂)
              (Limits.pullback.snd p₂ p₁ ≫ p₂) = Limits.pullback.snd p₂ p₁ ≫ r.arrow := by
          apply Limits.prod.hom_ext
          · simp only [Limits.prod.lift_fst, assoc, p₁]
            exact Limits.pullback.condition
          · simp [p₂]
        rw [heq]
        exact Subobject.factors_of_factors_right _ (Subobject.factors_self r)
      exact htrans _ _ _ h1 h2
    have htrans' : TransitiveRelation p₁ p₂ :=
      { __ := hjm
        c := PullbackCone.mk (Limits.pullback.fst p₂ p₁) (Limits.pullback.snd p₂ p₁)
          Limits.pullback.condition
        isLimit := Limits.pullbackIsPullback p₂ p₁
        t := r.factorThru _ htrans_fac
        transitivity₁ := by
          change r.factorThru _ htrans_fac ≫ r.arrow ≫ Limits.prod.fst =
            Limits.pullback.fst p₂ p₁ ≫ p₁
          rw [← assoc, r.factorThru_arrow, Limits.prod.lift_fst]
        transitivity₂ := by
          change r.factorThru _ htrans_fac ≫ r.arrow ≫ Limits.prod.snd =
            Limits.pullback.snd p₂ p₁ ≫ p₂
          rw [← assoc, r.factorThru_arrow, Limits.prod.lift_snd] }
    exact ⟨⟨{ __ := hrefl', __ := hsymm', __ := htrans' }⟩⟩
  · intro ⟨⟨eq⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [isReflexiveRel_iff]
      refine Subobject.le_of_comm ((Subobject.underlyingIso (Limits.diag X)).hom ≫ eq.r) ?_
      rw [assoc]
      have har : eq.r ≫ r.arrow = Limits.diag X := by
        apply Limits.prod.hom_ext
        · simp only [Limits.diag, Limits.prod.lift_fst, assoc]
          exact eq.reflexivity₁
        · simp only [Limits.diag, Limits.prod.lift_snd, assoc]
          exact eq.reflexivity₂
      rw [har, Subobject.underlyingIso_hom_comp_eq_mk]
    · rw [isSymmetricRel_iff_factors]
      intro W a b hab
      have hfac : (r.factorThru _ hab ≫ eq.s) ≫ r.arrow = Limits.prod.lift b a := by
        apply Limits.prod.hom_ext
        · calc ((r.factorThru _ hab ≫ eq.s) ≫ r.arrow) ≫ Limits.prod.fst
            _ = (r.factorThru _ hab ≫ eq.s) ≫ p₁ := assoc _ _ _
            _ = r.factorThru _ hab ≫ (eq.s ≫ p₁) := assoc _ _ _
            _ = r.factorThru _ hab ≫ p₂ := by rw [eq.symmetry₁]
            _ = (r.factorThru _ hab ≫ r.arrow) ≫ Limits.prod.snd := (assoc _ _ _).symm
            _ = Limits.prod.lift b a ≫ Limits.prod.fst := by
                  rw [r.factorThru_arrow, Limits.prod.lift_snd, Limits.prod.lift_fst]
        · calc ((r.factorThru _ hab ≫ eq.s) ≫ r.arrow) ≫ Limits.prod.snd
            _ = (r.factorThru _ hab ≫ eq.s) ≫ p₂ := assoc _ _ _
            _ = r.factorThru _ hab ≫ (eq.s ≫ p₂) := assoc _ _ _
            _ = r.factorThru _ hab ≫ p₁ := by rw [eq.symmetry₂]
            _ = (r.factorThru _ hab ≫ r.arrow) ≫ Limits.prod.fst := (assoc _ _ _).symm
            _ = Limits.prod.lift b a ≫ Limits.prod.snd := by
                  rw [r.factorThru_arrow, Limits.prod.lift_fst, Limits.prod.lift_snd]
      rw [← hfac]
      exact Subobject.factors_of_factors_right _ (Subobject.factors_self r)
    · rw [isTransitiveRel_iff_factors]
      intro W a b c hab hbc
      let u : W ⟶ eq.c.pt := eq.isLimit.lift (PullbackCone.mk (r.factorThru _ hab)
        (r.factorThru _ hbc) (by
          calc r.factorThru _ hab ≫ p₂
            _ = (r.factorThru _ hab ≫ r.arrow) ≫ Limits.prod.snd := (assoc _ _ _).symm
            _ = b := by rw [r.factorThru_arrow, Limits.prod.lift_snd]
            _ = (r.factorThru _ hbc ≫ r.arrow) ≫ Limits.prod.fst := by
                  rw [r.factorThru_arrow, Limits.prod.lift_fst]
            _ = r.factorThru _ hbc ≫ p₁ := assoc _ _ _))
      have hfac : (u ≫ eq.t) ≫ r.arrow = Limits.prod.lift a c := by
        apply Limits.prod.hom_ext
        · calc ((u ≫ eq.t) ≫ r.arrow) ≫ Limits.prod.fst
            _ = (u ≫ eq.t) ≫ p₁ := assoc _ _ _
            _ = u ≫ (eq.t ≫ p₁) := assoc _ _ _
            _ = u ≫ eq.c.fst ≫ p₁ := by rw [eq.transitivity₁]
            _ = (u ≫ eq.c.fst) ≫ p₁ := (assoc _ _ _).symm
            _ = r.factorThru _ hab ≫ p₁ := by rw [eq.isLimit.fac _ WalkingCospan.left]; rfl
            _ = (r.factorThru _ hab ≫ r.arrow) ≫ Limits.prod.fst := (assoc _ _ _).symm
            _ = Limits.prod.lift a c ≫ Limits.prod.fst := by
                  rw [r.factorThru_arrow, Limits.prod.lift_fst, Limits.prod.lift_fst]
        · calc ((u ≫ eq.t) ≫ r.arrow) ≫ Limits.prod.snd
            _ = (u ≫ eq.t) ≫ p₂ := assoc _ _ _
            _ = u ≫ (eq.t ≫ p₂) := assoc _ _ _
            _ = u ≫ eq.c.snd ≫ p₂ := by rw [eq.transitivity₂]
            _ = (u ≫ eq.c.snd) ≫ p₂ := (assoc _ _ _).symm
            _ = r.factorThru _ hbc ≫ p₂ := by rw [eq.isLimit.fac _ WalkingCospan.right]; rfl
            _ = (r.factorThru _ hbc ≫ r.arrow) ≫ Limits.prod.snd := (assoc _ _ _).symm
            _ = Limits.prod.lift a c ≫ Limits.prod.snd := by
                  rw [r.factorThru_arrow, Limits.prod.lift_snd, Limits.prod.lift_snd]
      rw [← hfac]
      exact Subobject.factors_of_factors_right _ (Subobject.factors_self r)

end Composition

section ClassifierPredicate

variable [HasFiniteLimits C]

/-- The classifying predicate `Limits.prod X Y ⟶ 𝒞.Ω` of an internal relation
`r : Subobject (Limits.prod X Y)`. -/
noncomputable def relPred (𝒞 : Classifier C) {X Y : C} (r : Subobject (Limits.prod X Y)) :
    Limits.prod X Y ⟶ 𝒞.Ω :=
  𝒞.χ r.arrow

/-- Definitional unfolding of `Subobject.relPred 𝒞 r`. -/
theorem relPred_def (𝒞 : Classifier C) {X Y : C} (r : Subobject (Limits.prod X Y)) :
    r.relPred 𝒞 = 𝒞.χ r.arrow := rfl

/-- The subobject classified by `r.relPred 𝒞` is `r`. -/
@[simp, grind =]
theorem predEquiv_relPred (𝒞 : Classifier C) {X Y : C} (r : Subobject (Limits.prod X Y)) :
    𝒞.predEquiv (Limits.prod X Y) (r.relPred 𝒞) = r := by
  rw [relPred_def, 𝒞.predEquiv_χ, Subobject.mk_arrow]

/-- Pair characterization for `r.relPred 𝒞`:
`Limits.prod.lift a b ≫ r.relPred 𝒞 = 𝒞.trueConst W ↔ r.Factors (Limits.prod.lift a b)`. -/
theorem prod_lift_relPred_eq_trueConst_iff (𝒞 : Classifier C) {X Y W : C}
    (r : Subobject (Limits.prod X Y)) (a : W ⟶ X) (b : W ⟶ Y) :
    Limits.prod.lift a b ≫ r.relPred 𝒞 = 𝒞.trueConst W ↔ r.Factors (Limits.prod.lift a b) := by
  rw [← (𝒞.predEquiv W).apply_eq_iff_eq, 𝒞.predEquiv_comp, predEquiv_relPred,
    𝒞.predEquiv_trueConst, ← Subobject.factors_iff_pullback_eq_top]

end ClassifierPredicate

end InternalRelations

end Subobject

namespace PowerObject

section InclusionRelation

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- The internal inclusion subobject `Subobject (Limits.prod P.obj P.obj)` represented by the
equalizer monomorphism `P.leRel 𝒞`. -/
noncomputable def leRelSubobject (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) :
    Subobject (Limits.prod P.obj P.obj) :=
  Subobject.mk (P.leRel 𝒞)

/-- Definitional unfolding of `P.leRelSubobject 𝒞`. -/
theorem leRelSubobject_def (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) :
    P.leRelSubobject 𝒞 = Subobject.mk (P.leRel 𝒞) := rfl

/-- On a power object `P`, the predicate `(P.leRelSubobject 𝒞).relPred 𝒞` coincides with
`P.lePred 𝒞`. -/
theorem relPred_leRelSubobject_eq_lePred (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) :
    (P.leRelSubobject 𝒞).relPred 𝒞 = P.lePred 𝒞 := by
  apply (𝒞.predEquiv (Limits.prod P.obj P.obj)).injective
  rw [Subobject.predEquiv_relPred, lePred_def, 𝒞.predEquiv_χ, leRelSubobject_def]

/-- `P.leRelSubobject 𝒞` classifies internal inclusion on generalized elements:
`(P.leRelSubobject 𝒞).Factors (Limits.prod.lift g₁ g₂) ↔ P.relEquiv W g₁ ≤ P.relEquiv W g₂`. -/
theorem leRelSubobject_factors_iff (𝒞 : Subobject.Classifier C) {B W : C} (P : PowerObject B)
    (g₁ g₂ : W ⟶ P.obj) :
    (P.leRelSubobject 𝒞).Factors (Limits.prod.lift g₁ g₂) ↔
      P.relEquiv W g₁ ≤ P.relEquiv W g₂ := by
  rw [← Subobject.prod_lift_relPred_eq_trueConst_iff 𝒞 (P.leRelSubobject 𝒞) g₁ g₂,
    relPred_leRelSubobject_eq_lePred, prod_lift_lePred_eq_trueConst_iff]

/-- The internal inclusion relation `P.leRelSubobject 𝒞` is reflexive. -/
theorem isReflexiveRel_leRelSubobject (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) :
    (P.leRelSubobject 𝒞).IsReflexiveRel := by
  rw [Subobject.isReflexiveRel_iff_factors]
  intro W g
  rw [leRelSubobject_factors_iff]

/-- The internal inclusion relation `P.leRelSubobject 𝒞` is transitive. -/
theorem isTransitiveRel_leRelSubobject [HasImages C] (𝒞 : Subobject.Classifier C) {B : C}
    (P : PowerObject B) :
    (P.leRelSubobject 𝒞).IsTransitiveRel := by
  rw [Subobject.isTransitiveRel_iff_factors]
  intro W g₁ g₂ g₃ h₁₂ h₂₃
  rw [leRelSubobject_factors_iff] at h₁₂ h₂₃ ⊢
  exact h₁₂.trans h₂₃

/-- The internal inclusion relation `P.leRelSubobject 𝒞` is an internal preorder on `P.obj`. -/
theorem isPreorderRel_leRelSubobject [HasImages C] (𝒞 : Subobject.Classifier C) {B : C}
    (P : PowerObject B) :
    (P.leRelSubobject 𝒞).IsPreorderRel :=
  ⟨isReflexiveRel_leRelSubobject 𝒞 P, isTransitiveRel_leRelSubobject 𝒞 P⟩

/-- Antisymmetry of `P.leRelSubobject 𝒞`: if `(P.leRelSubobject 𝒞).Factors ⟨g₁, g₂⟩` and
`(P.leRelSubobject 𝒞).Factors ⟨g₂, g₁⟩`, then `g₁ = g₂`. -/
theorem leRelSubobject_antisymm (𝒞 : Subobject.Classifier C) {B W : C} (P : PowerObject B)
    {g₁ g₂ : W ⟶ P.obj}
    (h₁₂ : (P.leRelSubobject 𝒞).Factors (Limits.prod.lift g₁ g₂))
    (h₂₁ : (P.leRelSubobject 𝒞).Factors (Limits.prod.lift g₂ g₁)) : g₁ = g₂ := by
  rw [leRelSubobject_factors_iff] at h₁₂ h₂₁
  exact (P.relEquiv W).injective (le_antisymm h₁₂ h₂₁)

end InclusionRelation

end PowerObject

/-! ### 2. Downsegment and Upsegment Morphisms on Power Objects -/

namespace PowerObject

section Segments

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- Pair characterization of `P.memPred 𝒞`:
`⟨a, g⟩ ≫ P.memPred 𝒞 = 𝒞.trueConst W ↔ P.memSubobject.Factors ⟨a, g⟩`. -/
theorem prod_lift_memPred_eq_trueConst_iff (𝒞 : Subobject.Classifier C) {B W : C}
    (P : PowerObject B) (a : W ⟶ B) (g : W ⟶ P.obj) :
    Limits.prod.lift a g ≫ P.memPred 𝒞 = 𝒞.trueConst W ↔
      P.memSubobject.Factors (Limits.prod.lift a g) := by
  rw [← (𝒞.predEquiv W).apply_eq_iff_eq, 𝒞.predEquiv_comp, predEquiv_memPred,
    𝒞.predEquiv_trueConst, ← Subobject.factors_iff_pullback_eq_top]

/-- Composite-pair characterization of `P.memPred 𝒞`:
`⟨a, w ≫ g⟩ ≫ P.memPred 𝒞 = 𝒞.trueConst V ↔ (P.relEquiv W g).Factors ⟨a, w⟩`. -/
theorem prod_lift_comp_memPred_eq_trueConst_iff (𝒞 : Subobject.Classifier C) {B W V : C}
    (P : PowerObject B) (a : V ⟶ B) (w : V ⟶ W) (g : W ⟶ P.obj) :
    Limits.prod.lift a (w ≫ g) ≫ P.memPred 𝒞 = 𝒞.trueConst V ↔
      (P.relEquiv W g).Factors (Limits.prod.lift a w) := by
  have hmap : Limits.prod.lift a (w ≫ g) =
      Limits.prod.lift a w ≫ Limits.prod.map (𝟙 B) g := by
    apply Limits.prod.hom_ext <;> simp
  rw [prod_lift_memPred_eq_trueConst_iff, hmap, ← pullback_factors_iff, ← P.relEquiv_apply]

/-- The downsegment morphism `↓_r : X ⟶ P.obj` classifying an internal relation
`r : Subobject (Limits.prod X X)`. -/
noncomputable def downsegment {X : C} (P : PowerObject X) (r : Subobject (Limits.prod X X)) :
    X ⟶ P.obj :=
  P.transpose r.arrow

/-- Definitional unfolding of `P.downsegment r`. -/
theorem downsegment_def {X : C} (P : PowerObject X) (r : Subobject (Limits.prod X X)) :
    P.downsegment r = P.transpose r.arrow := rfl

/-- The upsegment morphism `↑_r : X ⟶ P.obj` associated to an internal relation
`r : Subobject (Limits.prod X X)`, defined as `P.downsegment r.relOp`. -/
noncomputable def upsegment {X : C} (P : PowerObject X) (r : Subobject (Limits.prod X X)) :
    X ⟶ P.obj :=
  P.downsegment r.relOp

/-- Definitional unfolding of `P.upsegment r`. -/
theorem upsegment_def {X : C} (P : PowerObject X) (r : Subobject (Limits.prod X X)) :
    P.upsegment r = P.downsegment r.relOp := rfl

/-- Relational characterization of `P.downsegment r`. -/
@[simp, grind =]
theorem relEquiv_downsegment {X : C} (P : PowerObject X) (r : Subobject (Limits.prod X X)) :
    P.relEquiv X (P.downsegment r) = r := by
  rw [downsegment_def, P.relEquiv_transpose, Subobject.mk_arrow]

/-- Relational characterization of `P.upsegment r`. -/
@[simp, grind =]
theorem relEquiv_upsegment {X : C} (P : PowerObject X) (r : Subobject (Limits.prod X X)) :
    P.relEquiv X (P.upsegment r) = r.relOp :=
  P.relEquiv_downsegment r.relOp

/-- The downsegment morphism of the diagonal equals `P.singleton`. -/
@[simp, grind =]
theorem downsegment_diag_eq_singleton {X : C} (P : PowerObject X) :
    P.downsegment (Subobject.mk (Limits.diag X)) = P.singleton := by
  apply (P.relEquiv X).injective
  rw [relEquiv_downsegment, P.relEquiv_singleton]

/-- If `r` is internally symmetric, its upsegment and downsegment morphisms agree. -/
theorem IsSymmetricRel.upsegment_eq_downsegment {X : C} (P : PowerObject X)
    {r : Subobject (Limits.prod X X)} (hr : r.IsSymmetricRel) :
    P.upsegment r = P.downsegment r := by
  rw [upsegment_def, hr.relOp_eq]

/-- Membership in `b ≫ P.downsegment r` evaluates to `r.relPred 𝒞`:
`⟨a, b ≫ P.downsegment r⟩ ≫ P.memPred 𝒞 = ⟨a, b⟩ ≫ r.relPred 𝒞`. -/
@[simp, grind =]
theorem memPred_downsegment (𝒞 : Subobject.Classifier C) {X W : C} (P : PowerObject X)
    (r : Subobject (Limits.prod X X)) (a b : W ⟶ X) :
    Limits.prod.lift a (b ≫ P.downsegment r) ≫ P.memPred 𝒞 =
      Limits.prod.lift a b ≫ r.relPred 𝒞 := by
  apply (𝒞.predEquiv W).injective
  have h1 : Limits.prod.lift a (b ≫ P.downsegment r) =
      Limits.prod.lift a b ≫ Limits.prod.map (𝟙 X) (P.downsegment r) := by
    apply Limits.prod.hom_ext <;> simp
  conv_lhs =>
    rw [h1, assoc, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp, predEquiv_memPred, ← P.relEquiv_apply,
      relEquiv_downsegment]
  conv_rhs =>
    rw [𝒞.predEquiv_comp, Subobject.predEquiv_relPred]

/-- Membership in `b ≫ P.upsegment r` evaluates to `r.relPred 𝒞` on swapped arguments:
`⟨a, b ≫ P.upsegment r⟩ ≫ P.memPred 𝒞 = ⟨b, a⟩ ≫ r.relPred 𝒞`. -/
@[simp, grind =]
theorem memPred_upsegment (𝒞 : Subobject.Classifier C) {X W : C} (P : PowerObject X)
    (r : Subobject (Limits.prod X X)) (a b : W ⟶ X) :
    Limits.prod.lift a (b ≫ P.upsegment r) ≫ P.memPred 𝒞 =
      Limits.prod.lift b a ≫ r.relPred 𝒞 := by
  apply (𝒞.predEquiv W).injective
  have h1 : Limits.prod.lift a (b ≫ P.upsegment r) =
      Limits.prod.lift a b ≫ Limits.prod.map (𝟙 X) (P.upsegment r) := by
    apply Limits.prod.hom_ext <;> simp
  have h2 : Limits.prod.lift b a =
      Limits.prod.lift a b ≫ (Limits.prod.braiding X X).hom := by
    apply Limits.prod.hom_ext <;> simp
  conv_lhs =>
    rw [h1, assoc, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp, predEquiv_memPred, ← P.relEquiv_apply,
      relEquiv_upsegment, Subobject.relOp_def]
  conv_rhs =>
    rw [h2, assoc, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp, Subobject.predEquiv_relPred]

/-- Factorization characterization of `P.downsegment r`: `⟨a, b ≫ P.downsegment r⟩` factors
through `P.mem` iff `r.Factors ⟨a, b⟩`. -/
theorem mem_factors_downsegment_iff {X W : C} (P : PowerObject X)
    (r : Subobject (Limits.prod X X)) (a b : W ⟶ X) :
    P.memSubobject.Factors (Limits.prod.lift a (b ≫ P.downsegment r)) ↔
      r.Factors (Limits.prod.lift a b) := by
  have h1 : Limits.prod.lift a (b ≫ P.downsegment r) =
      Limits.prod.lift a b ≫ Limits.prod.map (𝟙 X) (P.downsegment r) := by
    apply Limits.prod.hom_ext <;> simp
  rw [h1, ← pullback_factors_iff, ← P.relEquiv_apply, relEquiv_downsegment]

/-- Characterization of `P.memSubobject.Factors ⟨a, b ≫ P.upsegment r⟩` as `r.Factors ⟨b, a⟩`. -/
theorem mem_factors_upsegment_iff {X W : C} (P : PowerObject X)
    (r : Subobject (Limits.prod X X)) (a b : W ⟶ X) :
    P.memSubobject.Factors (Limits.prod.lift a (b ≫ P.upsegment r)) ↔
      r.Factors (Limits.prod.lift b a) := by
  rw [upsegment_def, mem_factors_downsegment_iff, Subobject.relOp_factors_prod_lift_iff]

end Segments

end PowerObject

/-! ### 3. Internal Monotonicity, Adjunctions, Monads, Comonads, and Sup-Lattices -/

namespace Subobject

section InternalOrderMorphisms

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [HasBinaryProducts C]

/-- A morphism `f : X ⟶ Y` between objects equipped with relations `r` and `s` is internally
order-preserving (`IsInternalMonotone`) if `r ≤ pullback (f × f) s`. -/
def IsInternalMonotone {X Y : C} (r : Subobject (Limits.prod X X))
    (s : Subobject (Limits.prod Y Y)) (f : X ⟶ Y) : Prop :=
  r ≤ (Subobject.pullback (Limits.prod.map f f)).obj s

/-- Definitional unfolding of `Subobject.IsInternalMonotone`. -/
@[grind =]
theorem isInternalMonotone_iff {X Y : C} (r : Subobject (Limits.prod X X))
    (s : Subobject (Limits.prod Y Y)) (f : X ⟶ Y) :
    IsInternalMonotone r s f ↔ r ≤ (Subobject.pullback (Limits.prod.map f f)).obj s := Iff.rfl

/-- Generalized-element characterization of `IsInternalMonotone`: `f` preserves order iff
`r.Factors ⟨a, b⟩ → s.Factors ⟨a ≫ f, b ≫ f⟩` for all `a, b : W ⟶ X`. -/
theorem isInternalMonotone_iff_factors {X Y : C} (r : Subobject (Limits.prod X X))
    (s : Subobject (Limits.prod Y Y)) (f : X ⟶ Y) :
    IsInternalMonotone r s f ↔
      ∀ ⦃W : C⦄ (a b : W ⟶ X),
        r.Factors (Limits.prod.lift a b) → s.Factors (Limits.prod.lift (a ≫ f) (b ≫ f)) := by
  constructor
  · intro h W a b hab
    have hpb := Subobject.factors_of_le _ h hab
    rw [pullback_factors_iff] at hpb
    simpa only [Limits.prod.lift_map] using hpb
  · intro h
    refine Subobject.le_of_factors ?_
    rw [pullback_factors_iff]
    have har : r.arrow =
        Limits.prod.lift (r.arrow ≫ Limits.prod.fst) (r.arrow ≫ Limits.prod.snd) := by
      apply Limits.prod.hom_ext <;> simp
    have hs := h (r.arrow ≫ Limits.prod.fst) (r.arrow ≫ Limits.prod.snd)
      (har ▸ Subobject.factors_self r)
    simpa only [← Limits.prod.lift_map, ← har] using hs

/-- Identity morphisms are internally monotone. -/
theorem isInternalMonotone_id {X : C} (r : Subobject (Limits.prod X X)) :
    IsInternalMonotone r r (𝟙 X) := by
  rw [isInternalMonotone_iff]
  have hid : Limits.prod.map (𝟙 X) (𝟙 X) = 𝟙 (Limits.prod X X) := by
    apply Limits.prod.hom_ext <;> simp
  rw [hid, Subobject.pullback_id]

/-- Composition of internally monotone morphisms is internally monotone. -/
theorem IsInternalMonotone.comp {X Y Z : C} {r : Subobject (Limits.prod X X)}
    {s : Subobject (Limits.prod Y Y)} {t : Subobject (Limits.prod Z Z)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsInternalMonotone r s f) (hg : IsInternalMonotone s t g) :
    IsInternalMonotone r t (f ≫ g) := by
  rw [isInternalMonotone_iff] at hf hg ⊢
  have hcomp : Limits.prod.map (f ≫ g) (f ≫ g) =
      Limits.prod.map f f ≫ Limits.prod.map g g := by
    apply Limits.prod.hom_ext <;> simp
  rw [hcomp, Subobject.pullback_comp]
  exact hf.trans ((Subobject.pullback _).monotone hg)

/-- An internal adjunction `f ⊣ g` between preordered objects `(X, r)` and `(Y, s)` consists of
internally monotone morphisms `f : X ⟶ Y` and `g : Y ⟶ X` satisfying the unit law `1 ≤_r g ∘ f`
and the counit law `f ∘ g ≤_s 1`. -/
def IsInternalAdjunction {X Y : C} (r : Subobject (Limits.prod X X))
    (s : Subobject (Limits.prod Y Y)) (f : X ⟶ Y) (g : Y ⟶ X) : Prop :=
  IsInternalMonotone r s f ∧ IsInternalMonotone s r g ∧
    r.Factors (Limits.prod.lift (𝟙 X) (f ≫ g)) ∧ s.Factors (Limits.prod.lift (g ≫ f) (𝟙 Y))

/-- Definitional unfolding of `Subobject.IsInternalAdjunction`. -/
@[grind =]
theorem isInternalAdjunction_iff {X Y : C} (r : Subobject (Limits.prod X X))
    (s : Subobject (Limits.prod Y Y)) (f : X ⟶ Y) (g : Y ⟶ X) :
    IsInternalAdjunction r s f g ↔
      IsInternalMonotone r s f ∧ IsInternalMonotone s r g ∧
        r.Factors (Limits.prod.lift (𝟙 X) (f ≫ g)) ∧
        s.Factors (Limits.prod.lift (g ≫ f) (𝟙 Y)) := Iff.rfl

/-- Generalized-element form of the unit `a ≤_r a ≫ f ≫ g` of an internal adjunction. -/
theorem IsInternalAdjunction.unit_factors {X Y W : C} {r : Subobject (Limits.prod X X)}
    {s : Subobject (Limits.prod Y Y)} {f : X ⟶ Y} {g : Y ⟶ X}
    (hadj : IsInternalAdjunction r s f g) (a : W ⟶ X) :
    r.Factors (Limits.prod.lift a (a ≫ f ≫ g)) := by
  have heq : Limits.prod.lift a (a ≫ f ≫ g) = a ≫ Limits.prod.lift (𝟙 X) (f ≫ g) := by
    apply Limits.prod.hom_ext <;> simp
  rw [heq]
  exact Subobject.factors_of_factors_right a hadj.2.2.1

/-- Generalized-element form of the counit `b ≫ g ≫ f ≤_s b` of an internal adjunction. -/
theorem IsInternalAdjunction.counit_factors {X Y W : C} {r : Subobject (Limits.prod X X)}
    {s : Subobject (Limits.prod Y Y)} {f : X ⟶ Y} {g : Y ⟶ X}
    (hadj : IsInternalAdjunction r s f g) (b : W ⟶ Y) :
    s.Factors (Limits.prod.lift (b ≫ g ≫ f) b) := by
  have heq : Limits.prod.lift (b ≫ g ≫ f) b = b ≫ Limits.prod.lift (g ≫ f) (𝟙 Y) := by
    apply Limits.prod.hom_ext <;> simp
  rw [heq]
  exact Subobject.factors_of_factors_right b hadj.2.2.2

/-- An internal comonad `d : X ⟶ X` on a preordered object `(X, r)` is an internally monotone
endomorphism satisfying `d ≤_r 𝟙 X` (counit) and `d ≤_r d ≫ d` (comultiplication). -/
def IsInternalComonad {X : C} (r : Subobject (Limits.prod X X)) (d : X ⟶ X) : Prop :=
  IsInternalMonotone r r d ∧
    r.Factors (Limits.prod.lift d (𝟙 X)) ∧ r.Factors (Limits.prod.lift d (d ≫ d))

/-- Definitional unfolding of `Subobject.IsInternalComonad`. -/
@[grind =]
theorem isInternalComonad_iff {X : C} (r : Subobject (Limits.prod X X)) (d : X ⟶ X) :
    IsInternalComonad r d ↔
      IsInternalMonotone r r d ∧
        r.Factors (Limits.prod.lift d (𝟙 X)) ∧ r.Factors (Limits.prod.lift d (d ≫ d)) := Iff.rfl

/-- An internal monad `t : X ⟶ X` on a preordered object `(X, r)` is an internally monotone
endomorphism satisfying `𝟙 X ≤_r t` (unit) and `t ≫ t ≤_r t` (multiplication). -/
def IsInternalMonad {X : C} (r : Subobject (Limits.prod X X)) (t : X ⟶ X) : Prop :=
  IsInternalMonotone r r t ∧
    r.Factors (Limits.prod.lift (𝟙 X) t) ∧ r.Factors (Limits.prod.lift (t ≫ t) t)

/-- Definitional unfolding of `Subobject.IsInternalMonad`. -/
@[grind =]
theorem isInternalMonad_iff {X : C} (r : Subobject (Limits.prod X X)) (t : X ⟶ X) :
    IsInternalMonad r t ↔
      IsInternalMonotone r r t ∧
        r.Factors (Limits.prod.lift (𝟙 X) t) ∧ r.Factors (Limits.prod.lift (t ≫ t) t) := Iff.rfl

end InternalOrderMorphisms

section FiniteLimitsOrderMorphisms

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- Characterization of an internal adjunction via generalized-element Galois connection when both
relations are internal preorders. -/
theorem isInternalAdjunction_iff_factors [HasImages C] {X Y : C}
    {r : Subobject (Limits.prod X X)} {s : Subobject (Limits.prod Y Y)}
    (hr : r.IsPreorderRel) (hs : s.IsPreorderRel) (f : X ⟶ Y) (g : Y ⟶ X) :
    IsInternalAdjunction r s f g ↔
      ∀ ⦃W : C⦄ (a : W ⟶ X) (b : W ⟶ Y),
        s.Factors (Limits.prod.lift (a ≫ f) b) ↔ r.Factors (Limits.prod.lift a (b ≫ g)) := by
  constructor
  · rintro ⟨hf, hg, hunit, hcounit⟩ W a b
    constructor
    · intro hfab
      have h1 : r.Factors (Limits.prod.lift a (a ≫ f ≫ g)) := by
        have heq : Limits.prod.lift a (a ≫ f ≫ g) = a ≫ Limits.prod.lift (𝟙 X) (f ≫ g) := by
          apply Limits.prod.hom_ext <;> simp
        rw [heq]
        exact Subobject.factors_of_factors_right a hunit
      have h2 := (isInternalMonotone_iff_factors s r g).mp hg (a ≫ f) b hfab
      rw [assoc] at h2
      exact hr.2.factors_trans h1 h2
    · intro harg
      have h1 := (isInternalMonotone_iff_factors r s f).mp hf a (b ≫ g) harg
      rw [assoc] at h1
      have h2 : s.Factors (Limits.prod.lift (b ≫ g ≫ f) b) := by
        have heq : Limits.prod.lift (b ≫ g ≫ f) b = b ≫ Limits.prod.lift (g ≫ f) (𝟙 Y) := by
          apply Limits.prod.hom_ext <;> simp
        rw [heq]
        exact Subobject.factors_of_factors_right b hcounit
      exact hs.2.factors_trans h1 h2
  · intro hgc
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isInternalMonotone_iff_factors]
      intro W a₁ a₂ h12
      have h22 : r.Factors (Limits.prod.lift a₂ (a₂ ≫ f ≫ g)) := by
        rw [← assoc, ← hgc]
        exact (isReflexiveRel_iff_factors s).mp hs.1 (a₂ ≫ f)
      rw [← assoc] at h22
      exact (hgc a₁ (a₂ ≫ f)).mpr (hr.2.factors_trans h12 h22)
    · rw [isInternalMonotone_iff_factors]
      intro W b₁ b₂ h12
      have h11 : s.Factors (Limits.prod.lift (b₁ ≫ g ≫ f) b₁) := by
        rw [← assoc, hgc]
        exact (isReflexiveRel_iff_factors r).mp hr.1 (b₁ ≫ g)
      rw [← assoc] at h11
      exact (hgc (b₁ ≫ g) b₂).mp (hs.2.factors_trans h11 h12)
    · exact (hgc (𝟙 X) f).mp
        (by simpa only [id_comp] using (isReflexiveRel_iff_factors s).mp hs.1 f)
    · exact (hgc g (𝟙 Y)).mpr
        (by simpa only [id_comp] using (isReflexiveRel_iff_factors r).mp hr.1 g)

/-- An internal sup-lattice on `(X, r)` (with finite limits and `P_X : PowerObject X`) is a
morphism `join : P_X.obj ⟶ X` that is internally left adjoint to `P_X.downsegment r`. -/
def IsInternalSupLattice {X : C} (P_X : PowerObject X)
    (r : Subobject (Limits.prod X X)) (r_P : Subobject (Limits.prod P_X.obj P_X.obj))
    (join : P_X.obj ⟶ X) : Prop :=
  IsInternalAdjunction r_P r join (P_X.downsegment r)

/-- Definitional unfolding of `Subobject.IsInternalSupLattice`. -/
@[grind =]
theorem isInternalSupLattice_iff {X : C} (P_X : PowerObject X)
    (r : Subobject (Limits.prod X X)) (r_P : Subobject (Limits.prod P_X.obj P_X.obj))
    (join : P_X.obj ⟶ X) :
    IsInternalSupLattice P_X r r_P join ↔
      IsInternalAdjunction r_P r join (P_X.downsegment r) := Iff.rfl

/-- An internal sup-lattice homomorphism `f : X ⟶ Y` between internal sup-lattices `(X, join_X)`
and `(Y, join_Y)` commutes with internal joins along existential direct image:
`P_X.existsImage P_Y f ≫ join_Y = join_X ≫ f`. -/
def IsInternalSupLatticeHom [HasImages C] {X Y : C}
    (P_X : PowerObject X) (P_Y : PowerObject Y)
    (join_X : P_X.obj ⟶ X) (join_Y : P_Y.obj ⟶ Y) (f : X ⟶ Y) : Prop :=
  P_X.existsImage P_Y f ≫ join_Y = join_X ≫ f

/-- Definitional unfolding of `Subobject.IsInternalSupLatticeHom`. -/
@[grind =]
theorem isInternalSupLatticeHom_iff [HasImages C] {X Y : C}
    (P_X : PowerObject X) (P_Y : PowerObject Y)
    (join_X : P_X.obj ⟶ X) (join_Y : P_Y.obj ⟶ Y) (f : X ⟶ Y) :
    IsInternalSupLatticeHom P_X P_Y join_X join_Y f ↔
      P_X.existsImage P_Y f ≫ join_Y = join_X ≫ f := Iff.rfl

end FiniteLimitsOrderMorphisms

end Subobject

namespace PowerObject

section FunctorialOrderAndAdjunctions

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- `P_X.invImage P_Y f` is internally monotone wrt `P_Y.leRelSubobject 𝒞` and
`P_X.leRelSubobject 𝒞`. -/
theorem invImage_isInternalMonotone (𝒞 : Subobject.Classifier C) {X Y : C}
    (P_X : PowerObject X) (P_Y : PowerObject Y) (f : X ⟶ Y) :
    Subobject.IsInternalMonotone (P_Y.leRelSubobject 𝒞) (P_X.leRelSubobject 𝒞)
      (P_X.invImage P_Y f) := by
  rw [Subobject.isInternalMonotone_iff_factors]
  intro W g₁ g₂ h12
  rw [leRelSubobject_factors_iff] at h12 ⊢
  rw [relEquiv_invImage, relEquiv_invImage]
  exact (Subobject.pullback _).monotone h12

/-- When `r` is internally transitive, `P.downsegment r : (X, r) ⟶ (P.obj, P.leRelSubobject 𝒞)` is
internally monotone. -/
theorem downsegment_isInternalMonotone [HasImages C] (𝒞 : Subobject.Classifier C) {X : C}
    (P : PowerObject X) {r : Subobject (Limits.prod X X)} (ht : r.IsTransitiveRel) :
    Subobject.IsInternalMonotone r (P.leRelSubobject 𝒞) (P.downsegment r) := by
  rw [Subobject.isInternalMonotone_iff_factors]
  intro W a b hab
  rw [leRelSubobject_factors_iff]
  refine Subobject.le_of_factors ?_
  have hmem : P.memSubobject.Factors
      (Limits.prod.lift ((P.relEquiv W (a ≫ P.downsegment r)).arrow ≫ Limits.prod.fst)
        (((P.relEquiv W (a ≫ P.downsegment r)).arrow ≫ Limits.prod.snd) ≫ b ≫
          P.downsegment r)) := by
    let p := (P.relEquiv W (a ≫ P.downsegment r)).arrow
    have ha : P.memSubobject.Factors
        (Limits.prod.lift (p ≫ Limits.prod.fst)
          (((p ≫ Limits.prod.snd) ≫ a) ≫ P.downsegment r)) := by
      have heq : Limits.prod.lift (p ≫ Limits.prod.fst)
            (((p ≫ Limits.prod.snd) ≫ a) ≫ P.downsegment r) =
          p ≫ Limits.prod.map (𝟙 X) (a ≫ P.downsegment r) := by
        apply Limits.prod.hom_ext <;> simp
      rw [heq, ← pullback_factors_iff, ← P.relEquiv_apply]
      exact Subobject.factors_self _
    rw [mem_factors_downsegment_iff] at ha
    have hab' : r.Factors (Limits.prod.lift ((p ≫ Limits.prod.snd) ≫ a)
        ((p ≫ Limits.prod.snd) ≫ b)) := by
      have heq : Limits.prod.lift ((p ≫ Limits.prod.snd) ≫ a) ((p ≫ Limits.prod.snd) ≫ b) =
          (p ≫ Limits.prod.snd) ≫ Limits.prod.lift a b := by
        apply Limits.prod.hom_ext <;> simp
      rw [heq]
      exact Subobject.factors_of_factors_right _ hab
    rw [← assoc (p ≫ Limits.prod.snd) b (P.downsegment r), mem_factors_downsegment_iff]
    exact ht.factors_trans ha hab'
  have heq : Limits.prod.lift ((P.relEquiv W (a ≫ P.downsegment r)).arrow ≫ Limits.prod.fst)
      (((P.relEquiv W (a ≫ P.downsegment r)).arrow ≫ Limits.prod.snd) ≫ b ≫
        P.downsegment r) =
      (P.relEquiv W (a ≫ P.downsegment r)).arrow ≫ Limits.prod.map (𝟙 X) (b ≫ P.downsegment r) := by
    apply Limits.prod.hom_ext <;> simp
  rw [heq, ← pullback_factors_iff, ← P.relEquiv_apply] at hmem
  exact hmem

/-- For any power object `P`, `P_PX.downsegment (P.leRelSubobject 𝒞) : (P.obj, P.leRelSubobject 𝒞)
⟶ (P_PX.obj, P_PX.leRelSubobject 𝒞)` is internally monotone. -/
theorem downsegment_leRelSubobject_isInternalMonotone [HasImages C] (𝒞 : Subobject.Classifier C)
    {X : C} (P : PowerObject X) (P_PX : PowerObject P.obj) :
    Subobject.IsInternalMonotone (P.leRelSubobject 𝒞) (P_PX.leRelSubobject 𝒞)
      (P_PX.downsegment (P.leRelSubobject 𝒞)) :=
  downsegment_isInternalMonotone 𝒞 P_PX (isTransitiveRel_leRelSubobject 𝒞 P)

/-- When `r` is internally transitive, `P.upsegment r : (X, r.relOp) ⟶ (P.obj, P.leRelSubobject 𝒞)`
is internally monotone (antitone wrt `r`). -/
theorem upsegment_isInternalMonotone [HasImages C] (𝒞 : Subobject.Classifier C) {X : C}
    (P : PowerObject X) {r : Subobject (Limits.prod X X)} (ht : r.IsTransitiveRel) :
    Subobject.IsInternalMonotone r.relOp (P.leRelSubobject 𝒞) (P.upsegment r) := by
  refine downsegment_isInternalMonotone 𝒞 P ?_
  rw [Subobject.isTransitiveRel_iff_factors]
  intro W a b c hab hbc
  rw [Subobject.relOp_factors_prod_lift_iff] at hab hbc ⊢
  exact ht.factors_trans hbc hab

end FunctorialOrderAndAdjunctions

section FunctorialOrderRegular

variable {C : Type u} [Category.{v} C] [Regular C]

/-- In a regular category, `P_X.existsImage P_Y f` is internally monotone wrt `P_X.leRelSubobject 𝒞`
and `P_Y.leRelSubobject 𝒞`. -/
theorem existsImage_isInternalMonotone (𝒞 : Subobject.Classifier C) {X Y : C}
    (P_X : PowerObject X) (P_Y : PowerObject Y) (f : X ⟶ Y) :
    Subobject.IsInternalMonotone (P_X.leRelSubobject 𝒞) (P_Y.leRelSubobject 𝒞)
      (P_X.existsImage P_Y f) := by
  rw [Subobject.isInternalMonotone_iff_factors]
  intro W g₁ g₂ h12
  rw [leRelSubobject_factors_iff] at h12 ⊢
  rw [relEquiv_existsImage, relEquiv_existsImage]
  exact (Subobject.exists _).monotone h12

/-- `P_X.forallImage P_Y f` is internally monotone wrt `P_X.leRelSubobject 𝒞` and
`P_Y.leRelSubobject 𝒞`. -/
theorem forallImage_isInternalMonotone [HasUniversalSubobject C] (𝒞 : Subobject.Classifier C)
    {X Y : C} (P_X : PowerObject X) (P_Y : PowerObject Y) (f : X ⟶ Y) :
    Subobject.IsInternalMonotone (P_X.leRelSubobject 𝒞) (P_Y.leRelSubobject 𝒞)
      (P_X.forallImage P_Y f) := by
  rw [Subobject.isInternalMonotone_iff_factors]
  intro W g₁ g₂ h12
  rw [leRelSubobject_factors_iff] at h12 ⊢
  rw [relEquiv_forallImage, relEquiv_forallImage]
  exact (Subobject.forall _).monotone h12

/-- Internal existential-inverse image adjunction `∃_f ⊣ P(f)` between `P_X.obj` and `P_Y.obj`. -/
theorem isInternalAdjunction_existsImage_invImage (𝒞 : Subobject.Classifier C) {X Y : C}
    (P_X : PowerObject X) (P_Y : PowerObject Y) (f : X ⟶ Y) :
    Subobject.IsInternalAdjunction (P_X.leRelSubobject 𝒞) (P_Y.leRelSubobject 𝒞)
      (P_X.existsImage P_Y f) (P_X.invImage P_Y f) := by
  refine ⟨existsImage_isInternalMonotone 𝒞 P_X P_Y f, invImage_isInternalMonotone 𝒞 P_X P_Y f,
    ?_, ?_⟩
  · rw [leRelSubobject_factors_iff, relEquiv_invImage, ← id_comp (P_X.existsImage P_Y f),
      relEquiv_existsImage, ← (Subobject.existsPullbackAdj _).gc.le_iff_le]
  · rw [leRelSubobject_factors_iff, relEquiv_existsImage, ← id_comp (P_X.invImage P_Y f),
      relEquiv_invImage, (Subobject.existsPullbackAdj _).gc.le_iff_le]

/-- Internal inverse-universal image adjunction `P(f) ⊣ ∀_f` between `P_Y.obj` and `P_X.obj`. -/
theorem isInternalAdjunction_invImage_forallImage [HasUniversalSubobject C]
    (𝒞 : Subobject.Classifier C) {X Y : C} (P_X : PowerObject X) (P_Y : PowerObject Y)
    (f : X ⟶ Y) :
    Subobject.IsInternalAdjunction (P_Y.leRelSubobject 𝒞) (P_X.leRelSubobject 𝒞)
      (P_X.invImage P_Y f) (P_X.forallImage P_Y f) := by
  refine ⟨invImage_isInternalMonotone 𝒞 P_X P_Y f, forallImage_isInternalMonotone 𝒞 P_X P_Y f,
    ?_, ?_⟩
  · rw [leRelSubobject_factors_iff, relEquiv_forallImage, ← id_comp (P_X.invImage P_Y f),
      relEquiv_invImage, Subobject.le_forall_iff]
  · rw [leRelSubobject_factors_iff, relEquiv_invImage, ← id_comp (P_X.forallImage P_Y f),
      relEquiv_forallImage, ← Subobject.le_forall_iff]

end FunctorialOrderRegular

end PowerObject

end CategoryTheory
