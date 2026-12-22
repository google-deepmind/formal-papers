module

public import PaperLib.Order.Hom.LexicographicFiber
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Cofinality.Basic
public import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Condensations of Linear Orders, Cofinal Sequences, and Tails and Heads

This module develops general condensations of linear orders, cardinal-bounded and countable
condensations, Hausdorff's well-ordered cofinal and coinitial sequence theorem, and binary
lexicographic sum characterizations of tails and heads:

1. **General condensations and quotient chains (`PaperLib.Order.IsCondensation`,
   `PaperLib.Order.Condensation`)**: equivalence relations with order-convex classes
   (`Set.OrdConnected`), uniform strict separation across distinct classes, induced quotient
   `LinearOrder` on `c.Quotient`, monotone projection `c.quotientOrderHom`, universal descent
   `c.quotientOrderIsoOfSurjective`, lexicographic fiber decomposition `c.fiberSigmaOrderIso`,
   representative section embedding `c.outEmbedding`, well-order inheritance, order duality
   (`c.dual`, `c.dualQuotientOrderIso`), and collapse criteria (`Subsingleton`, `≃o PUnit`).
2. **Cardinal-bounded and countable condensations (`PaperLib.Order.cardCondensation`,
   `PaperLib.Order.CountableIntervalRel`, `PaperLib.Order.countableCondensation`,
   `PaperLib.Order.CountableCondensation`)**: `κ`-bounded interval condensations for `ℵ₀ ≤ κ`
   (with sharpness at `κ = 2` on `Fin 3`), the countable condensation, isomorphism congruence
   `PaperLib.OrderIso.countableCondensationCongr`, embedding functoriality
   `PaperLib.OrderEmbedding.countableCondensationMap`, convex-suborder exactness
   `PaperLib.Order.ordConnectedCountableCondensationEmb`, order duality
   `PaperLib.Order.countableCondensationDualOrderIso`, collapse on countable chains, and separation
   on `ℝ` (`CountableCondensation ℝ ≃o ℝ`).
3. **Hausdorff cofinal/coinitial sequences and tails/heads
   (`PaperLib.Order.exists_strictMono_isCofinal_range`,
   `PaperLib.Order.ord_cof_le_of_isCofinal_range`, `PaperLib.Order.IsTail`,
   `PaperLib.Order.IsHead`)**: realization and ordinal minimality of `(Order.cof L).ord` and
   `(Order.cof Lᵒᵈ).ord`, plus anchored and isomorphism-type binary lexicographic sum
   characterizations of tails and heads (with sharpness on `2ℤ ⊆ ℤ`).

## Main definitions

- `PaperLib.Order.IsCondensation`, `PaperLib.Order.Condensation`,
  `PaperLib.Order.Condensation.classOf`, `PaperLib.Order.Condensation.Quotient`,
  `PaperLib.Order.Condensation.mk`, `PaperLib.Order.Condensation.instLinearOrderQuotient`
- `PaperLib.Order.Condensation.quotientOrderHom`,
  `PaperLib.Order.Condensation.fiberOrderIsoClassOf`,
  `PaperLib.Order.Condensation.fiberSigmaOrderIso`,
  `PaperLib.Order.Condensation.quotientOrderIsoOfSurjective`,
  `PaperLib.Order.Condensation.sectionOrderEmbedding`,
  `PaperLib.Order.Condensation.outEmbedding`, `PaperLib.Order.Condensation.dual`,
  `PaperLib.Order.Condensation.dualQuotientOrderIso`
- `PaperLib.Order.cardCondensation`, `PaperLib.Order.CountableIntervalRel`,
  `PaperLib.Order.countableCondensation`, `PaperLib.Order.CountableCondensation`,
  `PaperLib.Order.countableCondensationMk`, `PaperLib.Order.countableCondensationOutEmbedding`
- `PaperLib.OrderIso.countableCondensationCongr`,
  `PaperLib.OrderEmbedding.countableCondensationMapOfSection`,
  `PaperLib.OrderEmbedding.countableCondensationMap`,
  `PaperLib.Order.ordConnectedCountableCondensationEmb`,
  `PaperLib.Order.countableCondensationDualOrderIso`,
  `PaperLib.Order.countableCondensationRealOrderIso`,
  `PaperLib.Order.instNontrivialCountableCondensationReal`
- `PaperLib.Order.IsTail`, `PaperLib.Order.IsHead`,
  `PaperLib.IsUpperSet.complSumLexOrderIso`, `PaperLib.IsLowerSet.sumLexComplOrderIso`

## Main results

- `PaperLib.Order.Condensation.partialOrder_quotient_unique`,
  `PaperLib.Order.Condensation.linearOrder_quotient_unique`
- `PaperLib.Order.exists_strictMono_isCofinal_range`,
  `PaperLib.Order.ord_cof_le_of_isCofinal_range`,
  `PaperLib.Order.exists_strictAnti_isCoinitial_range`,
  `PaperLib.Order.ord_cof_dual_le_of_isCoinitial_range`
- `PaperLib.Order.isTail_iff_exists_sumLex`, `PaperLib.Order.isHead_iff_exists_sumLex`,
  `PaperLib.Order.exists_isTail_orderIso_iff_exists_sumLex`,
  `PaperLib.Order.exists_isHead_orderIso_iff_exists_sumLex`,
  `PaperLib.Order.exists_set_int_sumLex_not_isTail_not_isHead`

## References

- J. G. Rosenstein, *Linear Orderings*, Academic Press, 1982, ISBN 978-0-12-597680-0.
- E. Harzheim, *Ordered Sets*, Springer, 2005, DOI: 10.1007/b104891.
- F. Hausdorff, *Grundzüge einer Theorie der geordneten Mengen*, Math. Ann. 65 (1908), 435–505,
  DOI: 10.1007/bf01451165.
- W. Sierpiński, *Cardinal and Ordinal Numbers*, Państwowe Wydawnictwo Naukowe, 1958.
- T. Jech, *Set Theory*, 3rd millennium ed., Springer Monographs in Mathematics, Springer-Verlag,
  Berlin, 2003, DOI: 10.1007/3-540-44761-x, ISBN 978-3-540-44085-7.
* Jennifer Brown, Ricardo Suárez, *The countable condensation on linear orders*,
  arXiv:2509.14614 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v

open Cardinal
open scoped Ordinal

namespace PaperLib.Order

/-! ### 1. General condensations and quotient linear orders -/

/-- A setoid `s` on a linear order `L` is a condensation when every equivalence class
`{y : L | s.r x y}` is order-convex (`Set.OrdConnected`). -/
@[expose] def IsCondensation {L : Type*} [LinearOrder L] (s : Setoid L) : Prop :=
  ∀ x : L, Set.OrdConnected {y : L | s.r x y}

/-- Definitional expansion of `PaperLib.Order.IsCondensation`. -/
theorem isCondensation_def {L : Type*} [LinearOrder L] (s : Setoid L) :
    IsCondensation s ↔ ∀ x : L, Set.OrdConnected {y : L | s.r x y} := Iff.rfl

@[grind =]
theorem isCondensation_iff {L : Type*} [LinearOrder L] {s : Setoid L} :
    IsCondensation s ↔ ∀ x : L, Set.OrdConnected {y : L | s.r x y} := Iff.rfl

/-- A bundled condensation of a linear order `L`: an equivalence relation (`Setoid L`) whose
equivalence classes are order-convex intervals. -/
structure Condensation (L : Type*) [LinearOrder L] extends Setoid L where
  /-- Constructs a bundled condensation from a `Setoid` and order-convexity of its classes. -/
  ofSetoid ::
  /-- Every equivalence class `{y : L | r x y}` is order-convex in `L`. -/
  ordConnected_class' : ∀ x : L, Set.OrdConnected {y : L | r x y}

namespace Condensation

section General

variable {L : Type*} [LinearOrder L]

/-- Two condensations on `L` are equal if and only if they relate the same pairs of elements. -/
@[ext]
theorem ext {c₁ c₂ : Condensation L} (h : ∀ x y : L, c₁.r x y ↔ c₂.r x y) : c₁ = c₂ := by
  cases c₁ with | ofSetoid s₁ _ =>
  cases c₂ with | ofSetoid s₂ _ =>
  congr
  exact Setoid.ext h

/-- Bundles a `Setoid L` satisfying `PaperLib.Order.IsCondensation` into a
`PaperLib.Order.Condensation L`. -/
@[expose] def ofIsCondensation (s : Setoid L) (hs : IsCondensation s) : Condensation L := ⟨s, hs⟩

@[simp]
theorem ofIsCondensation_rel_iff {s : Setoid L} (hs : IsCondensation s) {x y : L} :
    (ofIsCondensation s hs).r x y ↔ s.r x y := Iff.rfl

/-- The underlying setoid of a bundled condensation satisfies `PaperLib.Order.IsCondensation`. -/
theorem isCondensation (c : Condensation L) : IsCondensation c.toSetoid := c.ordConnected_class'

/-- Reflexivity of the equivalence relation of a condensation `c`. -/
theorem refl (c : Condensation L) (x : L) : c.r x x := c.iseqv.refl x

/-- Symmetry of the equivalence relation of a condensation `c`. -/
theorem symm (c : Condensation L) {x y : L} (h : c.r x y) : c.r y x := c.iseqv.symm h

/-- Symmetry of `c.r` as a biconditional. -/
theorem comm (c : Condensation L) {x y : L} : c.r x y ↔ c.r y x := ⟨c.symm, c.symm⟩

/-- Transitivity of the equivalence relation of a condensation `c`. -/
theorem trans (c : Condensation L) {x y z : L} (hxy : c.r x y) (hyz : c.r y z) : c.r x z :=
  c.iseqv.trans hxy hyz

/-- Equivalence class `{y : L | c.r x y}` of `x : L` under a condensation `c`. -/
@[expose] def classOf (c : Condensation L) (x : L) : Set L := {y : L | c.r x y}

/-- Definitional expansion of `Condensation.classOf`. -/
theorem classOf_def (c : Condensation L) (x : L) : c.classOf x = {y : L | c.r x y} := rfl

@[simp, grind =]
theorem mem_classOf_iff {c : Condensation L} {x y : L} : y ∈ c.classOf x ↔ c.r x y := Iff.rfl

/-- Every element belongs to its own condensation class. -/
theorem mem_classOf_self (c : Condensation L) (x : L) : x ∈ c.classOf x := c.refl x

/-- Every equivalence class `c.classOf x` of a condensation is order-convex (`Set.OrdConnected`). -/
theorem ordConnected_classOf (c : Condensation L) (x : L) : Set.OrdConnected (c.classOf x) :=
  c.ordConnected_class' x

/-- Order-connectedness instance on `c.classOf x`. -/
@[expose] instance instOrdConnectedClassOf (c : Condensation L) (x : L) :
    Set.OrdConnected (c.classOf x) :=
  c.ordConnected_classOf x

@[simp, grind =]
theorem classOf_eq_iff {c : Condensation L} {x y : L} : c.classOf x = c.classOf y ↔ c.r x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ Set.ext fun _ ↦ ⟨c.trans (c.symm h), c.trans h⟩⟩
  have hy : y ∈ c.classOf x := h ▸ c.mem_classOf_self y
  exact c.mem_classOf_iff.mp hy

/-- Equivalence classes of non-equivalent points under `c` are disjoint. -/
theorem disjoint_classOf_of_not_rel {c : Condensation L} {x y : L} (h : ¬ c.r x y) :
    Disjoint (c.classOf x) (c.classOf y) :=
  Set.disjoint_left.mpr fun _ hzx hzy ↦ h (c.trans hzx (c.symm hzy))

/-- Uniform strict comparison across distinct condensation classes: if `x < y` and `¬ c.r x y`,
then every `a ∈ c.classOf x` satisfies `a < b` for every `b ∈ c.classOf y`. -/
theorem lt_of_mem_classOf_of_lt_of_not_rel {c : Condensation L} {x y : L}
    (hxy : x < y) (hn : ¬ c.r x y) {a b : L} (ha : a ∈ c.classOf x) (hb : b ∈ c.classOf y) :
    a < b := by
  by_contra! hba
  rcases le_or_gt x b with hxb | hbx
  · exact hn (c.trans
      ((c.ordConnected_classOf x).out (c.mem_classOf_self x) ha ⟨hxb, hba⟩) (c.symm hb))
  · exact hn (c.symm
      ((c.ordConnected_classOf y).out hb (c.mem_classOf_self y) ⟨hbx.le, hxy.le⟩))

/-- Quotient carrier `L / c` of equivalence classes of a condensation `c : Condensation L`. -/
@[expose] def Quotient (c : Condensation L) : Type _ := _root_.Quotient c.toSetoid

/-- Canonical projection `L → c.Quotient` sending `x` to its equivalence class under `c`. -/
@[expose] def mk (c : Condensation L) (x : L) : c.Quotient := _root_.Quotient.mk c.toSetoid x

@[simp, grind =]
theorem mk_eq_mk_iff {c : Condensation L} {x y : L} : c.mk x = c.mk y ↔ c.r x y :=
  _root_.Quotient.eq

/-- Surjectivity of the canonical projection `c.mk : L → c.Quotient`. -/
theorem surjective_mk (c : Condensation L) : Function.Surjective c.mk :=
  _root_.Quotient.mk_surjective

/-- Quotient induction principle for `c.Quotient`. -/
@[elab_as_elim]
theorem ind {c : Condensation L} {motive : c.Quotient → Prop}
    (h : ∀ x : L, motive (c.mk x)) (q : c.Quotient) : motive q := _root_.Quotient.ind h q

/-- Binary quotient induction principle for `c.Quotient`. -/
@[elab_as_elim]
theorem ind₂ {c : Condensation L} {motive : c.Quotient → c.Quotient → Prop}
    (h : ∀ x y : L, motive (c.mk x) (c.mk y)) (q₁ q₂ : c.Quotient) : motive q₁ q₂ :=
  _root_.Quotient.ind₂ h q₁ q₂

private theorem le_rel_congr {c : Condensation L} {x₁ y₁ x₂ y₂ : L}
    (hx : c.r x₁ x₂) (hy : c.r y₁ y₂) :
    (x₁ ≤ y₁ ∨ c.r x₁ y₁) ↔ (x₂ ≤ y₂ ∨ c.r x₂ y₂) := by
  have aux : ∀ {a₁ b₁ a₂ b₂ : L}, c.r a₁ a₂ → c.r b₁ b₂ →
      (a₁ ≤ b₁ ∨ c.r a₁ b₁) → (a₂ ≤ b₂ ∨ c.r a₂ b₂) := by
    intro a₁ b₁ a₂ b₂ ha hb hab
    by_cases hrel₂ : c.r a₂ b₂
    · exact Or.inr hrel₂
    · have hrel₁ : ¬ c.r a₁ b₁ := fun h₁ ↦ hrel₂ (c.trans (c.symm ha) (c.trans h₁ hb))
      have hlt₁ : a₁ < b₁ := lt_of_le_of_ne (hab.resolve_right hrel₁)
        fun heq ↦ hrel₁ (heq ▸ c.refl a₁)
      exact Or.inl (c.lt_of_mem_classOf_of_lt_of_not_rel hlt₁ hrel₁ ha hb).le
  exact ⟨aux hx hy, aux (c.symm hx) (c.symm hy)⟩

private theorem lt_rel_congr {c : Condensation L} {x₁ y₁ x₂ y₂ : L}
    (hx : c.r x₁ x₂) (hy : c.r y₁ y₂) :
    (x₁ < y₁ ∧ ¬ c.r x₁ y₁) ↔ (x₂ < y₂ ∧ ¬ c.r x₂ y₂) := by
  have aux : ∀ {a₁ b₁ a₂ b₂ : L}, c.r a₁ a₂ → c.r b₁ b₂ →
      a₁ < b₁ ∧ ¬ c.r a₁ b₁ → a₂ < b₂ ∧ ¬ c.r a₂ b₂ := by
    rintro a₁ b₁ a₂ b₂ ha hb ⟨hlt, hn⟩
    exact ⟨c.lt_of_mem_classOf_of_lt_of_not_rel hlt hn ha hb,
      fun h₂ ↦ hn (c.trans ha (c.trans h₂ (c.symm hb)))⟩
  exact ⟨aux hx hy, aux (c.symm hx) (c.symm hy)⟩

/-- Induced partial order on the condensation quotient `c.Quotient`, with `c.mk x ≤ c.mk y` iff
`x ≤ y ∨ c.r x y`. -/
instance instPartialOrderQuotient (c : Condensation L) : PartialOrder c.Quotient where
  le := _root_.Quotient.lift₂ (fun x y : L ↦ x ≤ y ∨ c.r x y) fun _ _ _ _ hx hy ↦ by
    exact propext (le_rel_congr hx hy)
  lt := _root_.Quotient.lift₂ (fun x y : L ↦ x < y ∧ ¬ c.r x y) fun _ _ _ _ hx hy ↦ by
    exact propext (lt_rel_congr hx hy)
  le_refl q := c.ind (fun _ ↦ Or.inl le_rfl) q
  le_trans q₁ q₂ q₃ :=
    c.ind₂ (fun x y ↦ c.ind (fun z hxy hyz ↦ by
      rcases hxy with hxy | hxy
      · rcases hyz with hyz | hyz
        · exact Or.inl (hxy.trans hyz)
        · by_cases hxz : c.r x z
          · exact Or.inr hxz
          · have hxy' : ¬ c.r x y := fun h ↦ hxz (c.trans h hyz)
            have hlt : x < y := lt_of_le_of_ne hxy fun heq ↦ hxy' (heq ▸ c.refl x)
            exact Or.inl (c.lt_of_mem_classOf_of_lt_of_not_rel hlt hxy' (c.refl x) hyz).le
      · rcases hyz with hyz | hyz
        · by_cases hxz : c.r x z
          · exact Or.inr hxz
          · have hyz' : ¬ c.r y z := fun h ↦ hxz (c.trans hxy h)
            have hlt : y < z := lt_of_le_of_ne hyz fun heq ↦ hyz' (heq ▸ c.refl y)
            exact Or.inl
              (c.lt_of_mem_classOf_of_lt_of_not_rel hlt hyz' (c.symm hxy) (c.refl z)).le
        · exact Or.inr (c.trans hxy hyz)) q₃) q₁ q₂
  lt_iff_le_not_ge q₁ q₂ :=
    c.ind₂ (fun x y ↦ by
      change (x < y ∧ ¬ c.r x y) ↔ (x ≤ y ∨ c.r x y) ∧ ¬ (y ≤ x ∨ c.r y x)
      refine ⟨fun ⟨hlt, hn⟩ ↦ ⟨Or.inl hlt.le, fun h ↦ h.elim hlt.not_ge (hn ∘ c.symm)⟩, ?_⟩
      rintro ⟨_, hn⟩
      exact ⟨not_le.mp fun hyx ↦ hn (Or.inl hyx), fun hxy ↦ hn (Or.inr (c.symm hxy))⟩) q₁ q₂
  le_antisymm q₁ q₂ :=
    c.ind₂ (fun x y hxy hyx ↦ c.mk_eq_mk_iff.mpr <| by
      rcases hxy with hxy | hxy
      · rcases hyx with hyx | hyx
        · exact le_antisymm hxy hyx ▸ c.refl x
        · exact c.symm hyx
      · exact hxy) q₁ q₂

/-- Induced linear order on the condensation quotient `c.Quotient`. -/
noncomputable instance instLinearOrderQuotient (c : Condensation L) :
    LinearOrder c.Quotient where
  __ := c.instPartialOrderQuotient
  le_total q₁ q₂ := c.ind₂ (fun x y ↦ (le_total x y).imp Or.inl Or.inl) q₁ q₂
  toDecidableLE := Classical.decRel _

/-- Non-strict order comparison on `c.Quotient`: `c.mk x ≤ c.mk y ↔ x ≤ y ∨ c.r x y`. -/
@[simp, grind =]
theorem mk_le_mk_iff {c : Condensation L} {x y : L} : c.mk x ≤ c.mk y ↔ x ≤ y ∨ c.r x y := Iff.rfl

/-- Uniqueness of the quotient order on `c.Quotient`: any `PartialOrder c.Quotient` satisfying
`c.mk x ≤ c.mk y ↔ x ≤ y ∨ c.r x y` for all `x, y : L` coincides with
`c.instPartialOrderQuotient`. -/
theorem partialOrder_quotient_unique (c : Condensation L) (p : PartialOrder c.Quotient)
    (hp : ∀ x y : L, @LE.le c.Quotient p.toLE (c.mk x) (c.mk y) ↔ x ≤ y ∨ c.r x y) :
    p = c.instPartialOrderQuotient :=
  PartialOrder.ext fun q₁ q₂ ↦ c.ind₂ (fun x y ↦ (hp x y).trans c.mk_le_mk_iff.symm) q₁ q₂

/-- Uniqueness of the quotient linear order on `c.Quotient`: any `LinearOrder c.Quotient`
satisfying `c.mk x ≤ c.mk y ↔ x ≤ y ∨ c.r x y` for all `x, y : L` coincides with
`c.instLinearOrderQuotient`. -/
theorem linearOrder_quotient_unique (c : Condensation L) (l : LinearOrder c.Quotient)
    (hl : ∀ x y : L, @LE.le c.Quotient l.toLE (c.mk x) (c.mk y) ↔ x ≤ y ∨ c.r x y) :
    l = c.instLinearOrderQuotient :=
  LinearOrder.ext fun q₁ q₂ ↦ c.ind₂ (fun x y ↦ (hl x y).trans c.mk_le_mk_iff.symm) q₁ q₂

/-- Strict order comparison on `c.Quotient`: `c.mk x < c.mk y ↔ x < y ∧ ¬ c.r x y`. -/
@[simp, grind =]
theorem mk_lt_mk_iff {c : Condensation L} {x y : L} : c.mk x < c.mk y ↔ x < y ∧ ¬ c.r x y := Iff.rfl

/-- Two classes satisfy `c.mk x < c.mk y` if and only if every member of `c.classOf x` is strictly
below every member of `c.classOf y`. -/
theorem mk_lt_mk_iff_forall {c : Condensation L} {x y : L} :
    c.mk x < c.mk y ↔ ∀ a ∈ c.classOf x, ∀ b ∈ c.classOf y, a < b := by
  rw [mk_lt_mk_iff]
  refine ⟨fun ⟨hxy, hn⟩ a ha b hb ↦ c.lt_of_mem_classOf_of_lt_of_not_rel hxy hn ha hb, fun h ↦ ?_⟩
  exact ⟨h x (c.mem_classOf_self x) y (c.mem_classOf_self y),
    fun hxy ↦ lt_irrefl y (h y hxy y (c.mem_classOf_self y))⟩

/-- Bundled monotone quotient map `L →o c.Quotient` sending `x ↦ c.mk x`. -/
@[expose] def quotientOrderHom (c : Condensation L) : L →o c.Quotient :=
  ⟨c.mk, fun _ _ hxy ↦ c.mk_le_mk_iff.mpr (Or.inl hxy)⟩

/-- Definitional expansion of `Condensation.quotientOrderHom`. -/
theorem quotientOrderHom_def (c : Condensation L) :
    c.quotientOrderHom = ⟨c.mk, fun _ _ hxy ↦ c.mk_le_mk_iff.mpr (Or.inl hxy)⟩ := rfl

@[simp, grind =]
theorem quotientOrderHom_apply (c : Condensation L) (x : L) : c.quotientOrderHom x = c.mk x := rfl

/-- Canonical order isomorphism identifying the fiber of `c.quotientOrderHom` over `c.mk x` with
the equivalence class `↥(c.classOf x)`. -/
@[expose] def fiberOrderIsoClassOf (c : Condensation L) (x : L) :
    c.quotientOrderHom.fiber (c.mk x) ≃o ↥(c.classOf x) where
  toFun y := ⟨y.val, c.symm (c.mk_eq_mk_iff.mp y.property)⟩
  invFun y := ⟨y.val, c.mk_eq_mk_iff.mpr (c.symm y.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem fiberOrderIsoClassOf_apply (c : Condensation L) (x : L)
    (y : c.quotientOrderHom.fiber (c.mk x)) : (c.fiberOrderIsoClassOf x y).val = y.val := rfl

@[simp, grind =]
theorem fiberOrderIsoClassOf_symm_apply (c : Condensation L) (x : L) (y : ↥(c.classOf x)) :
    ((c.fiberOrderIsoClassOf x).symm y).val = y.val := rfl

/-- Canonical lexicographic fiber decomposition `L ≃o Σₗ q : c.Quotient, c.quotientOrderHom.fiber q`
of a linear order over its condensation quotient. -/
@[expose] def fiberSigmaOrderIso (c : Condensation L) :
    L ≃o Σₗ q : c.Quotient, c.quotientOrderHom.fiber q :=
  c.quotientOrderHom.fiberSigmaOrderIso

@[simp, grind =]
theorem fiberSigmaOrderIso_apply (c : Condensation L) (x : L) :
    c.fiberSigmaOrderIso x = toLex ⟨c.mk x, ⟨x, rfl⟩⟩ := rfl

@[simp, grind =]
theorem fiberSigmaOrderIso_symm_apply (c : Condensation L)
    (p : Σₗ q : c.Quotient, c.quotientOrderHom.fiber q) :
    c.fiberSigmaOrderIso.symm p = (ofLex p).2.val := rfl

/-- Universal order-isomorphism descent: if `φ : L →o M` is a surjective monotone map into a
partial order `M` whose kernel coincides with `c.r`, then `φ` descends to `c.Quotient ≃o M`. -/
@[expose] noncomputable def quotientOrderIsoOfSurjective {M : Type*} [PartialOrder M]
    (c : Condensation L) (φ : L →o M) (hsurj : Function.Surjective φ)
    (hrel : ∀ x y : L, c.r x y ↔ φ x = φ y) :
    c.Quotient ≃o M where
  __ := Equiv.ofBijective
    (_root_.Quotient.lift φ fun _ _ hxy ↦ (hrel _ _).mp hxy)
    ⟨c.ind₂ fun _ _ h ↦ c.mk_eq_mk_iff.mpr ((hrel _ _).mpr h),
      fun m ↦ let ⟨x, hx⟩ := hsurj m; ⟨c.mk x, hx⟩⟩
  map_rel_iff' {q₁ q₂} :=
    c.ind₂ (fun x y ↦ by
      change φ x ≤ φ y ↔ c.mk x ≤ c.mk y
      rw [c.mk_le_mk_iff]
      refine ⟨fun hφ ↦ ?_, fun h ↦ h.elim (fun hxy ↦ φ.monotone hxy) fun hxy ↦
        ((hrel x y).mp hxy).le⟩
      rcases le_total x y with hxy | hyx
      · exact Or.inl hxy
      · exact Or.inr ((hrel x y).mpr (le_antisymm hφ (φ.monotone hyx)))) q₁ q₂

@[simp, grind =]
theorem quotientOrderIsoOfSurjective_mk {M : Type*} [PartialOrder M]
    (c : Condensation L) (φ : L →o M) (hsurj : Function.Surjective φ)
    (hrel : ∀ x y : L, c.r x y ↔ φ x = φ y) (x : L) :
    c.quotientOrderIsoOfSurjective φ hsurj hrel (c.mk x) = φ x := rfl

/-- Representative section order embedding: any choice of representatives `s : c.Quotient → L`
satisfying `c.mk (s q) = q` for all `q : c.Quotient` is an order embedding `c.Quotient ↪o L`. -/
@[expose] def sectionOrderEmbedding (c : Condensation L) (s : c.Quotient → L)
    (hs : ∀ q : c.Quotient, c.mk (s q) = q) : c.Quotient ↪o L where
  toFun := s
  inj' _ _ h := (hs _).symm.trans ((congrArg c.mk h).trans (hs _))
  map_rel_iff' {q₁ q₂} := by
    change s q₁ ≤ s q₂ ↔ q₁ ≤ q₂
    conv_rhs => rw [← hs q₁, ← hs q₂]
    rw [c.mk_le_mk_iff]
    refine ⟨Or.inl, fun h ↦ h.elim id fun hrel ↦ ?_⟩
    have hq : q₁ = q₂ := (hs q₁).symm.trans ((c.mk_eq_mk_iff.mpr hrel).trans (hs q₂))
    exact hq ▸ le_rfl

@[simp, grind =]
theorem sectionOrderEmbedding_apply (c : Condensation L) (s : c.Quotient → L)
    (hs : ∀ q : c.Quotient, c.mk (s q) = q) (q : c.Quotient) :
    c.sectionOrderEmbedding s hs q = s q := rfl

/-- Canonical representative section order embedding `c.Quotient ↪o L` sending each equivalence
class `q` to `Quotient.out q`. -/
@[expose] noncomputable def outEmbedding (c : Condensation L) : c.Quotient ↪o L :=
  c.sectionOrderEmbedding _root_.Quotient.out _root_.Quotient.out_eq

/-- Definitional underlying map of `Condensation.outEmbedding`. -/
theorem outEmbedding_def (c : Condensation L) (q : c.Quotient) :
    c.outEmbedding q = _root_.Quotient.out q := rfl

@[simp, grind =]
theorem mk_outEmbedding (c : Condensation L) (q : c.Quotient) : c.mk (c.outEmbedding q) = q :=
  _root_.Quotient.out_eq q

/-- `c.Quotient` is empty when `L` is empty. -/
@[expose] instance instIsEmptyQuotient [IsEmpty L] (c : Condensation L) : IsEmpty c.Quotient :=
  ⟨c.ind isEmptyElim⟩

/-- `c.Quotient` is nonempty when `L` is nonempty. -/
@[expose] instance instNonemptyQuotient [Nonempty L] (c : Condensation L) : Nonempty c.Quotient :=
  Nonempty.map c.mk inferInstance

/-- `c.Quotient` is empty if and only if `L` is empty. -/
@[grind =]
theorem isEmpty_quotient_iff (c : Condensation L) : IsEmpty c.Quotient ↔ IsEmpty L :=
  ⟨fun h ↦ ⟨fun x ↦ h.false (c.mk x)⟩, fun _ ↦ inferInstance⟩

/-- `c.Quotient` is nonempty if and only if `L` is nonempty. -/
@[grind =]
theorem nonempty_quotient_iff (c : Condensation L) : Nonempty c.Quotient ↔ Nonempty L := by
  rw [← not_isEmpty_iff, ← not_isEmpty_iff, isEmpty_quotient_iff]

/-- `c.Quotient` has at most one element if and only if all elements of `L` are `c`-equivalent. -/
@[grind =]
theorem subsingleton_quotient_iff (c : Condensation L) :
    Subsingleton c.Quotient ↔ ∀ x y : L, c.r x y :=
  ⟨fun _ x y ↦ c.mk_eq_mk_iff.mp (Subsingleton.elim (c.mk x) (c.mk y)),
    fun h ↦ ⟨c.ind₂ fun x y ↦ c.mk_eq_mk_iff.mpr (h x y)⟩⟩

/-- `c.Quotient` is order-isomorphic to `PUnit` if and only if `L` is nonempty and all elements of
`L` are `c`-equivalent. -/
theorem nonempty_quotient_orderIso_punit_iff (c : Condensation L) :
    Nonempty (c.Quotient ≃o PUnit.{v + 1}) ↔ Nonempty L ∧ ∀ x y : L, c.r x y := by
  rw [← c.nonempty_quotient_iff, ← c.subsingleton_quotient_iff]
  refine ⟨fun ⟨e⟩ ↦ ⟨⟨e.symm PUnit.unit⟩, e.toEquiv.subsingleton⟩, ?_⟩
  rintro ⟨⟨q₀⟩, hsub⟩
  exact ⟨{
    toFun := fun _ ↦ PUnit.unit
    invFun := fun _ ↦ q₀
    left_inv := fun q ↦ Subsingleton.elim q₀ q
    right_inv := fun _ ↦ rfl
    map_rel_iff' := fun {a b} ↦ by simp [Subsingleton.elim a b] }⟩

/-- Well-orderedness is inherited by any condensation quotient of a well-ordered linear order. -/
@[expose] instance instWellFoundedLTQuotient [WellFoundedLT L] (c : Condensation L) :
    WellFoundedLT c.Quotient :=
  c.outEmbedding.ltEmbedding.wellFounded wellFounded_lt

/-- The ordinal order type of any condensation quotient of a well-ordered linear order is at most
that of the original order. -/
theorem typeLT_quotient_le [WellFoundedLT L] (c : Condensation L) :
    typeLT c.Quotient ≤ typeLT L :=
  c.outEmbedding.ltEmbedding.ordinal_type_le

/-- Dual condensation on the reverse linear order `Lᵒᵈ` with the same equivalence classes. -/
@[expose] def dual (c : Condensation L) : Condensation Lᵒᵈ where
  r x y := c.r (OrderDual.ofDual x) (OrderDual.ofDual y)
  iseqv := ⟨fun x ↦ c.refl (OrderDual.ofDual x), fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
  ordConnected_class' x := (c.ordConnected_classOf (OrderDual.ofDual x)).dual

/-- Definitional expansion of `Condensation.dual`. -/
theorem dual_def (c : Condensation L) :
    c.dual.r = fun x y : Lᵒᵈ ↦ c.r (OrderDual.ofDual x) (OrderDual.ofDual y) := rfl

@[simp]
theorem dual_rel_iff (c : Condensation L) {x y : Lᵒᵈ} :
    c.dual.r x y ↔ c.r (OrderDual.ofDual x) (OrderDual.ofDual y) := Iff.rfl

/-- Canonical order isomorphism `(c.Quotient)ᵒᵈ ≃o c.dual.Quotient` commuting order reversal with
forming the condensation quotient. -/
@[expose] def dualQuotientOrderIso (c : Condensation L) : (c.Quotient)ᵒᵈ ≃o c.dual.Quotient where
  toFun q := _root_.Quotient.liftOn (OrderDual.ofDual q)
    (fun x ↦ c.dual.mk (OrderDual.toDual x)) fun _ _ h ↦ c.dual.mk_eq_mk_iff.mpr h
  invFun q := OrderDual.toDual (_root_.Quotient.liftOn q
    (fun x ↦ c.mk (OrderDual.ofDual x)) fun _ _ h ↦ c.mk_eq_mk_iff.mpr h)
  left_inv q := OrderDual.rec (fun q' ↦ c.ind (fun _ ↦ rfl) q') q
  right_inv q := c.dual.ind (fun _ ↦ rfl) q
  map_rel_iff' {q₁ q₂} :=
    OrderDual.rec (fun a ↦ OrderDual.rec (fun b ↦
      c.ind₂ (fun x y ↦ by
        change c.dual.mk (OrderDual.toDual x) ≤ c.dual.mk (OrderDual.toDual y) ↔
          OrderDual.toDual (c.mk x) ≤ OrderDual.toDual (c.mk y)
        rw [c.dual.mk_le_mk_iff, OrderDual.toDual_le_toDual, OrderDual.toDual_le_toDual,
          c.mk_le_mk_iff, c.dual_rel_iff]
        exact or_congr_right c.comm) a b) q₂) q₁

@[simp, grind =]
theorem dualQuotientOrderIso_apply (c : Condensation L) (x : L) :
    c.dualQuotientOrderIso (OrderDual.toDual (c.mk x)) = c.dual.mk (OrderDual.toDual x) := rfl

@[simp, grind =]
theorem dualQuotientOrderIso_symm_apply (c : Condensation L) (x : Lᵒᵈ) :
    c.dualQuotientOrderIso.symm (c.dual.mk x) = OrderDual.toDual (c.mk (OrderDual.ofDual x)) := rfl

end General

end Condensation

/-! ### 2. Cardinal-bounded and countable condensations -/

section CardCondensation

private theorem card_uIcc_le_trans {L : Type u} [LinearOrder L] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) {x y z : L}
    (hxy : #↥(Set.uIcc x y) ≤ κ) (hyz : #↥(Set.uIcc y z) ≤ κ) :
    #↥(Set.uIcc x z) ≤ κ :=
  (Cardinal.mk_le_mk_of_subset Set.uIcc_subset_uIcc_union_uIcc).trans
    ((Cardinal.mk_union_le _ _).trans ((add_le_add hxy hyz).trans_eq (Cardinal.add_eq_self hκ)))

/-- The `κ`-bounded interval condensation on a linear order `L` for an infinite cardinal `ℵ₀ ≤ κ`,
relating `x` and `y` when `#↥(Set.uIcc x y) ≤ κ`. -/
@[expose] def cardCondensation (L : Type u) [LinearOrder L] (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    Condensation L where
  r x y := #↥(Set.uIcc x y) ≤ κ
  iseqv :=
    ⟨fun x ↦ by
      rw [Set.uIcc_self, Cardinal.mk_singleton]
      exact Cardinal.one_le_aleph0.trans hκ,
     fun h ↦ by rwa [Set.uIcc_comm],
     fun h₁ h₂ ↦ by exact card_uIcc_le_trans hκ h₁ h₂⟩
  ordConnected_class' x := ⟨fun a ha b hb z hz ↦ by
    have ha' : #↥(Set.uIcc a x) ≤ κ := by rwa [Set.uIcc_comm]
    have hab : #↥(Set.uIcc a b) ≤ κ := card_uIcc_le_trans hκ ha' hb
    have haz : #↥(Set.uIcc a z) ≤ κ :=
      (Cardinal.mk_le_mk_of_subset
        (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc hz))).trans hab
    exact card_uIcc_le_trans hκ ha haz⟩

/-- Definitional expansion of `PaperLib.Order.cardCondensation`. -/
theorem cardCondensation_def (L : Type u) [LinearOrder L] (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    (cardCondensation L κ hκ).r = fun x y : L ↦ #↥(Set.uIcc x y) ≤ κ := rfl

@[simp]
theorem cardCondensation_rel_iff {L : Type u} [LinearOrder L] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {x y : L} : (cardCondensation L κ hκ).r x y ↔ #↥(Set.uIcc x y) ≤ κ := Iff.rfl

/-- Sharpness of `ℵ₀ ≤ κ` in `PaperLib.Order.cardCondensation`: on `Fin 3`, the finite bound
`κ = 2` fails transitivity since `#↥(Set.uIcc 0 1) ≤ 2` and `#↥(Set.uIcc 1 2) ≤ 2` while
`¬ (#↥(Set.uIcc 0 2) ≤ 2)`. -/
theorem exists_finThree_not_trans_card_uIcc_le_two :
    ∃ x y z : Fin 3, #↥(Set.uIcc x y) ≤ 2 ∧ #↥(Set.uIcc y z) ≤ 2 ∧ ¬ (#↥(Set.uIcc x z) ≤ 2) := by
  refine ⟨0, 1, 2, ?_, ?_, ?_⟩
  · have hsub : Set.uIcc (0 : Fin 3) 1 ⊆ ({0, 1} : Set (Fin 3)) := fun w hw ↦ by
      rw [Set.uIcc_of_le (by decide : (0 : Fin 3) ≤ 1), Set.mem_Icc] at hw
      fin_cases w <;> simp_all
    exact (Cardinal.mk_le_mk_of_subset hsub).trans
      (Cardinal.mk_insert_le.trans (by simp [one_add_one_eq_two]))
  · have hsub : Set.uIcc (1 : Fin 3) 2 ⊆ ({1, 2} : Set (Fin 3)) := fun w hw ↦ by
      rw [Set.uIcc_of_le (by decide : (1 : Fin 3) ≤ 2), Set.mem_Icc] at hw
      fin_cases w <;> simp_all
    exact (Cardinal.mk_le_mk_of_subset hsub).trans
      (Cardinal.mk_insert_le.trans (by simp [one_add_one_eq_two]))
  · have huniv : Set.uIcc (0 : Fin 3) 2 = Set.univ := by
      rw [Set.uIcc_of_le (by decide : (0 : Fin 3) ≤ 2)]
      ext w
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨Fin.zero_le w, Fin.le_last w⟩⟩
    rw [huniv, Cardinal.mk_univ, Cardinal.mk_fin]
    norm_num

end CardCondensation

section CountableCondensation

/-- Two elements `x, y` of a linear order `L` satisfy `PaperLib.Order.CountableIntervalRel x y`
when the unordered closed interval `Set.uIcc x y` between them is countable. -/
@[expose] def CountableIntervalRel {L : Type*} [LinearOrder L] (x y : L) : Prop :=
  (Set.uIcc x y).Countable

/-- Definitional expansion of `PaperLib.Order.CountableIntervalRel`. -/
theorem countableIntervalRel_def {L : Type*} [LinearOrder L] (x y : L) :
    CountableIntervalRel x y ↔ (Set.uIcc x y).Countable := Iff.rfl

/-- Characterization of `PaperLib.Order.CountableIntervalRel` via countability of `Set.uIcc`. -/
@[grind =]
theorem countableIntervalRel_iff {L : Type*} [LinearOrder L] {x y : L} :
    CountableIntervalRel x y ↔ (Set.uIcc x y).Countable := Iff.rfl

/-- `PaperLib.Order.CountableIntervalRel x y` holds if and only if `#↥(Set.uIcc x y) ≤ ℵ₀`. -/
theorem countableIntervalRel_iff_card_uIcc_le_aleph0 {L : Type u} [LinearOrder L] {x y : L} :
    CountableIntervalRel x y ↔ #↥(Set.uIcc x y) ≤ ℵ₀ :=
  Cardinal.le_aleph0_iff_set_countable.symm

/-- When `x ≤ y`, `PaperLib.Order.CountableIntervalRel x y` holds if and only if `Set.Icc x y` is
countable. -/
theorem countableIntervalRel_iff_Icc {L : Type*} [LinearOrder L] {x y : L} (hxy : x ≤ y) :
    CountableIntervalRel x y ↔ (Set.Icc x y).Countable := by
  rw [countableIntervalRel_iff, Set.uIcc_of_le hxy]

/-- `PaperLib.Order.CountableIntervalRel` is reflexive. -/
@[simp]
theorem countableIntervalRel_refl {L : Type*} [LinearOrder L] (x : L) :
    CountableIntervalRel x x := by
  rw [countableIntervalRel_iff, Set.uIcc_self]
  exact Set.countable_singleton x

/-- `PaperLib.Order.CountableIntervalRel` is symmetric. -/
theorem countableIntervalRel_symm {L : Type*} [LinearOrder L] {x y : L}
    (h : CountableIntervalRel x y) : CountableIntervalRel y x := by
  rwa [countableIntervalRel_iff, Set.uIcc_comm]

/-- Symmetry of `PaperLib.Order.CountableIntervalRel` as a biconditional. -/
theorem countableIntervalRel_comm {L : Type*} [LinearOrder L] {x y : L} :
    CountableIntervalRel x y ↔ CountableIntervalRel y x :=
  ⟨countableIntervalRel_symm, countableIntervalRel_symm⟩

/-- `PaperLib.Order.CountableIntervalRel` is transitive. -/
theorem countableIntervalRel_trans {L : Type*} [LinearOrder L] {x y z : L}
    (hxy : CountableIntervalRel x y) (hyz : CountableIntervalRel y z) :
    CountableIntervalRel x z :=
  (hxy.union hyz).mono Set.uIcc_subset_uIcc_union_uIcc

/-- The countable condensation on a linear order `L`, whose equivalence relation is
`PaperLib.Order.CountableIntervalRel`. -/
@[expose] def countableCondensation (L : Type*) [LinearOrder L] : Condensation L where
  r := CountableIntervalRel
  iseqv := ⟨countableIntervalRel_refl, countableIntervalRel_symm, countableIntervalRel_trans⟩
  ordConnected_class' x := ⟨fun a ha b hb z hz ↦ by
    have hab : CountableIntervalRel a b :=
      countableIntervalRel_trans (countableIntervalRel_symm ha) hb
    have haz : CountableIntervalRel a z :=
      hab.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc hz))
    exact countableIntervalRel_trans ha haz⟩

/-- Definitional expansion of `PaperLib.Order.countableCondensation`. -/
theorem countableCondensation_def (L : Type*) [LinearOrder L] :
    (countableCondensation L).r = CountableIntervalRel := rfl

@[simp, grind =]
theorem countableCondensation_rel_iff {L : Type*} [LinearOrder L] {x y : L} :
    (countableCondensation L).r x y ↔ CountableIntervalRel x y := Iff.rfl

/-- Quotient linear order `L / ∼_ω` of `L` modulo the countable condensation. -/
@[expose] def CountableCondensation (L : Type*) [LinearOrder L] : Type _ :=
  (countableCondensation L).Quotient

/-- Induced partial order on `PaperLib.Order.CountableCondensation L`. -/
instance instPartialOrderCountableCondensation (L : Type*) [LinearOrder L] :
    PartialOrder (CountableCondensation L) :=
  (countableCondensation L).instPartialOrderQuotient

/-- Induced linear order on `PaperLib.Order.CountableCondensation L`. -/
noncomputable instance instLinearOrderCountableCondensation (L : Type*) [LinearOrder L] :
    LinearOrder (CountableCondensation L) :=
  (countableCondensation L).instLinearOrderQuotient

/-- Well-orderedness of `PaperLib.Order.CountableCondensation L` when `L` is well-ordered. -/
@[expose] instance instWellFoundedLTCountableCondensation (L : Type*) [LinearOrder L]
    [WellFoundedLT L] : WellFoundedLT (CountableCondensation L) :=
  (countableCondensation L).instWellFoundedLTQuotient

/-- `PaperLib.Order.CountableCondensation L` is empty when `L` is empty. -/
@[expose] instance instIsEmptyCountableCondensation (L : Type*) [LinearOrder L] [IsEmpty L] :
    IsEmpty (CountableCondensation L) :=
  (countableCondensation L).instIsEmptyQuotient

/-- `PaperLib.Order.CountableCondensation L` is nonempty when `L` is nonempty. -/
@[expose] instance instNonemptyCountableCondensation (L : Type*) [LinearOrder L] [Nonempty L] :
    Nonempty (CountableCondensation L) :=
  (countableCondensation L).instNonemptyQuotient

/-- Canonical monotone projection `L →o CountableCondensation L` onto the countable condensation
quotient. -/
@[expose] def countableCondensationMk {L : Type*} [LinearOrder L] :
    L →o CountableCondensation L :=
  (countableCondensation L).quotientOrderHom

/-- Definitional expansion of `PaperLib.Order.countableCondensationMk`. -/
theorem countableCondensationMk_def (L : Type*) [LinearOrder L] :
    countableCondensationMk (L := L) = (countableCondensation L).quotientOrderHom := rfl

/-- Surjectivity of `PaperLib.Order.countableCondensationMk`. -/
theorem surjective_countableCondensationMk (L : Type*) [LinearOrder L] :
    Function.Surjective (countableCondensationMk (L := L)) :=
  (countableCondensation L).surjective_mk

/-- Quotient induction principle for `PaperLib.Order.CountableCondensation L`. -/
@[elab_as_elim]
theorem CountableCondensation.ind {L : Type*} [LinearOrder L]
    {motive : CountableCondensation L → Prop}
    (h : ∀ x : L, motive (countableCondensationMk x)) (q : CountableCondensation L) : motive q :=
  (countableCondensation L).ind h q

/-- Binary quotient induction principle for `PaperLib.Order.CountableCondensation L`. -/
@[elab_as_elim]
theorem CountableCondensation.ind₂ {L : Type*} [LinearOrder L]
    {motive : CountableCondensation L → CountableCondensation L → Prop}
    (h : ∀ x y : L, motive (countableCondensationMk x) (countableCondensationMk y))
    (q₁ q₂ : CountableCondensation L) : motive q₁ q₂ :=
  (countableCondensation L).ind₂ h q₁ q₂

/-- Representative section order embedding `CountableCondensation L ↪o L`. -/
@[expose] noncomputable def countableCondensationOutEmbedding (L : Type*) [LinearOrder L] :
    CountableCondensation L ↪o L :=
  (countableCondensation L).outEmbedding

@[simp, grind =]
theorem countableCondensationMk_outEmbedding {L : Type*} [LinearOrder L]
    (q : CountableCondensation L) :
    countableCondensationMk (countableCondensationOutEmbedding L q) = q :=
  (countableCondensation L).mk_outEmbedding q

@[simp, grind =]
theorem countableCondensationMk_eq_iff {L : Type*} [LinearOrder L] {x y : L} :
    countableCondensationMk x = countableCondensationMk y ↔ CountableIntervalRel x y :=
  (countableCondensation L).mk_eq_mk_iff

@[simp, grind =]
theorem countableCondensationMk_le_iff {L : Type*} [LinearOrder L] {x y : L} :
    countableCondensationMk x ≤ countableCondensationMk y ↔ x ≤ y ∨ CountableIntervalRel x y :=
  (countableCondensation L).mk_le_mk_iff

@[simp, grind =]
theorem countableCondensationMk_lt_iff {L : Type*} [LinearOrder L] {x y : L} :
    countableCondensationMk x < countableCondensationMk y ↔ x < y ∧ ¬ CountableIntervalRel x y :=
  (countableCondensation L).mk_lt_mk_iff

/-- Strict comparison `countableCondensationMk x < countableCondensationMk y` holds iff every `a`
with `CountableIntervalRel x a` lies strictly below every `b` with `CountableIntervalRel y b`. -/
theorem countableCondensationMk_lt_iff_forall {L : Type*} [LinearOrder L] {x y : L} :
    countableCondensationMk x < countableCondensationMk y ↔
      ∀ a, CountableIntervalRel x a → ∀ b, CountableIntervalRel y b → a < b :=
  (countableCondensation L).mk_lt_mk_iff_forall

/-- `CountableCondensation L` is empty if and only if `L` is empty. -/
@[grind =]
theorem isEmpty_countableCondensation_iff {L : Type*} [LinearOrder L] :
    IsEmpty (CountableCondensation L) ↔ IsEmpty L :=
  (countableCondensation L).isEmpty_quotient_iff

/-- `CountableCondensation L` is nonempty if and only if `L` is nonempty. -/
@[grind =]
theorem nonempty_countableCondensation_iff {L : Type*} [LinearOrder L] :
    Nonempty (CountableCondensation L) ↔ Nonempty L :=
  (countableCondensation L).nonempty_quotient_iff

/-- `CountableCondensation L` has at most one element iff all pairs in `L` satisfy
`CountableIntervalRel`. -/
@[grind =]
theorem subsingleton_countableCondensation_iff {L : Type*} [LinearOrder L] :
    Subsingleton (CountableCondensation L) ↔ ∀ x y : L, CountableIntervalRel x y :=
  (countableCondensation L).subsingleton_quotient_iff

/-- `CountableCondensation L` is order-isomorphic to `PUnit` iff `L` is nonempty and all pairs in
`L` satisfy `CountableIntervalRel`. -/
theorem nonempty_countableCondensation_orderIso_punit_iff {L : Type*} [LinearOrder L] :
    Nonempty (CountableCondensation L ≃o PUnit.{v + 1}) ↔
      Nonempty L ∧ ∀ x y : L, CountableIntervalRel x y :=
  (countableCondensation L).nonempty_quotient_orderIso_punit_iff

/-- For any well-ordered linear order `L`, `typeLT (CountableCondensation L) ≤ typeLT L`. -/
theorem typeLT_countableCondensation_le {L : Type*} [LinearOrder L] [WellFoundedLT L] :
    typeLT (CountableCondensation L) ≤ typeLT L :=
  (countableCondensation L).typeLT_quotient_le

/-- Universal order-isomorphism descent for `PaperLib.Order.CountableCondensation L`. -/
@[expose] noncomputable def countableCondensationOrderIsoOfSurjective {L M : Type*} [LinearOrder L]
    [PartialOrder M] (φ : L →o M) (hsurj : Function.Surjective φ)
    (hrel : ∀ x y : L, CountableIntervalRel x y ↔ φ x = φ y) :
    CountableCondensation L ≃o M :=
  (countableCondensation L).quotientOrderIsoOfSurjective φ hsurj hrel

@[simp, grind =]
theorem countableCondensationOrderIsoOfSurjective_mk {L M : Type*} [LinearOrder L] [PartialOrder M]
    (φ : L →o M) (hsurj : Function.Surjective φ)
    (hrel : ∀ x y : L, CountableIntervalRel x y ↔ φ x = φ y) (x : L) :
    countableCondensationOrderIsoOfSurjective φ hsurj hrel (countableCondensationMk x) = φ x :=
  rfl

end CountableCondensation

end PaperLib.Order

namespace PaperLib.OrderIso

section

open PaperLib.Order

/-- Order isomorphisms preserve and reflect `PaperLib.Order.CountableIntervalRel`. -/
@[simp, grind =]
theorem countableIntervalRel_iff {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    (e : L₁ ≃o L₂) {x y : L₁} :
    CountableIntervalRel (e x) (e y) ↔ CountableIntervalRel x y := by
  rw [PaperLib.Order.countableIntervalRel_iff, PaperLib.Order.countableIntervalRel_iff]
  have himg : e '' Set.uIcc x y = Set.uIcc (e x) (e y) := by
    rcases le_total x y with hxy | hyx
    · rw [Set.uIcc_of_le hxy, Set.uIcc_of_le (e.monotone hxy), e.image_Icc]
    · rw [Set.uIcc_of_ge hyx, Set.uIcc_of_ge (e.monotone hyx), e.image_Icc]
  rw [← himg]
  exact ⟨Set.countable_of_injective_of_countable_image e.injective.injOn, fun h ↦ h.image e⟩

/-- Congruence of the countable condensation quotient under an order isomorphism `e : L₁ ≃o L₂`. -/
@[expose] def countableCondensationCongr {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    (e : L₁ ≃o L₂) : CountableCondensation L₁ ≃o CountableCondensation L₂ where
  toFun q := _root_.Quotient.liftOn q (fun x ↦ countableCondensationMk (e x)) fun _ _ h ↦
    countableCondensationMk_eq_iff.mpr ((countableIntervalRel_iff e).mpr h)
  invFun q := _root_.Quotient.liftOn q (fun y ↦ countableCondensationMk (e.symm y)) fun _ _ h ↦
    countableCondensationMk_eq_iff.mpr ((countableIntervalRel_iff e.symm).mpr h)
  left_inv q := CountableCondensation.ind (fun x ↦ by
    change countableCondensationMk (e.symm (e x)) = countableCondensationMk x
    simp) q
  right_inv q := CountableCondensation.ind (fun y ↦ by
    change countableCondensationMk (e (e.symm y)) = countableCondensationMk y
    simp) q
  map_rel_iff' {q₁ q₂} :=
    CountableCondensation.ind₂ (fun x y ↦ by
      change countableCondensationMk (e x) ≤ countableCondensationMk (e y) ↔
        countableCondensationMk x ≤ countableCondensationMk y
      simp only [countableCondensationMk_le_iff, e.map_rel_iff, countableIntervalRel_iff e]) q₁ q₂

@[simp, grind =]
theorem countableCondensationCongr_apply {L₁ L₂ : Type*} [LinearOrder L₁]
    [LinearOrder L₂] (e : L₁ ≃o L₂) (x : L₁) :
    countableCondensationCongr e (countableCondensationMk x) = countableCondensationMk (e x) := rfl

/-- Inverse of `PaperLib.OrderIso.countableCondensationCongr` is
`countableCondensationCongr e.symm`. -/
@[simp]
theorem countableCondensationCongr_symm {L₁ L₂ : Type*} [LinearOrder L₁]
    [LinearOrder L₂] (e : L₁ ≃o L₂) :
    (countableCondensationCongr e).symm = countableCondensationCongr e.symm := rfl

@[simp, grind =]
theorem countableCondensationCongr_symm_apply {L₁ L₂ : Type*} [LinearOrder L₁]
    [LinearOrder L₂] (e : L₁ ≃o L₂) (y : L₂) :
    (countableCondensationCongr e).symm (countableCondensationMk y) =
      countableCondensationMk (e.symm y) := rfl

end

end PaperLib.OrderIso

namespace PaperLib.OrderEmbedding

section

open PaperLib.Order

/-- Induced order embedding `CountableCondensation L₁ ↪o CountableCondensation L₂` obtained from
any order embedding `f : L₁ ↪o L₂` and any representative section
`s : CountableCondensation L₁ → L₁` satisfying `countableCondensationMk (s q) = q`. -/
@[expose] noncomputable def countableCondensationMapOfSection {L₁ L₂ : Type*}
    [LinearOrder L₁] [LinearOrder L₂] (f : L₁ ↪o L₂) (s : CountableCondensation L₁ → L₁)
    (hs : ∀ q : CountableCondensation L₁, countableCondensationMk (s q) = q) :
    CountableCondensation L₁ ↪o CountableCondensation L₂ :=
  _root_.OrderEmbedding.ofStrictMono (fun q ↦ countableCondensationMk (f (s q)))
    fun q₁ q₂ hlt ↦ by
      rw [← hs q₁, ← hs q₂, countableCondensationMk_lt_iff] at hlt
      rcases hlt with ⟨hxy, hn⟩
      rw [countableCondensationMk_lt_iff]
      refine ⟨f.strictMono hxy, fun hcnt ↦ hn ?_⟩
      rw [countableIntervalRel_iff] at hcnt ⊢
      exact Set.countable_of_injective_of_countable_image f.injective.injOn
        (hcnt.mono f.monotone.image_uIcc_subset)

@[simp, grind =]
theorem countableCondensationMapOfSection_apply {L₁ L₂ : Type*}
    [LinearOrder L₁] [LinearOrder L₂] (f : L₁ ↪o L₂) (s : CountableCondensation L₁ → L₁)
    (hs : ∀ q : CountableCondensation L₁, countableCondensationMk (s q) = q)
    (q : CountableCondensation L₁) :
    countableCondensationMapOfSection f s hs q = countableCondensationMk (f (s q)) := rfl

/-- Induced order embedding `CountableCondensation L₁ ↪o CountableCondensation L₂` obtained from any
order embedding `f : L₁ ↪o L₂` by evaluating `f` on canonical class representatives. -/
@[expose] noncomputable def countableCondensationMap {L₁ L₂ : Type*} [LinearOrder L₁]
    [LinearOrder L₂] (f : L₁ ↪o L₂) :
    CountableCondensation L₁ ↪o CountableCondensation L₂ :=
  countableCondensationMapOfSection f (countableCondensationOutEmbedding L₁)
    countableCondensationMk_outEmbedding

/-- Definitional evaluation of `PaperLib.OrderEmbedding.countableCondensationMap`. -/
theorem countableCondensationMap_def {L₁ L₂ : Type*} [LinearOrder L₁]
    [LinearOrder L₂] (f : L₁ ↪o L₂) (q : CountableCondensation L₁) :
    countableCondensationMap f q =
      countableCondensationMk (f (countableCondensationOutEmbedding L₁ q)) := rfl

end

end PaperLib.OrderEmbedding

namespace PaperLib.Order

section CountableCondensation

/-- On an order-convex subset `S : Set L`, `PaperLib.Order.CountableIntervalRel` on `↥S` agrees
with `PaperLib.Order.CountableIntervalRel` in the ambient linear order `L`. -/
@[simp, grind =]
theorem countableIntervalRel_subtype_iff {L : Type*} [LinearOrder L] {S : Set L}
    [Set.OrdConnected S] {x y : ↥S} :
    CountableIntervalRel x y ↔ CountableIntervalRel x.val y.val := by
  rw [countableIntervalRel_iff, countableIntervalRel_iff]
  have himg : Subtype.val '' Set.uIcc x y = Set.uIcc x.val y.val := by
    rcases le_total x y with hxy | hyx
    · rw [Set.uIcc_of_le hxy, Set.uIcc_of_le (Subtype.mk_le_mk.mp hxy), Set.image_subtypeVal_Icc]
    · rw [Set.uIcc_of_ge hyx, Set.uIcc_of_ge (Subtype.mk_le_mk.mp hyx), Set.image_subtypeVal_Icc]
  rw [← himg]
  exact ⟨fun h ↦ h.image Subtype.val,
    Set.countable_of_injective_of_countable_image Subtype.val_injective.injOn⟩

/-- Canonical representative-independent order embedding
`CountableCondensation ↥S ↪o CountableCondensation L` for an order-convex subset `S : Set L`. -/
@[expose] def ordConnectedCountableCondensationEmb {L : Type*} [LinearOrder L] (S : Set L)
    [Set.OrdConnected S] :
    CountableCondensation ↥S ↪o CountableCondensation L where
  toFun q := _root_.Quotient.liftOn q (fun x : ↥S ↦ countableCondensationMk x.val) fun _ _ h ↦
    countableCondensationMk_eq_iff.mpr (countableIntervalRel_subtype_iff.mp h)
  inj' := CountableCondensation.ind₂ fun x y h ↦ by
    change countableCondensationMk x.val = countableCondensationMk y.val at h
    exact countableCondensationMk_eq_iff.mpr
      (countableIntervalRel_subtype_iff.mpr (countableCondensationMk_eq_iff.mp h))
  map_rel_iff' {q₁ q₂} :=
    CountableCondensation.ind₂ (fun x y ↦ by
      change countableCondensationMk x.val ≤ countableCondensationMk y.val ↔
        countableCondensationMk x ≤ countableCondensationMk y
      simp only [countableCondensationMk_le_iff, countableIntervalRel_subtype_iff]
      rfl) q₁ q₂

@[simp, grind =]
theorem ordConnectedCountableCondensationEmb_apply {L : Type*} [LinearOrder L] (S : Set L)
    [Set.OrdConnected S] (x : ↥S) :
    ordConnectedCountableCondensationEmb S (countableCondensationMk x) =
      countableCondensationMk x.val := rfl

/-- Order reversal preserves `PaperLib.Order.CountableIntervalRel`. -/
@[simp, grind =]
theorem countableIntervalRel_toDual_iff {L : Type*} [LinearOrder L] {x y : L} :
    CountableIntervalRel (OrderDual.toDual x) (OrderDual.toDual y) ↔ CountableIntervalRel x y := by
  rw [countableIntervalRel_iff, countableIntervalRel_iff, Set.uIcc_toDual]
  exact ⟨fun h ↦ h.preimage OrderDual.toDual.injective,
    fun h ↦ h.preimage OrderDual.ofDual.injective⟩

/-- Canonical order isomorphism `(CountableCondensation L)ᵒᵈ ≃o CountableCondensation Lᵒᵈ`
commuting order duality with the countable condensation. -/
@[expose] def countableCondensationDualOrderIso (L : Type*) [LinearOrder L] :
    (CountableCondensation L)ᵒᵈ ≃o CountableCondensation Lᵒᵈ where
  toFun q := _root_.Quotient.liftOn (OrderDual.ofDual q)
    (fun x : L ↦ countableCondensationMk (OrderDual.toDual x)) fun _ _ h ↦
      countableCondensationMk_eq_iff.mpr (countableIntervalRel_toDual_iff.mpr h)
  invFun q := OrderDual.toDual (_root_.Quotient.liftOn q
    (fun x : Lᵒᵈ ↦ countableCondensationMk (OrderDual.ofDual x)) fun _ _ h ↦
      countableCondensationMk_eq_iff.mpr (countableIntervalRel_toDual_iff.mp h))
  left_inv q := OrderDual.rec (fun q' ↦ CountableCondensation.ind (fun _ ↦ rfl) q') q
  right_inv q := CountableCondensation.ind (fun _ ↦ rfl) q
  map_rel_iff' {q₁ q₂} :=
    OrderDual.rec (fun a ↦ OrderDual.rec (fun b ↦
      CountableCondensation.ind₂ (fun x y ↦ by
        change countableCondensationMk (OrderDual.toDual x) ≤
            countableCondensationMk (OrderDual.toDual y) ↔
          OrderDual.toDual (countableCondensationMk x) ≤
            OrderDual.toDual (countableCondensationMk y)
        rw [countableCondensationMk_le_iff, OrderDual.toDual_le_toDual, OrderDual.toDual_le_toDual,
          countableCondensationMk_le_iff, countableIntervalRel_toDual_iff]
        exact or_congr_right countableIntervalRel_comm) a b) q₂) q₁

@[simp, grind =]
theorem countableCondensationDualOrderIso_apply {L : Type*} [LinearOrder L] (x : L) :
    countableCondensationDualOrderIso L (OrderDual.toDual (countableCondensationMk x)) =
      countableCondensationMk (OrderDual.toDual x) := rfl

@[simp, grind =]
theorem countableCondensationDualOrderIso_symm_apply {L : Type*} [LinearOrder L] (x : Lᵒᵈ) :
    (countableCondensationDualOrderIso L).symm (countableCondensationMk x) =
      OrderDual.toDual (countableCondensationMk (OrderDual.ofDual x)) := rfl

/-- Every countable linear order condenses to at most one equivalence class under the countable
condensation. -/
theorem subsingleton_countableCondensation {L : Type*} [LinearOrder L] [Countable L] :
    Subsingleton (CountableCondensation L) :=
  subsingleton_countableCondensation_iff.mpr fun _ _ ↦ Set.to_countable _

/-- Subsingleton instance on `PaperLib.Order.CountableCondensation L` for countable `L`. -/
@[expose] instance instSubsingletonCountableCondensation (L : Type*) [LinearOrder L] [Countable L] :
    Subsingleton (CountableCondensation L) :=
  subsingleton_countableCondensation

/-- Every nonempty countable linear order condenses to a singleton chain `PUnit` under the
countable condensation. -/
theorem nonempty_countableCondensation_orderIso_punit {L : Type*} [LinearOrder L] [Countable L]
    [Nonempty L] : Nonempty (CountableCondensation L ≃o PUnit.{v + 1}) :=
  nonempty_countableCondensation_orderIso_punit_iff.mpr
    ⟨inferInstance, fun _ _ ↦ Set.to_countable _⟩

/-- In `ℝ`, two points have a countable closed interval between them if and only if they are
equal. -/
@[simp, grind =]
theorem countableIntervalRel_real_iff {x y : ℝ} : CountableIntervalRel x y ↔ x = y := by
  rcases le_total x y with hxy | hyx
  · rw [countableIntervalRel_iff_Icc hxy, Cardinal.Real.Icc_countable_iff]
    exact ⟨le_antisymm hxy, fun h ↦ h ▸ le_rfl⟩
  · rw [countableIntervalRel_comm, countableIntervalRel_iff_Icc hyx,
      Cardinal.Real.Icc_countable_iff]
    exact ⟨fun h ↦ le_antisymm h hyx, fun h ↦ h ▸ le_rfl⟩

/-- The countable condensation quotient of `ℝ` is canonically order-isomorphic to `ℝ`. -/
@[expose] noncomputable def countableCondensationRealOrderIso : CountableCondensation ℝ ≃o ℝ :=
  countableCondensationOrderIsoOfSurjective OrderHom.id Function.surjective_id
    fun _ _ ↦ countableIntervalRel_real_iff

/-- In `CountableCondensation ℝ`, `0` and `1` project to strictly ordered distinct classes. -/
theorem countableCondensationMk_zero_lt_one_real :
    countableCondensationMk (0 : ℝ) < countableCondensationMk (1 : ℝ) := by
  simp

/-- `CountableCondensation ℝ` is nontrivial (`|ℝ / ∼_ω| ≥ 2`). -/
@[expose] instance instNontrivialCountableCondensationReal :
    Nontrivial (CountableCondensation ℝ) :=
  ⟨⟨countableCondensationMk 0, countableCondensationMk 1,
    countableCondensationMk_zero_lt_one_real.ne⟩⟩

end CountableCondensation

/-! ### 3. Hausdorff cofinal and coinitial sequences -/

section HausdorffCofinal

/-- **Hausdorff's cofinal sequence theorem**: every linear order `L` admits a strictly increasing
well-ordered sequence `f : (Order.cof L).ord.ToType ↪o L` whose range is cofinal in `L`. -/
theorem exists_strictMono_isCofinal_range (L : Type u) [LinearOrder L] :
    ∃ f : (_root_.Order.cof L).ord.ToType ↪o L, IsCofinal (Set.range f) := by
  obtain ⟨s, hs_cof, hs_card⟩ := _root_.Order.exists_cof_eq L
  obtain ⟨r, hr_wo, hr_type⟩ := Cardinal.exists_ord_eq s
  let R : Set ↥s := {x : ↥s | ∀ y : ↥s, r y x → y < x}
  have hR_cof : IsCofinal (Subtype.val '' R) :=
    hs_cof.trans (@isCofinal_setOfPred_imp_lt ↥s _ r hr_wo.wf)
  let emb : ((· < ·) : ↥R → ↥R → Prop) ↪r r :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := fun {x y} ↦ by
        refine ⟨fun hxy ↦ y.property x.val hxy, fun hxy ↦ ?_⟩
        rcases trichotomous_of r x.val y.val with h | heq | h
        · exact h
        · exact (lt_irrefl _ (Subtype.ext heq ▸ hxy)).elim
        · exact (lt_asymm hxy (x.property y.val h)).elim }
  have wfR : WellFoundedLT ↥R := emb.wellFounded hr_wo.wf
  have hle₁ : typeLT ↥R ≤ (_root_.Order.cof L).ord := by
    rw [← hs_card, hr_type]
    exact emb.ordinal_type_le
  have hle₂ : (_root_.Order.cof L).ord ≤ typeLT ↥R := by
    have hcof : _root_.Order.cof L ≤ #↥R :=
      (Cardinal.mk_image_eq Subtype.val_injective) ▸ _root_.Order.cof_le hR_cof
    have hcard : #↥R = (typeLT ↥R).card := (Ordinal.card_type _).symm
    exact (Cardinal.ord_le_ord.mpr (hcard ▸ hcof)).trans (Cardinal.ord_card_le _)
  have htype : typeLT (_root_.Order.cof L).ord.ToType = typeLT ↥R :=
    (Ordinal.type_toType _).trans (le_antisymm hle₂ hle₁)
  obtain ⟨e_rel⟩ := Ordinal.type_eq.mp htype
  let e : (_root_.Order.cof L).ord.ToType ≃o ↥R := OrderIso.ofRelIsoLT e_rel
  let incl : ↥R ↪o L := (OrderEmbedding.subtype (· ∈ R)).trans (OrderEmbedding.subtype (· ∈ s))
  refine ⟨e.toOrderEmbedding.trans incl, ?_⟩
  have hrange : Set.range (e.toOrderEmbedding.trans incl) = Subtype.val '' R := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(e i).val, (e i).property, rfl⟩
    · rintro ⟨y, hyR, rfl⟩
      refine ⟨e.symm ⟨y, hyR⟩, ?_⟩
      change ((e (e.symm ⟨y, hyR⟩)).val : L) = y.val
      rw [e.apply_symm_apply]
  rwa [hrange]

/-- **Ordinal minimality of cofinality**: if `f : o.ToType ↪o L` has cofinal range in `L`, then
`(Order.cof L).ord ≤ o`. -/
theorem ord_cof_le_of_isCofinal_range {L : Type u} [LinearOrder L] {o : Ordinal.{u}}
    (f : o.ToType ↪o L) (hf : IsCofinal (Set.range f)) :
    (_root_.Order.cof L).ord ≤ o := by
  have hcof : _root_.Order.cof L ≤ o.card := by
    calc
      _root_.Order.cof L ≤ #↥(Set.range f) := _root_.Order.cof_le hf
      _ = #(o.ToType) := Cardinal.mk_range_eq f f.injective
      _ = o.card := Cardinal.mk_toType o
  exact (Cardinal.ord_le_ord.mpr hcof).trans (Cardinal.ord_card_le o)

/-- **Hausdorff's coinitial sequence theorem**: every linear order `L` admits an order embedding
`f : ((Order.cof Lᵒᵈ).ord.ToType)ᵒᵈ ↪o L` whose range is coinitial in `L`. -/
theorem exists_strictAnti_isCoinitial_range (L : Type u) [LinearOrder L] :
    ∃ f : ((_root_.Order.cof Lᵒᵈ).ord.ToType)ᵒᵈ ↪o L, IsCoinitial (Set.range f) := by
  obtain ⟨g, hg⟩ := exists_strictMono_isCofinal_range Lᵒᵈ
  refine ⟨g.dual, fun x ↦ ?_⟩
  obtain ⟨y, ⟨i, hi⟩, hxy⟩ := hg (OrderDual.toDual x)
  exact ⟨OrderDual.ofDual y, ⟨OrderDual.toDual i, congrArg OrderDual.ofDual hi⟩, hxy⟩

/-- **Ordinal minimality of coinitiality**: if `f : (o.ToType)ᵒᵈ ↪o L` has coinitial range in `L`,
then `(Order.cof Lᵒᵈ).ord ≤ o`. -/
theorem ord_cof_dual_le_of_isCoinitial_range {L : Type u} [LinearOrder L] {o : Ordinal.{u}}
    (f : (o.ToType)ᵒᵈ ↪o L) (hf : IsCoinitial (Set.range f)) :
    (_root_.Order.cof Lᵒᵈ).ord ≤ o := by
  refine ord_cof_le_of_isCofinal_range (L := Lᵒᵈ) f.dual fun x ↦ ?_
  obtain ⟨y, ⟨i, hi⟩, hyx⟩ := hf (OrderDual.ofDual x)
  exact ⟨OrderDual.toDual y, ⟨OrderDual.ofDual i, congrArg OrderDual.toDual hi⟩, hyx⟩

end HausdorffCofinal

/-! ### 4. Tails, heads, and binary lexicographic sum decompositions -/

section TailAndHead

section Preorder

variable {L : Type*} [Preorder L]

/-- A subset `T : Set L` of a preorder is a tail (nonempty final segment) when `T` is nonempty and
upward-closed (`IsUpperSet T`). -/
@[expose] def IsTail (T : Set L) : Prop := T.Nonempty ∧ IsUpperSet T

/-- Definitional expansion of `PaperLib.Order.IsTail`. -/
theorem isTail_def (T : Set L) : IsTail T ↔ T.Nonempty ∧ IsUpperSet T := Iff.rfl

/-- Characterization of `PaperLib.Order.IsTail` as nonemptiness and upward closure. -/
@[grind =]
theorem isTail_iff {T : Set L} : IsTail T ↔ T.Nonempty ∧ IsUpperSet T := Iff.rfl

/-- Every tail is nonempty. -/
theorem IsTail.nonempty {T : Set L} (hT : IsTail T) : T.Nonempty := hT.1

/-- Every tail is an upper set. -/
theorem IsTail.isUpperSet {T : Set L} (hT : IsTail T) : IsUpperSet T := hT.2

/-- A subset `H : Set L` of a preorder is a head (nonempty initial segment) when `H` is nonempty
and downward-closed (`IsLowerSet H`). -/
@[expose] def IsHead (H : Set L) : Prop := H.Nonempty ∧ IsLowerSet H

/-- Definitional expansion of `PaperLib.Order.IsHead`. -/
theorem isHead_def (H : Set L) : IsHead H ↔ H.Nonempty ∧ IsLowerSet H := Iff.rfl

/-- Characterization of `PaperLib.Order.IsHead` as nonemptiness and downward closure. -/
@[grind =]
theorem isHead_iff {H : Set L} : IsHead H ↔ H.Nonempty ∧ IsLowerSet H := Iff.rfl

/-- Every head is nonempty. -/
theorem IsHead.nonempty {H : Set L} (hH : IsHead H) : H.Nonempty := hH.1

/-- Every head is a lower set. -/
theorem IsHead.isLowerSet {H : Set L} (hH : IsHead H) : IsLowerSet H := hH.2

/-- Every principal upper ray `Set.Ici x` is a tail. -/
@[simp]
theorem isTail_Ici (x : L) : IsTail (Set.Ici x) := ⟨Set.nonempty_Ici, IsUpperSet.Ici x⟩

/-- Every principal lower ray `Set.Iic x` is a head. -/
@[simp]
theorem isHead_Iic (x : L) : IsHead (Set.Iic x) := ⟨Set.nonempty_Iic, IsLowerSet.Iic x⟩

/-- Order duality exchanges heads in `L` with tails in `Lᵒᵈ`. -/
@[simp, grind =]
theorem isTail_preimage_ofDual_iff {S : Set L} :
    IsTail (OrderDual.ofDual ⁻¹' S) ↔ IsHead S :=
  ⟨fun ⟨⟨x, hx⟩, hup⟩ ↦ ⟨⟨OrderDual.ofDual x, hx⟩, hup⟩,
    fun ⟨⟨x, hx⟩, hlow⟩ ↦ ⟨⟨OrderDual.toDual x, hx⟩, hlow⟩⟩

/-- Order duality exchanges tails in `L` with heads in `Lᵒᵈ`. -/
@[simp, grind =]
theorem isHead_preimage_ofDual_iff {S : Set L} :
    IsHead (OrderDual.ofDual ⁻¹' S) ↔ IsTail S :=
  ⟨fun ⟨⟨x, hx⟩, hlow⟩ ↦ ⟨⟨OrderDual.ofDual x, hx⟩, hlow⟩,
    fun ⟨⟨x, hx⟩, hup⟩ ↦ ⟨⟨OrderDual.toDual x, hx⟩, hup⟩⟩

end Preorder

end TailAndHead

end PaperLib.Order

namespace PaperLib.IsUpperSet

/-- Canonical binary lexicographic decomposition `L ≃o ↥(Tᶜ) ⊕ₗ ↥T` induced by any upper set
`T : Set L` in a linear order `L`. -/
@[expose] noncomputable def complSumLexOrderIso {L : Type*} [LinearOrder L] {T : Set L}
    (hT : IsUpperSet T) :
    L ≃o ↥(Tᶜ) ⊕ₗ ↥T where
  toFun x := @dite (↥(Tᶜ) ⊕ₗ ↥T) (x ∈ T) (Classical.propDecidable (x ∈ T))
    (fun hx ↦ toLex (Sum.inr ⟨x, hx⟩)) (fun hx ↦ toLex (Sum.inl ⟨x, hx⟩))
  invFun p := match ofLex p with
    | Sum.inl x => x.val
    | Sum.inr x => x.val
  left_inv x := by
    dsimp only
    by_cases hx : x ∈ T
    · rw [dite_eq_left_of_eq_true (eq_true hx), ofLex_toLex]
    · rw [dite_eq_right_of_eq_false (eq_false hx), ofLex_toLex]
  right_inv p := by
    induction p using Lex.rec with | h p =>
    rcases p with ⟨x, hx⟩ | ⟨x, hx⟩
    · dsimp only
      rw [ofLex_toLex]
      exact dite_eq_right_of_eq_false (eq_false hx)
    · dsimp only
      rw [ofLex_toLex]
      exact dite_eq_left_of_eq_true (eq_true hx)
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk]
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
    · rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hy)]
      simp
    · rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_right_of_eq_false (eq_false hy)]
      exact iff_of_false Sum.Lex.not_inr_le_inl fun hxy ↦ hy (hT hxy hx)
    · rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_left_of_eq_true (eq_true hy)]
      refine iff_of_true (Sum.Lex.inl_le_inr _ _) ?_
      by_contra! hyx
      exact hx (hT hyx.le hy)
    · rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_right_of_eq_false (eq_false hy)]
      simp

@[simp]
theorem complSumLexOrderIso_apply_of_mem {L : Type*} [LinearOrder L] {T : Set L}
    (hT : IsUpperSet T) {x : L} (hx : x ∈ T) :
    complSumLexOrderIso hT x = toLex (Sum.inr ⟨x, hx⟩) :=
  dite_eq_left_of_eq_true (eq_true hx)

@[simp]
theorem complSumLexOrderIso_apply_of_not_mem {L : Type*} [LinearOrder L]
    {T : Set L} (hT : IsUpperSet T) {x : L} (hx : x ∉ T) :
    complSumLexOrderIso hT x = toLex (Sum.inl ⟨x, hx⟩) :=
  dite_eq_right_of_eq_false (eq_false hx)

@[simp, grind =]
theorem complSumLexOrderIso_symm_inl {L : Type*} [LinearOrder L] {T : Set L}
    (hT : IsUpperSet T) (x : ↥(Tᶜ)) :
    (complSumLexOrderIso hT).symm (toLex (Sum.inl x)) = x.val := rfl

@[simp, grind =]
theorem complSumLexOrderIso_symm_inr {L : Type*} [LinearOrder L] {T : Set L}
    (hT : IsUpperSet T) (x : ↥T) :
    (complSumLexOrderIso hT).symm (toLex (Sum.inr x)) = x.val := rfl

end PaperLib.IsUpperSet

namespace PaperLib.IsLowerSet

/-- Canonical binary lexicographic decomposition `L ≃o ↥H ⊕ₗ ↥(Hᶜ)` induced by any lower set
`H : Set L` in a linear order `L`. -/
@[expose] noncomputable def sumLexComplOrderIso {L : Type*} [LinearOrder L] {H : Set L}
    (hH : IsLowerSet H) :
    L ≃o ↥H ⊕ₗ ↥(Hᶜ) where
  toFun x := @dite (↥H ⊕ₗ ↥(Hᶜ)) (x ∈ H) (Classical.propDecidable (x ∈ H))
    (fun hx ↦ toLex (Sum.inl ⟨x, hx⟩)) (fun hx ↦ toLex (Sum.inr ⟨x, hx⟩))
  invFun p := match ofLex p with
    | Sum.inl x => x.val
    | Sum.inr x => x.val
  left_inv x := by
    dsimp only
    by_cases hx : x ∈ H
    · rw [dite_eq_left_of_eq_true (eq_true hx), ofLex_toLex]
    · rw [dite_eq_right_of_eq_false (eq_false hx), ofLex_toLex]
  right_inv p := by
    induction p using Lex.rec with | h p =>
    rcases p with ⟨x, hx⟩ | ⟨x, hx⟩
    · dsimp only
      rw [ofLex_toLex]
      exact dite_eq_left_of_eq_true (eq_true hx)
    · dsimp only
      rw [ofLex_toLex]
      exact dite_eq_right_of_eq_false (eq_false hx)
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk]
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H
    · rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hy)]
      simp
    · rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_right_of_eq_false (eq_false hy)]
      refine iff_of_true (Sum.Lex.inl_le_inr _ _) ?_
      by_contra! hyx
      exact hy (hH hyx.le hx)
    · rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_left_of_eq_true (eq_true hy)]
      exact iff_of_false Sum.Lex.not_inr_le_inl fun hxy ↦ hx (hH hxy hy)
    · rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_right_of_eq_false (eq_false hy)]
      simp

@[simp]
theorem sumLexComplOrderIso_apply_of_mem {L : Type*} [LinearOrder L] {H : Set L}
    (hH : IsLowerSet H) {x : L} (hx : x ∈ H) :
    sumLexComplOrderIso hH x = toLex (Sum.inl ⟨x, hx⟩) :=
  dite_eq_left_of_eq_true (eq_true hx)

@[simp]
theorem sumLexComplOrderIso_apply_of_not_mem {L : Type*} [LinearOrder L]
    {H : Set L} (hH : IsLowerSet H) {x : L} (hx : x ∉ H) :
    sumLexComplOrderIso hH x = toLex (Sum.inr ⟨x, hx⟩) :=
  dite_eq_right_of_eq_false (eq_false hx)

@[simp, grind =]
theorem sumLexComplOrderIso_symm_inl {L : Type*} [LinearOrder L] {H : Set L}
    (hH : IsLowerSet H) (x : ↥H) :
    (sumLexComplOrderIso hH).symm (toLex (Sum.inl x)) = x.val := rfl

@[simp, grind =]
theorem sumLexComplOrderIso_symm_inr {L : Type*} [LinearOrder L] {H : Set L}
    (hH : IsLowerSet H) (x : ↥(Hᶜ)) :
    (sumLexComplOrderIso hH).symm (toLex (Sum.inr x)) = x.val := rfl

end PaperLib.IsLowerSet

namespace PaperLib.Order

section TailAndHead

section LinearOrder

/-- Anchored sum characterization of tails: `T : Set L` is a tail of a linear order `L` if and
only if `T` is nonempty and `L` decomposes as `L ≃o L' ⊕ₗ ↥T` via an order isomorphism sending each
`t : ↥T` to `toLex (Sum.inr t)`. -/
theorem isTail_iff_exists_sumLex {L : Type u} [LinearOrder L] {T : Set L} :
    IsTail T ↔
      T.Nonempty ∧ ∃ (L' : Type u) (_ : LinearOrder L') (e : L ≃o L' ⊕ₗ ↥T),
        ∀ t : ↥T, e t.val = toLex (Sum.inr t) := by
  refine ⟨fun ⟨hne, hup⟩ ↦ ⟨hne, ↥(Tᶜ), inferInstance, PaperLib.IsUpperSet.complSumLexOrderIso hup,
    fun t ↦ PaperLib.IsUpperSet.complSumLexOrderIso_apply_of_mem hup t.property⟩, ?_⟩
  rintro ⟨hne, L', _, e, he⟩
  refine ⟨hne, fun x y hxy hx ↦ ?_⟩
  have hle : toLex (Sum.inr ⟨x, hx⟩) ≤ e y := he ⟨x, hx⟩ ▸ e.monotone hxy
  obtain ⟨t, ht⟩ : ∃ t : ↥T, e y = toLex (Sum.inr t) := by
    generalize e y = p at hle ⊢
    induction p using Lex.rec with | h p =>
    rcases p with a | t
    · exact (Sum.Lex.not_inr_le_inl hle).elim
    · exact ⟨t, rfl⟩
  exact e.injective (ht.trans (he t).symm) ▸ t.property

/-- Anchored sum characterization of heads: `H : Set L` is a head of a linear order `L` if and
only if `H` is nonempty and `L` decomposes as `L ≃o ↥H ⊕ₗ L'` via an order isomorphism sending each
`h : ↥H` to `toLex (Sum.inl h)`. -/
theorem isHead_iff_exists_sumLex {L : Type u} [LinearOrder L] {H : Set L} :
    IsHead H ↔
      H.Nonempty ∧ ∃ (L' : Type u) (_ : LinearOrder L') (e : L ≃o ↥H ⊕ₗ L'),
        ∀ h : ↥H, e h.val = toLex (Sum.inl h) := by
  refine ⟨fun ⟨hne, hlow⟩ ↦ ⟨hne, ↥(Hᶜ), inferInstance,
    PaperLib.IsLowerSet.sumLexComplOrderIso hlow,
    fun h ↦ PaperLib.IsLowerSet.sumLexComplOrderIso_apply_of_mem hlow h.property⟩, ?_⟩
  rintro ⟨hne, L', _, e, he⟩
  refine ⟨hne, fun x y hyx hx ↦ ?_⟩
  have hle : e y ≤ toLex (Sum.inl ⟨x, hx⟩) := he ⟨x, hx⟩ ▸ e.monotone hyx
  obtain ⟨h, hh⟩ : ∃ h : ↥H, e y = toLex (Sum.inl h) := by
    generalize e y = p at hle ⊢
    induction p using Lex.rec with | h p =>
    rcases p with h | b
    · exact ⟨h, rfl⟩
    · exact (Sum.Lex.not_inr_le_inl hle).elim
  exact e.injective (hh.trans (he h).symm) ▸ h.property

/-- Isomorphism-type sum characterization of tails: a linear order `T₀` is order-isomorphic to a
tail of `L` if and only if `T₀` is nonempty and `L ≃o L' ⊕ₗ T₀` for some linear order `L'`. -/
theorem exists_isTail_orderIso_iff_exists_sumLex {L T₀ : Type u} [LinearOrder L]
    [LinearOrder T₀] :
    (∃ T : Set L, IsTail T ∧ Nonempty (↥T ≃o T₀)) ↔
      Nonempty T₀ ∧ ∃ (L' : Type u) (_ : LinearOrder L'), Nonempty (L ≃o L' ⊕ₗ T₀) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, ⟨hne, hup⟩, ⟨i⟩⟩
    exact ⟨Nonempty.map i hne.to_subtype, ↥(Tᶜ), inferInstance,
      ⟨(PaperLib.IsUpperSet.complSumLexOrderIso hup).trans
        (OrderIso.sumLexCongr (OrderIso.refl _) i)⟩⟩
  · rintro ⟨⟨t₀⟩, L', _, ⟨e⟩⟩
    let emb : T₀ ↪o L := (OrderEmbedding.sumLexInr L' T₀).trans e.symm.toOrderEmbedding
    have hrangeIso : ↥(Set.range emb) ≃o T₀ :=
      ({ Equiv.ofInjective emb emb.injective with map_rel_iff' := emb.map_rel_iff } :
        T₀ ≃o ↥(Set.range emb)).symm
    refine ⟨Set.range emb, ⟨⟨emb t₀, t₀, rfl⟩, ?_⟩, ⟨hrangeIso⟩⟩
    rintro x y hxy ⟨t, rfl⟩
    have hle : toLex (Sum.inr t) ≤ e y := by simpa [emb] using e.monotone hxy
    generalize hp : e y = p at hle
    induction p using Lex.rec with | h p =>
    rcases p with a | t'
    · exact (Sum.Lex.not_inr_le_inl hle).elim
    · exact ⟨t', by simp [emb, ← hp]⟩

/-- Isomorphism-type sum characterization of heads: a linear order `H₀` is order-isomorphic to a
head of `L` if and only if `H₀` is nonempty and `L ≃o H₀ ⊕ₗ L'` for some linear order `L'`. -/
theorem exists_isHead_orderIso_iff_exists_sumLex {L H₀ : Type u} [LinearOrder L]
    [LinearOrder H₀] :
    (∃ H : Set L, IsHead H ∧ Nonempty (↥H ≃o H₀)) ↔
      Nonempty H₀ ∧ ∃ (L' : Type u) (_ : LinearOrder L'), Nonempty (L ≃o H₀ ⊕ₗ L') := by
  refine ⟨?_, ?_⟩
  · rintro ⟨H, ⟨hne, hlow⟩, ⟨i⟩⟩
    exact ⟨Nonempty.map i hne.to_subtype, ↥(Hᶜ), inferInstance,
      ⟨(PaperLib.IsLowerSet.sumLexComplOrderIso hlow).trans
        (OrderIso.sumLexCongr i (OrderIso.refl _))⟩⟩
  · rintro ⟨⟨h₀⟩, L', _, ⟨e⟩⟩
    let emb : H₀ ↪o L := (OrderEmbedding.sumLexInl H₀ L').trans e.symm.toOrderEmbedding
    have hrangeIso : ↥(Set.range emb) ≃o H₀ :=
      ({ Equiv.ofInjective emb emb.injective with map_rel_iff' := emb.map_rel_iff } :
        H₀ ≃o ↥(Set.range emb)).symm
    refine ⟨Set.range emb, ⟨⟨emb h₀, h₀, rfl⟩, ?_⟩, ⟨hrangeIso⟩⟩
    rintro x y hyx ⟨h, rfl⟩
    have hle : e y ≤ toLex (Sum.inl h) := by simpa [emb] using e.monotone hyx
    generalize hp : e y = p at hle
    induction p using Lex.rec with | h p =>
    rcases p with h' | b
    · exact ⟨h', by simp [emb, ← hp]⟩
    · exact (Sum.Lex.not_inr_le_inl hle).elim

/-- Sharpness of the anchoring condition in `PaperLib.Order.isTail_iff_exists_sumLex` and
`PaperLib.Order.isHead_iff_exists_sumLex`: the subset `S = {z : ℤ | Even z}` is nonempty and
satisfies both `Nonempty (ℤ ≃o PEmpty ⊕ₗ ↥S)` and `Nonempty (ℤ ≃o ↥S ⊕ₗ PEmpty)`, yet is neither
a tail nor a head of `ℤ`. -/
theorem exists_set_int_sumLex_not_isTail_not_isHead :
    ∃ S : Set ℤ, S.Nonempty ∧
      (∃ (L' : Type) (_ : LinearOrder L'), Nonempty (ℤ ≃o L' ⊕ₗ ↥S)) ∧
      (∃ (L' : Type) (_ : LinearOrder L'), Nonempty (ℤ ≃o ↥S ⊕ₗ L')) ∧
      ¬ IsTail S ∧ ¬ IsHead S := by
  let S : Set ℤ := {z : ℤ | ∃ k : ℤ, z = 2 * k}
  have heIso : ℤ ≃o ↥S :=
    { toFun := fun n ↦ ⟨2 * n, n, rfl⟩
      invFun := fun z ↦ z.val / 2
      left_inv := fun n ↦ Int.mul_ediv_cancel_left n (by decide)
      right_inv := fun ⟨z, k, hk⟩ ↦ Subtype.ext (by
        change 2 * (z / 2) = z
        rw [hk, Int.mul_ediv_cancel_left k (by decide)])
      map_rel_iff' := fun {a b} ↦ by
        change 2 * a ≤ 2 * b ↔ a ≤ b
        omega }
  refine ⟨S, ⟨0, 0, rfl⟩,
    ⟨PEmpty, inferInstance, ⟨heIso.trans (OrderIso.emptySumLex (β := PEmpty)).symm⟩⟩,
    ⟨PEmpty, inferInstance, ⟨heIso.trans (OrderIso.sumLexEmpty (β := PEmpty)).symm⟩⟩, ?_, ?_⟩
  · rintro ⟨_, hup⟩
    obtain ⟨k, hk⟩ := hup (by decide : (0 : ℤ) ≤ 1) ⟨0, rfl⟩
    omega
  · rintro ⟨_, hlow⟩
    obtain ⟨k, hk⟩ := hlow (by decide : (-1 : ℤ) ≤ 0) ⟨0, rfl⟩
    omega

end LinearOrder

end TailAndHead

end PaperLib.Order
