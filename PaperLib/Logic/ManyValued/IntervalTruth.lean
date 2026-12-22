/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ManyValued.LatticeOverlap
public import PaperLib.Order.Lattice.InvolutionLattice
public import Mathlib.Order.Interval.Basic

/-!
# Interval Truth Lattices, De Morgan Involutions, and Interval-Valued Fuzzy Sets

This module develops the monotone-pair interval truth carrier
$L^{[2]} = \{(a, b) \in L \times L \mid a \le b\}$ equipped with the componentwise product
(truth) order, its complete distributive and De Morgan lattice structures, the
Gehrke–Walker–Walker criterion for Kleene regularity of $L^{[2]}$, and interval-valued fuzzy sets
over the real unit interval $[0, 1]$, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Interval truth carrier and complete distributive lattice** (`FuzzySet.IntervalTruth`):
   ordered pairs `⟨lower, upper, lower_le_upper⟩` over `L` ordered componentwise
   (`x ≤ y ↔ x.lower ≤ y.lower ∧ x.upper ≤ y.upper`), diagonal order embedding
   `IntervalTruth.pureOrderEmbedding`, bijection `IntervalTruth.equivNonemptyInterval`
   contrasting the truth order with the interval-inclusion (precision) order on
   `NonemptyInterval L`, and induced `Lattice`, `DistribLattice`, `BoundedOrder`, and
   `CompleteLattice` structures with coordinatewise suprema, infima, and infinite distributivity.
2. **De Morgan involutions and Kleene regularity characterization**
   (`IntervalTruth.complOfAnti`, `IntervalTruth.complNegator`,
   `IntervalTruth.instInvolutionLattice`, `IntervalTruth.instDeMorganAlgebra`,
   `IntervalTruth.isKleeneRegular_iff`): endpoint-swapping reflection `(a, b) ↦ (inv b, inv a)`,
   induced `InvolutionLattice`, `BoundedInvolutionLattice`, and `DeMorganAlgebra` instances,
   equivalence `IsKleeneRegular (IntervalTruth L) ↔ ∀ a : L, a ⊔ inv a = ⊤` (yielding a
   `KleeneLattice` over any `BooleanAlgebra`), and complete De Morgan laws via `LatticeNegator`.
3. **Unit-interval truth values and interval-valued fuzzy sets** (`FuzzySet.UnitIntervalTruth`,
   `FuzzySet.IntervalValuedFuzzySet`, `FuzzySet.LFuzzySet.ivCompl`): closed subintervals of
   `unitInterval` with standard involution `[a, b] ↦ [1 - b, 1 - a]`, real-interval reflection
   `IntervalTruth.realUnitCompl`, pointwise complementation and complete De Morgan laws on
   interval-valued fuzzy sets, and sharpness theorems showing non-Kleene-regularity,
   incomparability, and join non-primality in `UnitIntervalTruth`.

## Main definitions

* `FuzzySet.IntervalTruth`: monotone-pair interval truth values `[x⁻, x⁺]` with `x⁻ ≤ x⁺` under
  the componentwise product truth order.
* `FuzzySet.IntervalTruth.pure`, `FuzzySet.IntervalTruth.pureOrderEmbedding`: diagonal order
  embedding `a ↦ [a, a]`.
* `FuzzySet.IntervalTruth.equivNonemptyInterval`: canonical bijection with `NonemptyInterval L`.
* `FuzzySet.IntervalTruth.instCompleteLattice`: coordinatewise complete lattice structure on
  `IntervalTruth L`.
* `FuzzySet.IntervalTruth.complOfAnti`, `FuzzySet.IntervalTruth.complNegator`,
  `FuzzySet.IntervalTruth.instDeMorganAlgebra`,
  `FuzzySet.IntervalTruth.kleeneLatticeOfBoolean`: endpoint-swapping reflections and induced
  involution/De Morgan/Kleene structures.
* `FuzzySet.UnitIntervalTruth`, `FuzzySet.IntervalTruth.unitCompl`,
  `FuzzySet.IntervalTruth.realUnitCompl`, `FuzzySet.IntervalValuedFuzzySet`,
  `FuzzySet.LFuzzySet.ivCompl`: unit-interval truth values, standard complements, and
  interval-valued fuzzy sets.

## Main results

* `FuzzySet.IntervalTruth.nonemptyInterval_le_iff`: contrast between the product truth order and
  the inclusion (precision) order on `NonemptyInterval L`.
* `FuzzySet.IntervalTruth.inf_sSup_eq`, `FuzzySet.IntervalTruth.sInf_sup_eq`: frame and coframe
  infinite distributivity over a complete distributive lattice.
* `FuzzySet.IntervalTruth.isKleeneRegular_iff`: Gehrke–Walker–Walker characterization of Kleene
  regularity of `IntervalTruth L`.
* `FuzzySet.IntervalTruth.unitCompl_sSup`, `FuzzySet.IntervalTruth.unitCompl_sInf`,
  `FuzzySet.LFuzzySet.ivCompl_iSup`, `FuzzySet.LFuzzySet.ivCompl_iInf`: complete De Morgan laws
  on `UnitIntervalTruth` and interval-valued fuzzy sets.
* `FuzzySet.IntervalTruth.not_isKleeneRegular_unitIntervalTruth`,
  `FuzzySet.IntervalTruth.exists_incomparable_unitIntervalTruth`,
  `FuzzySet.IntervalTruth.exists_le_sup_not_le_unitIntervalTruth`: sharpness results for
  `UnitIntervalTruth`.

## References

* I. B. Turksen, *Interval valued fuzzy sets based on normal forms*, *Fuzzy Sets and Systems*
  (1986), doi:10.1016/0165-0114(86)90077-1.
* M. B. Gorzałczany, *A method of inference in approximate reasoning based on interval-valued
  fuzzy sets*, *Fuzzy Sets and Systems* (1987), doi:10.1016/0165-0114(87)90148-5.
* K. T. Atanassov and G. Gargov, *Interval valued intuitionistic fuzzy sets*, *Fuzzy Sets and
  Systems* (1989), doi:10.1016/0165-0114(89)90205-4.
* R. Cignoli, *Injective De Morgan and Kleene algebras*, *Proceedings of the American
  Mathematical Society* (1975), doi:10.1090/s0002-9939-1975-0357259-4.
* M. Gehrke, C. Walker, and E. Walker, *Some comments on interval valued fuzzy sets* (1996).
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order* (2002), 2nd ed.,
  Cambridge University Press, doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4, MR1902334.
* Shizhan Lu, *Interval-valued fuzzy soft $\beta$-covering approximation spaces*,
  arXiv:2404.07230 (2024) (source licensed under CC BY 4.0).

## Tags

interval truth lattice, De Morgan algebra, Kleene lattice, interval-valued fuzzy set,
many-valued logic
-/

public section

open Set unitInterval

namespace FuzzySet

/-! ### Interval Truth Carrier and Order Structure -/

/-- An **interval truth value** (element of the monotone-pair lattice $L^{[2]}$) over `L`,
consisting of endpoints `lower ≤ upper` ordered componentwise by the product truth order. -/
@[ext]
structure IntervalTruth (L : Type*) [LE L] where
  /-- Lower endpoint $x^-$ of the interval truth value. -/
  lower : L
  /-- Upper endpoint $x^+$ of the interval truth value. -/
  upper : L
  /-- Monotonicity constraint $x^- \le x^+$. -/
  lower_le_upper : lower ≤ upper

namespace IntervalTruth

/-- Underlying coordinate pair `(x.lower, x.upper)` of an interval truth value. -/
@[expose] def toProd {L : Type*} [LE L] (x : IntervalTruth L) : L × L := (x.lower, x.upper)

@[simp, grind =]
lemma toProd_apply {L : Type*} [LE L] (x : IntervalTruth L) :
    x.toProd = (x.lower, x.upper) := rfl

/-- Coordinate projection `toProd` is injective. -/
theorem toProd_injective {L : Type*} [LE L] :
    Function.Injective (toProd : IntervalTruth L → L × L) :=
  fun _ _ h ↦ IntervalTruth.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Decidable equality on `IntervalTruth L` lifted from `L`. -/
instance instDecidableEq {L : Type*} [LE L] [DecidableEq L] :
    DecidableEq (IntervalTruth L) :=
  toProd_injective.decidableEq

/-- Componentwise product (truth) order $x \le y \iff x^- \le y^- \wedge x^+ \le y^+$. -/
instance instLE {L : Type*} [LE L] : LE (IntervalTruth L) where
  le x y := x.lower ≤ y.lower ∧ x.upper ≤ y.upper

lemma le_def {L : Type*} [LE L] {x y : IntervalTruth L} :
    x ≤ y ↔ x.lower ≤ y.lower ∧ x.upper ≤ y.upper := Iff.rfl

@[simp, grind =]
lemma le_iff {L : Type*} [LE L] {x y : IntervalTruth L} :
    x ≤ y ↔ x.lower ≤ y.lower ∧ x.upper ≤ y.upper := Iff.rfl

/-- Decidable product order on `IntervalTruth L` lifted from `L`. -/
instance instDecidableLE {L : Type*} [LE L] [DecidableLE L] :
    DecidableLE (IntervalTruth L) :=
  fun _ _ ↦ decidable_of_iff' _ le_def

/-- Canonical bijection between `IntervalTruth L` (truth order) and `NonemptyInterval L`
(precision/inclusion order). -/
@[expose] def equivNonemptyInterval {L : Type*} [LE L] : IntervalTruth L ≃ NonemptyInterval L where
  toFun x := ⟨(x.lower, x.upper), x.lower_le_upper⟩
  invFun s := ⟨s.fst, s.snd, s.fst_le_snd⟩
  left_inv x := by ext <;> rfl
  right_inv s := by ext <;> rfl

@[simp, grind =]
lemma equivNonemptyInterval_apply_fst {L : Type*} [LE L] (x : IntervalTruth L) :
    (equivNonemptyInterval x).fst = x.lower := rfl

@[simp, grind =]
lemma equivNonemptyInterval_apply_snd {L : Type*} [LE L] (x : IntervalTruth L) :
    (equivNonemptyInterval x).snd = x.upper := rfl

@[simp, grind =]
lemma equivNonemptyInterval_symm_lower {L : Type*} [LE L] (s : NonemptyInterval L) :
    (equivNonemptyInterval.symm s).lower = s.fst := rfl

@[simp, grind =]
lemma equivNonemptyInterval_symm_upper {L : Type*} [LE L] (s : NonemptyInterval L) :
    (equivNonemptyInterval.symm s).upper = s.snd := rfl

/-- Contrasting order characterization: `NonemptyInterval L` orders intervals by set inclusion
`y.lower ≤ x.lower ∧ x.upper ≤ y.upper`, whereas `IntervalTruth L` uses `x.lower ≤ y.lower ∧
x.upper ≤ y.upper`. -/
theorem nonemptyInterval_le_iff {L : Type*} [LE L] (x y : IntervalTruth L) :
    equivNonemptyInterval x ≤ equivNonemptyInterval y ↔ y.lower ≤ x.lower ∧ x.upper ≤ y.upper :=
  NonemptyInterval.le_def

/-- Preorder on `IntervalTruth L` induced by the coordinatewise product order. -/
instance instPreorder {L : Type*} [Preorder L] : Preorder (IntervalTruth L) where
  le := (· ≤ ·)
  le_refl x := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

lemma lt_iff {L : Type*} [Preorder L] {x y : IntervalTruth L} :
    x < y ↔ (x.lower ≤ y.lower ∧ x.upper ≤ y.upper) ∧ ¬ (y.lower ≤ x.lower ∧ y.upper ≤ x.upper) :=
  lt_iff_le_not_ge

/-- Degenerate (exact) interval truth value `[a, a]`. -/
@[expose] def pure {L : Type*} [Preorder L] (a : L) : IntervalTruth L where
  lower := a
  upper := a
  lower_le_upper := le_rfl

@[simp, grind =]
lemma lower_pure {L : Type*} [Preorder L] (a : L) : (pure a).lower = a := rfl

@[simp, grind =]
lemma upper_pure {L : Type*} [Preorder L] (a : L) : (pure a).upper = a := rfl

/-- Diagonal embedding `pure` is injective. -/
theorem pure_injective {L : Type*} [Preorder L] :
    Function.Injective (pure : L → IntervalTruth L) :=
  fun _ _ h ↦ congrArg lower h

lemma pure_le_pure {L : Type*} [Preorder L] {a b : L} : pure a ≤ pure b ↔ a ≤ b := by
  simp only [le_iff, lower_pure, upper_pure, and_self]

/-- Diagonal embedding `a ↦ [a, a]` as an order embedding `L ↪o IntervalTruth L`. -/
@[expose] def pureOrderEmbedding {L : Type*} [Preorder L] : L ↪o IntervalTruth L where
  toFun := pure
  inj' := pure_injective
  map_rel_iff' := pure_le_pure

@[simp, grind =]
lemma pureOrderEmbedding_apply {L : Type*} [Preorder L] (a : L) :
    pureOrderEmbedding a = pure a := rfl

/-- Default inhabitant `[default, default]` when `L` is inhabited. -/
instance instInhabited {L : Type*} [Preorder L] [Inhabited L] :
    Inhabited (IntervalTruth L) :=
  ⟨pure default⟩

/-- Nonemptiness of `IntervalTruth L` inherited from `L`. -/
instance instNonempty {L : Type*} [Preorder L] [Nonempty L] : Nonempty (IntervalTruth L) :=
  Nonempty.map pure ‹_›

/-- Nontriviality of `IntervalTruth L` inherited from `L`. -/
instance instNontrivial {L : Type*} [Preorder L] [Nontrivial L] : Nontrivial (IntervalTruth L) :=
  pure_injective.nontrivial

/-- Partial order on `IntervalTruth L` under the product truth order. -/
instance instPartialOrder {L : Type*} [PartialOrder L] :
    PartialOrder (IntervalTruth L) where
  __ := instPreorder
  le_antisymm _ _ h₁ h₂ := IntervalTruth.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)

/-! ### Lattice and Complete Distributive Lattice Structure -/

/-- Coordinatewise join `[x.lower ⊔ y.lower, x.upper ⊔ y.upper]`. -/
instance instMax {L : Type*} [Lattice L] : Max (IntervalTruth L) where
  max x y := ⟨x.lower ⊔ y.lower, x.upper ⊔ y.upper, sup_le_sup x.lower_le_upper y.lower_le_upper⟩

/-- Coordinatewise meet `[x.lower ⊓ y.lower, x.upper ⊓ y.upper]`. -/
instance instMin {L : Type*} [Lattice L] : Min (IntervalTruth L) where
  min x y := ⟨x.lower ⊓ y.lower, x.upper ⊓ y.upper, inf_le_inf x.lower_le_upper y.lower_le_upper⟩

@[simp, grind =]
lemma lower_sup {L : Type*} [Lattice L] (x y : IntervalTruth L) :
    (x ⊔ y).lower = x.lower ⊔ y.lower := rfl

@[simp, grind =]
lemma upper_sup {L : Type*} [Lattice L] (x y : IntervalTruth L) :
    (x ⊔ y).upper = x.upper ⊔ y.upper := rfl

@[simp, grind =]
lemma lower_inf {L : Type*} [Lattice L] (x y : IntervalTruth L) :
    (x ⊓ y).lower = x.lower ⊓ y.lower := rfl

@[simp, grind =]
lemma upper_inf {L : Type*} [Lattice L] (x y : IntervalTruth L) :
    (x ⊓ y).upper = x.upper ⊓ y.upper := rfl

/-- Lattice structure on `IntervalTruth L` under coordinatewise meet and join. -/
instance instLattice {L : Type*} [Lattice L] : Lattice (IntervalTruth L) where
  __ := instPartialOrder
  sup := (· ⊔ ·)
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨sup_le h₁.1 h₂.1, sup_le h₁.2 h₂.2⟩
  inf := (· ⊓ ·)
  inf_le_left _ _ := ⟨inf_le_left, inf_le_left⟩
  inf_le_right _ _ := ⟨inf_le_right, inf_le_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨le_inf h₁.1 h₂.1, le_inf h₁.2 h₂.2⟩

/-- Distributive lattice structure on `IntervalTruth L` inherited from `L`. -/
instance instDistribLattice {L : Type*} [DistribLattice L] :
    DistribLattice (IntervalTruth L) where
  __ := instLattice
  le_sup_inf _ _ _ := ⟨le_sup_inf, le_sup_inf⟩

/-- Bottom element `[⊥, ⊥]` of `IntervalTruth L`. -/
instance instOrderBot {L : Type*} [Preorder L] [OrderBot L] :
    OrderBot (IntervalTruth L) where
  bot := pure ⊥
  bot_le _ := ⟨bot_le, bot_le⟩

@[simp, grind =]
lemma lower_bot {L : Type*} [Preorder L] [OrderBot L] : (⊥ : IntervalTruth L).lower = ⊥ := rfl

@[simp, grind =]
lemma upper_bot {L : Type*} [Preorder L] [OrderBot L] : (⊥ : IntervalTruth L).upper = ⊥ := rfl

/-- Top element `[⊤, ⊤]` of `IntervalTruth L`. -/
instance instOrderTop {L : Type*} [Preorder L] [OrderTop L] :
    OrderTop (IntervalTruth L) where
  top := pure ⊤
  le_top _ := ⟨le_top, le_top⟩

@[simp, grind =]
lemma lower_top {L : Type*} [Preorder L] [OrderTop L] : (⊤ : IntervalTruth L).lower = ⊤ := rfl

@[simp, grind =]
lemma upper_top {L : Type*} [Preorder L] [OrderTop L] : (⊤ : IntervalTruth L).upper = ⊤ := rfl

/-- Bounded order `[⊥, ⊥] ≤ x ≤ [⊤, ⊤]` on `IntervalTruth L`. -/
instance instBoundedOrder {L : Type*} [Preorder L] [BoundedOrder L] :
    BoundedOrder (IntervalTruth L) where
  __ := instOrderBot
  __ := instOrderTop

/-- Coordinatewise supremum `[sSup (lower '' S), sSup (upper '' S)]` of a set of intervals. -/
instance instSupSet {L : Type*} [CompleteLattice L] : SupSet (IntervalTruth L) where
  sSup S :=
    ⟨sSup (lower '' S), sSup (upper '' S), by
      rw [sSup_image, sSup_image]
      exact iSup₂_mono fun x _ ↦ x.lower_le_upper⟩

/-- Coordinatewise infimum `[sInf (lower '' S), sInf (upper '' S)]` of a set of intervals. -/
instance instInfSet {L : Type*} [CompleteLattice L] : InfSet (IntervalTruth L) where
  sInf S :=
    ⟨sInf (lower '' S), sInf (upper '' S), by
      rw [sInf_image, sInf_image]
      exact iInf₂_mono fun x _ ↦ x.lower_le_upper⟩

@[simp, grind =]
lemma lower_sSup {L : Type*} [CompleteLattice L] (S : Set (IntervalTruth L)) :
    (sSup S).lower = sSup (lower '' S) := rfl

@[simp, grind =]
lemma upper_sSup {L : Type*} [CompleteLattice L] (S : Set (IntervalTruth L)) :
    (sSup S).upper = sSup (upper '' S) := rfl

@[simp, grind =]
lemma lower_sInf {L : Type*} [CompleteLattice L] (S : Set (IntervalTruth L)) :
    (sInf S).lower = sInf (lower '' S) := rfl

@[simp, grind =]
lemma upper_sInf {L : Type*} [CompleteLattice L] (S : Set (IntervalTruth L)) :
    (sInf S).upper = sInf (upper '' S) := rfl

/-- Complete lattice structure on `IntervalTruth L` over a complete lattice `L`. -/
instance instCompleteLattice {L : Type*} [CompleteLattice L] :
    CompleteLattice (IntervalTruth L) where
  __ := instLattice
  __ := instBoundedOrder
  __ := instSupSet
  __ := instInfSet
  isLUB_sSup _ :=
    ⟨fun x hx ↦ ⟨le_sSup ⟨x, hx, rfl⟩, le_sSup ⟨x, hx, rfl⟩⟩,
      fun _ hy ↦
        ⟨sSup_le fun _ ⟨_, hx, hxl⟩ ↦ hxl ▸ (hy hx).1,
          sSup_le fun _ ⟨_, hx, hxu⟩ ↦ hxu ▸ (hy hx).2⟩⟩
  isGLB_sInf _ :=
    ⟨fun x hx ↦ ⟨sInf_le ⟨x, hx, rfl⟩, sInf_le ⟨x, hx, rfl⟩⟩,
      fun _ hy ↦
        ⟨le_sInf fun _ ⟨_, hx, hxl⟩ ↦ hxl ▸ (hy hx).1,
          le_sInf fun _ ⟨_, hx, hxu⟩ ↦ hxu ▸ (hy hx).2⟩⟩

@[simp, grind =]
lemma lower_iSup {L : Type*} [CompleteLattice L] {ι : Sort*} (f : ι → IntervalTruth L) :
    (⨆ i, f i).lower = ⨆ i, (f i).lower := by
  rw [iSup, lower_sSup, ← range_comp]
  rfl

@[simp, grind =]
lemma upper_iSup {L : Type*} [CompleteLattice L] {ι : Sort*} (f : ι → IntervalTruth L) :
    (⨆ i, f i).upper = ⨆ i, (f i).upper := by
  rw [iSup, upper_sSup, ← range_comp]
  rfl

@[simp, grind =]
lemma lower_iInf {L : Type*} [CompleteLattice L] {ι : Sort*} (f : ι → IntervalTruth L) :
    (⨅ i, f i).lower = ⨅ i, (f i).lower := by
  rw [iInf, lower_sInf, ← range_comp]
  rfl

@[simp, grind =]
lemma upper_iInf {L : Type*} [CompleteLattice L] {ι : Sort*} (f : ι → IntervalTruth L) :
    (⨅ i, f i).upper = ⨅ i, (f i).upper := by
  rw [iInf, upper_sInf, ← range_comp]
  rfl

/-- Frame infinite distributivity `a ⊓ sSup S = ⨆ b ∈ S, a ⊓ b` on `IntervalTruth L` over a
complete distributive lattice `L`. -/
theorem inf_sSup_eq {L : Type*} [CompleteDistribLattice L] (a : IntervalTruth L)
    (S : Set (IntervalTruth L)) :
    a ⊓ sSup S = ⨆ b ∈ S, a ⊓ b := by
  ext <;> simp [sSup_image, inf_iSup_eq]

/-- Coframe infinite distributivity `sInf S ⊔ a = ⨅ b ∈ S, b ⊔ a` on `IntervalTruth L` over a
complete distributive lattice `L`. -/
theorem sInf_sup_eq {L : Type*} [CompleteDistribLattice L] (S : Set (IntervalTruth L))
    (a : IntervalTruth L) :
    sInf S ⊔ a = ⨅ b ∈ S, b ⊔ a := by
  ext <;> simp [sInf_image, iInf_sup_eq]

/-! ### De Morgan Involutions and the Gehrke–Walker–Walker Criterion -/

/-- Endpoint-swapping reflection `[a, b] ↦ [N b, N a]` induced by an antitone map `N : L → L`. -/
@[expose] def complOfAnti {L : Type*} [Preorder L] (N : L → L) (hN : Antitone N)
    (x : IntervalTruth L) : IntervalTruth L where
  lower := N x.upper
  upper := N x.lower
  lower_le_upper := hN x.lower_le_upper

lemma complOfAnti_def {L : Type*} [Preorder L] (N : L → L) (hN : Antitone N)
    (x : IntervalTruth L) :
    complOfAnti N hN x = ⟨N x.upper, N x.lower, hN x.lower_le_upper⟩ := rfl

@[simp, grind =]
lemma lower_complOfAnti {L : Type*} [Preorder L] (N : L → L) (hN : Antitone N)
    (x : IntervalTruth L) : (complOfAnti N hN x).lower = N x.upper := rfl

@[simp, grind =]
lemma upper_complOfAnti {L : Type*} [Preorder L] (N : L → L) (hN : Antitone N)
    (x : IntervalTruth L) : (complOfAnti N hN x).upper = N x.lower := rfl

/-- `complOfAnti N hN` is involutive whenever `N` is involutive. -/
theorem complOfAnti_involutive {L : Type*} [Preorder L] {N : L → L} (hN : Antitone N)
    (hinv : Function.Involutive N) : Function.Involutive (complOfAnti N hN) :=
  fun x ↦ IntervalTruth.ext (hinv x.lower) (hinv x.upper)

/-- `complOfAnti N hN` is antitone with respect to the product truth order. -/
theorem complOfAnti_antitone {L : Type*} [Preorder L] {N : L → L} (hN : Antitone N) :
    Antitone (complOfAnti N hN) :=
  fun _ _ h ↦ ⟨hN h.2, hN h.1⟩

/-- Bundled `LatticeNegator` on `IntervalTruth L` lifted from a `LatticeNegator` on `L`. -/
@[expose] def complNegator {L : Type*} [Preorder L] [BoundedOrder L] (N : LatticeNegator L) :
    LatticeNegator (IntervalTruth L) where
  toFun := complOfAnti N N.antitone
  antitone' := complOfAnti_antitone N.antitone
  map_bot' := by ext <;> exact N.map_bot
  map_top' := by ext <;> exact N.map_top

@[simp, grind =]
lemma complNegator_apply {L : Type*} [Preorder L] [BoundedOrder L] (N : LatticeNegator L)
    (x : IntervalTruth L) : complNegator N x = complOfAnti N N.antitone x := rfl

/-- `complNegator N` is an involutive `LatticeNegator` whenever `N` is involutive. -/
theorem isInvolutive_complNegator {L : Type*} [Preorder L] [BoundedOrder L]
    {N : LatticeNegator L} (hN : N.IsInvolutive) : (complNegator N).IsInvolutive :=
  complOfAnti_involutive N.antitone hN

/-- Induced `InvolutionLattice` on `IntervalTruth L` from an `InvolutionLattice L`. -/
instance instInvolutionLattice {L : Type*} [InvolutionLattice L] :
    InvolutionLattice (IntervalTruth L) where
  __ := instLattice
  inv := complOfAnti InvolutionLattice.inv InvolutionLattice.antitone_inv
  inv_antitone _ _ h := complOfAnti_antitone InvolutionLattice.antitone_inv h
  inv_inv x := complOfAnti_involutive InvolutionLattice.antitone_inv
    InvolutionLattice.inv_involutive x

@[simp, grind =]
lemma lower_inv {L : Type*} [InvolutionLattice L] (x : IntervalTruth L) :
    (InvolutionLattice.inv x).lower = InvolutionLattice.inv x.upper := rfl

@[simp, grind =]
lemma upper_inv {L : Type*} [InvolutionLattice L] (x : IntervalTruth L) :
    (InvolutionLattice.inv x).upper = InvolutionLattice.inv x.lower := rfl

/-- Induced `BoundedInvolutionLattice` on `IntervalTruth L`. -/
instance instBoundedInvolutionLattice {L : Type*} [BoundedInvolutionLattice L] :
    BoundedInvolutionLattice (IntervalTruth L) where
  __ := instInvolutionLattice
  __ := instBoundedOrder

/-- Induced `DeMorganAlgebra` on `IntervalTruth L` over a De Morgan algebra `L`. -/
instance instDeMorganAlgebra {L : Type*} [InvolutionLattice.DeMorganAlgebra L] :
    InvolutionLattice.DeMorganAlgebra (IntervalTruth L) where
  __ := instBoundedInvolutionLattice
  __ := instDistribLattice

/-- **Gehrke–Walker–Walker Kleene regularity criterion for $L^{[2]}$**: over a bounded involution
lattice `L`, `IntervalTruth L` satisfies Kleene regularity `x ⊓ inv x ≤ y ⊔ inv y` if and only if
`a ⊔ inv a = ⊤` for every `a : L`. -/
theorem isKleeneRegular_iff {L : Type*} [BoundedInvolutionLattice L] :
    InvolutionLattice.IsKleeneRegular (IntervalTruth L) ↔
      ∀ a : L, a ⊔ InvolutionLattice.inv a = ⊤ := by
  rw [InvolutionLattice.isKleeneRegular_iff]
  constructor
  · intro h a
    have htop := (le_iff.mp (h ⟨⊥, ⊤, bot_le⟩ (pure a))).2
    simp only [upper_inf, upper_sup, upper_inv, upper_pure, InvolutionLattice.inv_bot, inf_idem,
      top_le_iff] at htop
    exact htop
  · intro h x y
    have hbot : ∀ a : L, a ⊓ InvolutionLattice.inv a = ⊥ := fun a ↦
      (InvolutionLattice.sup_inv_eq_top_iff_inf_inv_eq_bot (a := a)).mp (h a)
    rw [le_iff]
    refine ⟨?_, ?_⟩
    · calc
        x.lower ⊓ InvolutionLattice.inv x.upper
          ≤ x.upper ⊓ InvolutionLattice.inv x.upper :=
            inf_le_inf_right _ x.lower_le_upper
        _ = ⊥ := hbot x.upper
        _ ≤ y.lower ⊔ InvolutionLattice.inv y.upper := bot_le
    · calc
        x.upper ⊓ InvolutionLattice.inv x.lower
          ≤ ⊤ := le_top
        _ = y.lower ⊔ InvolutionLattice.inv y.lower := (h y.lower).symm
        _ ≤ y.upper ⊔ InvolutionLattice.inv y.lower :=
            sup_le_sup_right y.lower_le_upper _

/-- Over any `BooleanAlgebra A`, `IntervalTruth A` is a `KleeneLattice`. -/
@[expose, instance_reducible]
def kleeneLatticeOfBoolean {A : Type*} [BooleanAlgebra A] :
    KleeneLattice (IntervalTruth A) where
  __ := instDeMorganAlgebra
  kleene_cond x y :=
    (InvolutionLattice.isKleeneRegular_iff (IntervalTruth A)).mp
      (isKleeneRegular_iff.mpr fun a ↦ by
        rw [BooleanAlgebra.inv_eq_compl]
        exact sup_compl_eq_top)
      x y

/-- `IntervalTruth Bool` (the three-element Kleene chain) satisfies Kleene regularity. -/
theorem isKleeneRegular_bool : InvolutionLattice.IsKleeneRegular (IntervalTruth Bool) :=
  isKleeneRegular_iff.mpr fun b ↦ by cases b <;> rfl

end IntervalTruth

/-! ### Unit-Interval Truth Lattice and Sharpness -/

/-- Closed subintervals `[a, b]` of the real unit interval `unitInterval = Set.Icc (0 : ℝ) 1`
ordered by the componentwise product truth order. -/
abbrev UnitIntervalTruth : Type := IntervalTruth unitInterval

namespace IntervalTruth

/-- Standard interval-valued fuzzy negation `[a, b] ↦ [1 - b, 1 - a]` on `UnitIntervalTruth`. -/
@[expose] noncomputable def unitCompl (x : UnitIntervalTruth) : UnitIntervalTruth :=
  complOfAnti symm strictAnti_symm.antitone x

lemma unitCompl_def (x : UnitIntervalTruth) :
    unitCompl x = ⟨σ x.upper, σ x.lower, symm_le_symm.mpr x.lower_le_upper⟩ := rfl

@[simp, grind =]
lemma lower_unitCompl (x : UnitIntervalTruth) : (unitCompl x).lower = σ x.upper := rfl

@[simp, grind =]
lemma upper_unitCompl (x : UnitIntervalTruth) : (unitCompl x).upper = σ x.lower := rfl

@[simp, grind =]
lemma coe_lower_unitCompl (x : UnitIntervalTruth) :
    ((unitCompl x).lower : ℝ) = 1 - (x.upper : ℝ) := rfl

@[simp, grind =]
lemma coe_upper_unitCompl (x : UnitIntervalTruth) :
    ((unitCompl x).upper : ℝ) = 1 - (x.lower : ℝ) := rfl

/-- Bundled involutive `LatticeNegator` on `UnitIntervalTruth` for `unitCompl`. -/
@[expose] noncomputable def unitComplNegator : LatticeNegator UnitIntervalTruth :=
  complNegator FuzzyNegation.standard.toLatticeNegator

@[simp, grind =]
lemma unitComplNegator_apply (x : UnitIntervalTruth) :
    unitComplNegator x = unitCompl x := rfl

/-- `unitComplNegator` is an involutive `LatticeNegator`. -/
theorem isInvolutive_unitComplNegator : unitComplNegator.IsInvolutive :=
  isInvolutive_complNegator isInvolutive_standard_toLatticeNegator

/-- `InvolutionLattice` structure on `UnitIntervalTruth` given by `unitCompl`. -/
noncomputable instance instUnitIntervalInvolution :
    InvolutionLattice UnitIntervalTruth where
  __ := instLattice
  inv := unitCompl
  inv_antitone _ _ h := complOfAnti_antitone strictAnti_symm.antitone h
  inv_inv x := complOfAnti_involutive strictAnti_symm.antitone symm_involutive x

/-- `BoundedInvolutionLattice` structure on `UnitIntervalTruth`. -/
noncomputable instance instUnitIntervalBoundedInvolution :
    BoundedInvolutionLattice UnitIntervalTruth where
  __ := instUnitIntervalInvolution
  __ := instBoundedOrder

/-- Standard `DeMorganAlgebra` structure on `UnitIntervalTruth`. -/
noncomputable instance instUnitIntervalDeMorganAlgebra :
    InvolutionLattice.DeMorganAlgebra UnitIntervalTruth where
  __ := instUnitIntervalBoundedInvolution
  __ := instDistribLattice

@[simp, grind =]
lemma inv_eq_unitCompl (x : UnitIntervalTruth) : InvolutionLattice.inv x = unitCompl x := rfl

/-- Double negation law for standard complementation on `UnitIntervalTruth`. -/
@[simp, grind =]
theorem unitCompl_unitCompl (x : UnitIntervalTruth) : unitCompl (unitCompl x) = x :=
  complOfAnti_involutive strictAnti_symm.antitone symm_involutive x

/-- Order-reversing characterization of `unitCompl` on `UnitIntervalTruth`. -/
theorem unitCompl_le_unitCompl {x y : UnitIntervalTruth} :
    unitCompl x ≤ unitCompl y ↔ y ≤ x :=
  InvolutionLattice.inv_le_inv_iff (L := UnitIntervalTruth)

/-- De Morgan meet law for `unitCompl` on `UnitIntervalTruth`. -/
@[simp, grind =]
theorem unitCompl_inf (x y : UnitIntervalTruth) :
    unitCompl (x ⊓ y) = unitCompl x ⊔ unitCompl y :=
  InvolutionLattice.inv_inf (L := UnitIntervalTruth) x y

/-- De Morgan join law for `unitCompl` on `UnitIntervalTruth`. -/
@[simp, grind =]
theorem unitCompl_sup (x y : UnitIntervalTruth) :
    unitCompl (x ⊔ y) = unitCompl x ⊓ unitCompl y :=
  InvolutionLattice.inv_sup (L := UnitIntervalTruth) x y

/-- `unitCompl` sends `⊥` to `⊤`. -/
@[simp, grind =]
theorem unitCompl_bot : unitCompl ⊥ = (⊤ : UnitIntervalTruth) :=
  InvolutionLattice.inv_bot (L := UnitIntervalTruth)

/-- `unitCompl` sends `⊤` to `⊥`. -/
@[simp, grind =]
theorem unitCompl_top : unitCompl ⊤ = (⊥ : UnitIntervalTruth) :=
  InvolutionLattice.inv_top (L := UnitIntervalTruth)

/-- Complete De Morgan law on `UnitIntervalTruth` for arbitrary set suprema. -/
theorem unitCompl_sSup (S : Set UnitIntervalTruth) :
    unitCompl (sSup S) = sInf (unitCompl '' S) :=
  isInvolutive_unitComplNegator.map_sSup S

/-- Complete De Morgan law on `UnitIntervalTruth` for arbitrary set infima. -/
theorem unitCompl_sInf (S : Set UnitIntervalTruth) :
    unitCompl (sInf S) = sSup (unitCompl '' S) :=
  isInvolutive_unitComplNegator.map_sInf S

/-- Complete De Morgan law on `UnitIntervalTruth` for arbitrary indexed suprema. -/
theorem unitCompl_iSup {ι : Sort*} (f : ι → UnitIntervalTruth) :
    unitCompl (⨆ i, f i) = ⨅ i, unitCompl (f i) :=
  isInvolutive_unitComplNegator.map_iSup f

/-- Complete De Morgan law on `UnitIntervalTruth` for arbitrary indexed infima. -/
theorem unitCompl_iInf {ι : Sort*} (f : ι → UnitIntervalTruth) :
    unitCompl (⨅ i, f i) = ⨆ i, unitCompl (f i) :=
  isInvolutive_unitComplNegator.map_iInf f

/-- Reflection `[a, b] ↦ [1 - b, 1 - a]` on general bounded closed real intervals
`IntervalTruth ℝ`. -/
@[expose] noncomputable def realUnitCompl (x : IntervalTruth ℝ) : IntervalTruth ℝ :=
  complOfAnti (fun t : ℝ ↦ 1 - t) (fun _ _ h ↦ sub_le_sub_left h 1) x

lemma realUnitCompl_def (x : IntervalTruth ℝ) :
    realUnitCompl x = ⟨1 - x.upper, 1 - x.lower, sub_le_sub_left x.lower_le_upper 1⟩ := rfl

@[simp, grind =]
lemma lower_realUnitCompl (x : IntervalTruth ℝ) : (realUnitCompl x).lower = 1 - x.upper := rfl

@[simp, grind =]
lemma upper_realUnitCompl (x : IntervalTruth ℝ) : (realUnitCompl x).upper = 1 - x.lower := rfl

/-- Double reflection law on bounded closed real intervals `IntervalTruth ℝ`. -/
@[simp, grind =]
theorem realUnitCompl_realUnitCompl (x : IntervalTruth ℝ) :
    realUnitCompl (realUnitCompl x) = x := by
  ext <;> simp only [lower_realUnitCompl, upper_realUnitCompl] <;> ring

/-- De Morgan meet law on bounded closed real intervals `IntervalTruth ℝ`. -/
@[simp, grind =]
theorem realUnitCompl_inf (x y : IntervalTruth ℝ) :
    realUnitCompl (x ⊓ y) = realUnitCompl x ⊔ realUnitCompl y := by
  have hanti : Antitone (fun t : ℝ ↦ 1 - t) := fun _ _ h ↦ sub_le_sub_left h 1
  ext
  · exact hanti.map_inf x.upper y.upper
  · exact hanti.map_inf x.lower y.lower

/-- De Morgan join law on bounded closed real intervals `IntervalTruth ℝ`. -/
@[simp, grind =]
theorem realUnitCompl_sup (x y : IntervalTruth ℝ) :
    realUnitCompl (x ⊔ y) = realUnitCompl x ⊓ realUnitCompl y := by
  have hanti : Antitone (fun t : ℝ ↦ 1 - t) := fun _ _ h ↦ sub_le_sub_left h 1
  ext
  · exact hanti.map_sup x.upper y.upper
  · exact hanti.map_sup x.lower y.lower

/-- `UnitIntervalTruth` is a De Morgan algebra that does **not** satisfy Kleene regularity,
since `[0, 1]` and `[1/2, 1/2]` are incomparable fixed points of `unitCompl`. -/
theorem not_isKleeneRegular_unitIntervalTruth :
    ¬ InvolutionLattice.IsKleeneRegular UnitIntervalTruth := by
  rw [InvolutionLattice.isKleeneRegular_iff]
  push Not
  let x : UnitIntervalTruth := ⟨0, 1, zero_le_one⟩
  let half : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  let y : UnitIntervalTruth := pure half
  refine ⟨x, y, fun h ↦ ?_⟩
  have hup := h.2
  have hx : (x ⊓ InvolutionLattice.inv x).upper = 1 := by
    ext
    simp only [upper_inf, inv_eq_unitCompl, upper_unitCompl]
    change min (1 : ℝ) (1 - 0) = 1
    norm_num
  have hy : (y ⊔ InvolutionLattice.inv y).upper = half := by
    ext
    change max ((1 : ℝ) / 2) (1 - (1 : ℝ) / 2) = 1 / 2
    norm_num
  rw [hx, hy] at hup
  have hval : (1 : ℝ) ≤ 1 / 2 := Subtype.coe_le_coe.mp hup
  norm_num at hval

/-- Whenever a preorder `L` admits a strict 3-element chain `a < b < c`, `IntervalTruth L`
contains incomparable elements `[a, c]` and `[b, b]`. -/
theorem exists_incomparable_of_lt_lt {L : Type*} [Preorder L] {a b c : L}
    (hab : a < b) (hbc : b < c) :
    ∃ x y : IntervalTruth L, ¬ x ≤ y ∧ ¬ y ≤ x :=
  ⟨⟨a, c, (hab.trans hbc).le⟩, pure b, fun h ↦ not_le_of_gt hbc h.2,
    fun h ↦ not_le_of_gt hab h.1⟩

/-- `UnitIntervalTruth` is not linearly ordered under the product truth order. -/
theorem exists_incomparable_unitIntervalTruth :
    ∃ x y : UnitIntervalTruth, ¬ x ≤ y ∧ ¬ y ≤ x :=
  exists_incomparable_of_lt_lt (a := (0 : I)) (b := ⟨1 / 2, by norm_num, by norm_num⟩)
    (c := (1 : I)) (by rw [← Subtype.coe_lt_coe]; norm_num)
    (by rw [← Subtype.coe_lt_coe]; norm_num)

/-- In `UnitIntervalTruth`, the upper set `{z | β ≤ z}` is not join-prime in general: there exist
`β, x, y` with `¬ β ≤ x`, `¬ β ≤ y`, and `β ≤ x ⊔ y`. -/
theorem exists_le_sup_not_le_unitIntervalTruth :
    ∃ β x y : UnitIntervalTruth, ¬ β ≤ x ∧ ¬ β ≤ y ∧ β ≤ x ⊔ y := by
  let β : UnitIntervalTruth :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨3 / 5, by norm_num, by norm_num⟩, by
      rw [← Subtype.coe_le_coe]; norm_num⟩
  let x : UnitIntervalTruth :=
    ⟨⟨3 / 10, by norm_num, by norm_num⟩, ⟨3 / 5, by norm_num, by norm_num⟩, by
      rw [← Subtype.coe_le_coe]; norm_num⟩
  let y : UnitIntervalTruth :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨11 / 20, by norm_num, by norm_num⟩, by
      rw [← Subtype.coe_le_coe]; norm_num⟩
  refine ⟨β, x, y, ?_, ?_, ⟨le_sup_right, le_sup_left⟩⟩
  · intro h
    have h1 : ((1 : ℝ) / 2) ≤ 3 / 10 := Subtype.coe_le_coe.mp h.1
    norm_num at h1
  · intro h
    have h2 : ((3 : ℝ) / 5) ≤ 11 / 20 := Subtype.coe_le_coe.mp h.2
    norm_num at h2

end IntervalTruth

/-! ### Interval-Valued Fuzzy Sets -/

/-- An **interval-valued fuzzy set** on a universe `X`, represented as an `LFuzzySet` valued in
`UnitIntervalTruth`. -/
abbrev IntervalValuedFuzzySet (X : Type*) : Type _ :=
  LFuzzySet UnitIntervalTruth X

namespace LFuzzySet

/-- Pointwise standard complement `F^c(x) = [1 - F(x)^+, 1 - F(x)^-]` of an interval-valued
fuzzy set `F`. -/
@[expose] noncomputable def ivCompl {X : Type*} (F : IntervalValuedFuzzySet X) :
    IntervalValuedFuzzySet X :=
  compNeg IntervalTruth.unitCompl F

lemma ivCompl_def {X : Type*} (F : IntervalValuedFuzzySet X) :
    ivCompl F = compNeg IntervalTruth.unitCompl F := rfl

@[simp, grind =]
lemma ivCompl_apply {X : Type*} (F : IntervalValuedFuzzySet X) (x : X) :
    ivCompl F x = IntervalTruth.unitCompl (F x) := rfl

/-- Double complementation law for interval-valued fuzzy sets. -/
@[simp, grind =]
theorem ivCompl_ivCompl {X : Type*} (F : IntervalValuedFuzzySet X) :
    ivCompl (ivCompl F) = F :=
  LFuzzySet.ext <| funext fun x ↦ IntervalTruth.unitCompl_unitCompl (F x)

/-- De Morgan intersection law for interval-valued fuzzy sets. -/
@[simp, grind =]
theorem ivCompl_inf {X : Type*} (F G : IntervalValuedFuzzySet X) :
    ivCompl (F ⊓ G) = ivCompl F ⊔ ivCompl G :=
  LFuzzySet.ext <| funext fun x ↦ IntervalTruth.unitCompl_inf (F x) (G x)

/-- De Morgan union law for interval-valued fuzzy sets. -/
@[simp, grind =]
theorem ivCompl_sup {X : Type*} (F G : IntervalValuedFuzzySet X) :
    ivCompl (F ⊔ G) = ivCompl F ⊓ ivCompl G :=
  LFuzzySet.ext <| funext fun x ↦ IntervalTruth.unitCompl_sup (F x) (G x)

/-- Complementation sends the empty interval-valued fuzzy set `⊥` to `⊤`. -/
@[simp, grind =]
theorem ivCompl_bot {X : Type*} : ivCompl (⊥ : IntervalValuedFuzzySet X) = ⊤ :=
  LFuzzySet.ext <| funext fun _ ↦ IntervalTruth.unitCompl_bot

/-- Complementation sends the full interval-valued fuzzy set `⊤` to `⊥`. -/
@[simp, grind =]
theorem ivCompl_top {X : Type*} : ivCompl (⊤ : IntervalValuedFuzzySet X) = ⊥ :=
  LFuzzySet.ext <| funext fun _ ↦ IntervalTruth.unitCompl_top

/-- Complete De Morgan law on interval-valued fuzzy sets for indexed unions. -/
theorem ivCompl_iSup {X : Type*} {ι : Sort*} (F : ι → IntervalValuedFuzzySet X) :
    ivCompl (⨆ i, F i) = ⨅ i, ivCompl (F i) := by
  apply LFuzzySet.ext
  funext x
  change IntervalTruth.unitCompl ((⨆ i, F i) x) = (⨅ i, ivCompl (F i)) x
  rw [iSup_apply, iInf_apply, IntervalTruth.unitCompl_iSup]
  rfl

/-- Complete De Morgan law on interval-valued fuzzy sets for indexed intersections. -/
theorem ivCompl_iInf {X : Type*} {ι : Sort*} (F : ι → IntervalValuedFuzzySet X) :
    ivCompl (⨅ i, F i) = ⨆ i, ivCompl (F i) := by
  apply LFuzzySet.ext
  funext x
  change IntervalTruth.unitCompl ((⨅ i, F i) x) = (⨆ i, ivCompl (F i)) x
  rw [iInf_apply, iSup_apply, IntervalTruth.unitCompl_iInf]
  rfl

end LFuzzySet

end FuzzySet
