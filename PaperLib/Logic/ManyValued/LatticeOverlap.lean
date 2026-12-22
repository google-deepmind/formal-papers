module

public import PaperLib.Logic.ManyValued.Aggregation
public import PaperLib.Logic.ManyValued.FuzzySet
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Lattice Negators, Overlap Maps, Grouping Maps, and Complete-Lattice Fuzzy Operations

This module develops order-theoretic fuzzy connectives over complete lattices and bounded posets:

1. **Lattice negators and $L$-fuzzy set operations** (`IsLatticeNegator`, `IsInvolutiveNegator`,
   `LatticeNegator`, `FuzzySet.LFuzzySet.{const,core,IsNormal,characteristic,compNeg,map₂}`):
   order-reversing boundary-swapping maps, involutive negators preserving arbitrary suprema and
   infima, bridge from `FuzzyNegation` on `[0, 1]`, and pointwise operations on $L$-fuzzy sets.
2. **Overlap and grouping maps on complete lattices** (`IsOverlapMap`, `OverlapMap`,
   `IsGroupingMap`, `GroupingMap`, `IsDualOverlapGrouping`): commutative, divisor-free, monotone,
   semicontinuous binary operations over complete lattices, neutral-element/deflation/inflation/EP
   properties, order-dual correspondence `GroupingMap.toOverlapMapDual`, and De Morgan duality.
3. **Canonical concrete instances and separating witnesses**: induced overlap and grouping maps
   from continuous triangular norms/conorms without nontrivial zero/$1$-divisors, frame meet
   `OverlapMap.ofFramePrimeBot`, coframe join `GroupingMap.ofCoframeCoprimeTop`, Boolean
   instances, and counterexamples showing sharpness of the prime/co-prime assumptions.

## Main declarations

- `IsLatticeNegator`, `IsInvolutiveNegator`, `LatticeNegator`, `FuzzyNegation.toLatticeNegator`
- `FuzzySet.LFuzzySet.const`, `FuzzySet.LFuzzySet.core`, `FuzzySet.LFuzzySet.IsNormal`,
  `FuzzySet.LFuzzySet.characteristic`, `FuzzySet.LFuzzySet.compNeg`, `FuzzySet.LFuzzySet.map₂`
- `IsOverlapMap`, `OverlapMap`, `OverlapMap.HasNeutralOne`, `OverlapMap.IsDeflation`,
  `OverlapMap.IsInflation`, `OverlapMap.IsEP`
- `IsGroupingMap`, `GroupingMap`, `GroupingMap.HasNeutralZero`, `GroupingMap.IsDeflation`,
  `GroupingMap.IsInflation`, `GroupingMap.IsEP`, `GroupingMap.toOverlapMapDual`
- `IsDualOverlapGrouping`, `OverlapMap.dualGrouping`, `GroupingMap.dualOverlap`
- `TNorm.toOverlapMap`, `SNorm.toGroupingMap`, `OverlapMap.ofFramePrimeBot`,
  `GroupingMap.ofCoframeCoprimeTop`

## References

* Abha Tripathi, S. P. Tiwari, and Sutapa Mahato (2023), F-transforms determined by overlap and
  grouping maps over a complete lattice, arXiv:2301.12894 (CC-BY-4.0 originating paper whose
  terminology, notation, and preliminary packaging are directly adapted; completely omitted from
  both modules and annotations)
-/

@[expose] public section

section LatticeNegators

/-- A map `N : L → L` on a bounded preorder is a **lattice negator** if it is antitone and swaps
`⊥` and `⊤`. -/
def IsLatticeNegator {L : Type*} [Preorder L] [BoundedOrder L] (N : L → L) : Prop :=
  Antitone N ∧ N ⊥ = ⊤ ∧ N ⊤ = ⊥

/-- Definitional unfolding of `IsLatticeNegator`. -/
@[simp, grind =]
lemma isLatticeNegator_iff {L : Type*} [Preorder L] [BoundedOrder L] {N : L → L} :
    IsLatticeNegator N ↔ Antitone N ∧ N ⊥ = ⊤ ∧ N ⊤ = ⊥ := Iff.rfl

/-- A lattice negator `N : L → L` is **involutive** (or **strong**) if `N (N u) = u` for all
`u : L`. -/
def IsInvolutiveNegator {L : Type*} [Preorder L] [BoundedOrder L] (N : L → L) : Prop :=
  IsLatticeNegator N ∧ Function.Involutive N

/-- Definitional unfolding of `IsInvolutiveNegator`. -/
@[simp, grind =]
lemma isInvolutiveNegator_iff {L : Type*} [Preorder L] [BoundedOrder L] {N : L → L} :
    IsInvolutiveNegator N ↔ IsLatticeNegator N ∧ Function.Involutive N := Iff.rfl

/-- Bundled structure of a lattice negator on a bounded preorder `L`. -/
structure LatticeNegator (L : Type*) [Preorder L] [BoundedOrder L] where
  /-- Underlying order-reversing function `L → L`. -/
  toFun : L → L
  /-- Antitonicity: `u ≤ v → toFun v ≤ toFun u`. -/
  antitone' : Antitone toFun
  /-- Bottom element maps to top: `toFun ⊥ = ⊤`. -/
  map_bot' : toFun ⊥ = ⊤
  /-- Top element maps to bottom: `toFun ⊤ = ⊥`. -/
  map_top' : toFun ⊤ = ⊥

namespace LatticeNegator

section Preorder

variable {L : Type*} [Preorder L] [BoundedOrder L]

/-- Coercion of a `LatticeNegator L` to `L → L`. -/
instance instFunLike : FunLike (LatticeNegator L) L L where
  coe := toFun
  coe_injective N₁ N₂ h := by cases N₁; cases N₂; congr

/-- The raw `LatticeNegator.toFun` agrees with function coercion. -/
@[simp, grind =]
lemma toFun_eq_coe (N : LatticeNegator L) : N.toFun = ⇑N := rfl

/-- Two lattice negators are equal iff they agree pointwise. -/
@[ext]
lemma ext {N₁ N₂ : LatticeNegator L} (h : ∀ u, N₁ u = N₂ u) : N₁ = N₂ := DFunLike.ext N₁ N₂ h

/-- Every `LatticeNegator` is antitone. -/
lemma antitone (N : LatticeNegator L) : Antitone N := N.antitone'

/-- Every `LatticeNegator` maps `⊥` to `⊤`. -/
@[simp, grind =]
lemma map_bot (N : LatticeNegator L) : N ⊥ = ⊤ := N.map_bot'

/-- Every `LatticeNegator` maps `⊤` to `⊥`. -/
@[simp, grind =]
lemma map_top (N : LatticeNegator L) : N ⊤ = ⊥ := N.map_top'

/-- Every bundled `LatticeNegator` satisfies `IsLatticeNegator`. -/
lemma isLatticeNegator (N : LatticeNegator L) : IsLatticeNegator N :=
  ⟨N.antitone, N.map_bot, N.map_top⟩

/-- Construct a bundled `LatticeNegator` from a function satisfying `IsLatticeNegator`. -/
def ofIsLatticeNegator (f : L → L) (hf : IsLatticeNegator f) : LatticeNegator L where
  toFun := f
  antitone' := hf.1
  map_bot' := hf.2.1
  map_top' := hf.2.2

/-- Pointwise evaluation of `LatticeNegator.ofIsLatticeNegator`. -/
@[simp, grind =]
lemma ofIsLatticeNegator_apply (f : L → L) (hf : IsLatticeNegator f) (u : L) :
    ofIsLatticeNegator f hf u = f u := rfl

/-- A bundled lattice negator is **involutive** if `N (N u) = u` for all `u : L`. -/
def IsInvolutive (N : LatticeNegator L) : Prop := Function.Involutive N

/-- Definitional unfolding of `LatticeNegator.IsInvolutive`. -/
@[simp, grind =]
lemma isInvolutive_iff {N : LatticeNegator L} : N.IsInvolutive ↔ ∀ u, N (N u) = u := Iff.rfl

/-- An involutive `LatticeNegator` is bijective. -/
lemma IsInvolutive.bijective {N : LatticeNegator L} (hN : N.IsInvolutive) :
    Function.Bijective N := Function.Involutive.bijective hN

/-- An involutive `LatticeNegator` is injective. -/
lemma IsInvolutive.injective {N : LatticeNegator L} (hN : N.IsInvolutive) :
    Function.Injective N := Function.Involutive.injective hN

/-- For an involutive lattice negator `N`, `N u = N v ↔ u = v`. -/
lemma IsInvolutive.eq_iff {N : LatticeNegator L} (hN : N.IsInvolutive) {u v : L} :
    N u = N v ↔ u = v := hN.injective.eq_iff

/-- Applying an involutive lattice negator twice cancels. -/
lemma IsInvolutive.involutive_apply {N : LatticeNegator L} (hN : N.IsInvolutive) (u : L) :
    N (N u) = u := hN u

/-- For an involutive lattice negator `N`, `N u = ⊥ ↔ u = ⊤`. -/
lemma IsInvolutive.eq_bot_iff {N : LatticeNegator L} (hN : N.IsInvolutive) {u : L} :
    N u = ⊥ ↔ u = ⊤ :=
  ⟨fun h ↦ by simpa [hN u] using congrArg N h, fun h ↦ by rw [h, N.map_top]⟩

/-- For an involutive lattice negator `N`, `N u = ⊤ ↔ u = ⊥`. -/
lemma IsInvolutive.eq_top_iff {N : LatticeNegator L} (hN : N.IsInvolutive) {u : L} :
    N u = ⊤ ↔ u = ⊥ :=
  ⟨fun h ↦ by simpa [hN u] using congrArg N h, fun h ↦ by rw [h, N.map_bot]⟩

end Preorder

section PartialOrder

variable {L : Type*} [PartialOrder L] [BoundedOrder L]

/-- Pointwise dominance partial order on bundled lattice negators. -/
instance instPartialOrder : PartialOrder (LatticeNegator L) where
  le N₁ N₂ := ∀ u, N₁ u ≤ N₂ u
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ u := (h₁₂ u).trans (h₂₃ u)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun u ↦ le_antisymm (h₁₂ u) (h₂₁ u)

/-- Pointwise partial order characterization on `LatticeNegator L`. -/
lemma le_def {N₁ N₂ : LatticeNegator L} : N₁ ≤ N₂ ↔ ∀ u, N₁ u ≤ N₂ u := Iff.rfl

/-- An involutive lattice negator reflects order: `N u ≤ N v ↔ v ≤ u`. -/
lemma IsInvolutive.le_iff {N : LatticeNegator L} (hN : N.IsInvolutive) {u v : L} :
    N u ≤ N v ↔ v ≤ u :=
  ⟨fun h ↦ by simpa [hN u, hN v] using N.antitone h, fun h ↦ N.antitone h⟩

/-- An involutive lattice negator on a partial order is strictly antitone. -/
lemma IsInvolutive.strictAnti {N : LatticeNegator L} (hN : N.IsInvolutive) : StrictAnti N :=
  N.antitone.strictAnti_of_injective hN.injective

/-- Order equivalence `L ≃o Lᵒᵈ` induced by an involutive lattice negator. -/
def IsInvolutive.orderIsoDual {N : LatticeNegator L} (hN : N.IsInvolutive) : L ≃o Lᵒᵈ where
  toFun u := OrderDual.toDual (N u)
  invFun u := N (OrderDual.ofDual u)
  left_inv u := hN u
  right_inv u := congrArg OrderDual.toDual (hN (OrderDual.ofDual u))
  map_rel_iff' := hN.le_iff

/-- Dual negator `Nᵒᵈ` on `Lᵒᵈ` induced by `N` on `L`. -/
def dual (N : LatticeNegator L) : LatticeNegator Lᵒᵈ where
  toFun u := OrderDual.toDual (N (OrderDual.ofDual u))
  antitone' _ _ h := N.antitone h
  map_bot' := congrArg OrderDual.toDual N.map_top
  map_top' := congrArg OrderDual.toDual N.map_bot

/-- Pointwise evaluation of `LatticeNegator.dual`. -/
@[simp, grind =]
lemma dual_apply {N : LatticeNegator L} (u : Lᵒᵈ) :
    N.dual u = OrderDual.toDual (N (OrderDual.ofDual u)) := rfl

end PartialOrder

section CompleteLattice

variable {L : Type*} [CompleteLattice L]

/-- An involutive lattice negator sends arbitrary suprema to infima:
`N (sSup S) = sInf (N '' S)`. -/
theorem IsInvolutive.map_sSup {N : LatticeNegator L} (hN : N.IsInvolutive) (S : Set L) :
    N (sSup S) = sInf (N '' S) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨u, hu, rfl⟩; exact N.antitone (le_sSup hu)
  · rw [← hN.le_iff, hN _]
    refine sSup_le fun u hu ↦ hN.le_iff.mp ?_
    rw [hN (sInf _)]; exact sInf_le (Set.mem_image_of_mem N hu)

/-- An involutive lattice negator sends arbitrary infima to suprema:
`N (sInf S) = sSup (N '' S)`. -/
theorem IsInvolutive.map_sInf {N : LatticeNegator L} (hN : N.IsInvolutive) (S : Set L) :
    N (sInf S) = sSup (N '' S) := by
  refine le_antisymm ?_ (sSup_le ?_)
  · rw [← hN.le_iff, hN _]
    refine le_sInf fun u hu ↦ hN.le_iff.mp ?_
    rw [hN (sSup _)]; exact le_sSup (Set.mem_image_of_mem N hu)
  · rintro _ ⟨u, hu, rfl⟩; exact N.antitone (sInf_le hu)

/-- An involutive lattice negator sends indexed suprema to indexed infima:
`N (⨆ i, f i) = ⨅ i, N (f i)`. -/
theorem IsInvolutive.map_iSup {N : LatticeNegator L} (hN : N.IsInvolutive) {ι : Sort*}
    (f : ι → L) : N (⨆ i, f i) = ⨅ i, N (f i) := by
  simp only [iSup, iInf, hN.map_sSup, ← Set.range_comp]; rfl

/-- An involutive lattice negator sends indexed infima to indexed suprema:
`N (⨅ i, f i) = ⨆ i, N (f i)`. -/
theorem IsInvolutive.map_iInf {N : LatticeNegator L} (hN : N.IsInvolutive) {ι : Sort*}
    (f : ι → L) : N (⨅ i, f i) = ⨆ i, N (f i) := by
  simp only [iInf, iSup, hN.map_sInf, ← Set.range_comp]; rfl

/-- An involutive lattice negator sends binary joins to meets: `N (u ⊔ v) = N u ⊓ N v`. -/
theorem IsInvolutive.map_sup {N : LatticeNegator L} (hN : N.IsInvolutive) (u v : L) :
    N (u ⊔ v) = N u ⊓ N v := by
  simpa [Set.image_pair] using hN.map_sSup {u, v}

/-- An involutive lattice negator sends binary meets to joins: `N (u ⊓ v) = N u ⊔ N v`. -/
theorem IsInvolutive.map_inf {N : LatticeNegator L} (hN : N.IsInvolutive) (u v : L) :
    N (u ⊓ v) = N u ⊔ N v := by
  simpa [Set.image_pair] using hN.map_sInf {u, v}

end CompleteLattice

/-- Boolean complement `Not` on `Bool` as an involutive lattice negator. -/
def boolNot : LatticeNegator Bool where
  toFun := (!·)
  antitone' a b h := by cases a <;> cases b <;> simp_all
  map_bot' := rfl
  map_top' := rfl

/-- Pointwise evaluation of `LatticeNegator.boolNot`. -/
@[simp, grind =]
lemma boolNot_apply (b : Bool) : boolNot b = !b := rfl

/-- `LatticeNegator.boolNot` is involutive. -/
lemma isInvolutive_boolNot : boolNot.IsInvolutive := Bool.not_not

end LatticeNegator

section UnitIntervalBridge

open unitInterval

/-- On `unitInterval`, `IsLatticeNegator` agrees with `IsFuzzyNegation`. -/
lemma isLatticeNegator_iff_isFuzzyNegation {N : I → I} :
    IsLatticeNegator N ↔ IsFuzzyNegation N :=
  ⟨fun h ↦ ⟨h.2.1, h.2.2, h.1⟩, fun h ↦ ⟨h.2.2, h.1, h.2.1⟩⟩

/-- On `unitInterval`, `IsInvolutiveNegator` agrees with `IsStrongFuzzyNegation`. -/
lemma isInvolutiveNegator_iff_isStrongFuzzyNegation {N : I → I} :
    IsInvolutiveNegator N ↔ IsStrongFuzzyNegation N := by
  simp only [isInvolutiveNegator_iff, isStrongFuzzyNegation_iff,
    isLatticeNegator_iff_isFuzzyNegation]

/-- View a bundled `FuzzyNegation` on `[0, 1]` as a `LatticeNegator unitInterval`. -/
def FuzzyNegation.toLatticeNegator (N : FuzzyNegation) : LatticeNegator I where
  toFun := N
  antitone' := N.antitone
  map_bot' := N.map_zero
  map_top' := N.map_one

/-- Pointwise evaluation of `FuzzyNegation.toLatticeNegator`. -/
@[simp, grind =]
lemma FuzzyNegation.toLatticeNegator_apply (N : FuzzyNegation) (x : I) :
    N.toLatticeNegator x = N x := rfl

/-- The standard negator `1 - x` on `[0, 1]` is an involutive `LatticeNegator`. -/
lemma isInvolutive_standard_toLatticeNegator :
    FuzzyNegation.standard.toLatticeNegator.IsInvolutive :=
  symm_symm

end UnitIntervalBridge

end LatticeNegators

section LFuzzySetOperations

namespace FuzzySet.LFuzzySet

variable {L X : Type*}

/-- Constant $L$-fuzzy set taking truth value `u : L` at every point of `X`. -/
def const (u : L) : LFuzzySet L X where
  memGrade _ := u

/-- Definitional unfolding of `LFuzzySet.const`. -/
lemma const_def (u : L) : (const u : LFuzzySet L X) = ⟨fun _ ↦ u⟩ := rfl

/-- Pointwise evaluation of the constant $L$-fuzzy set `LFuzzySet.const u`. -/
@[simp, grind =]
lemma const_apply (u : L) (x : X) : (const u : LFuzzySet L X) x = u := rfl

/-- The crisp **core** `{x : X | f x = ⊤}` of an $L$-fuzzy set `f`. -/
def core [Top L] (f : LFuzzySet L X) : Set X := {x : X | f x = ⊤}

/-- Definitional unfolding of `LFuzzySet.core`. -/
lemma core_def [Top L] (f : LFuzzySet L X) : f.core = {x : X | f x = ⊤} := rfl

/-- Membership characterization for `LFuzzySet.core`. -/
@[simp, grind =]
lemma mem_core_iff [Top L] {f : LFuzzySet L X} {x : X} : x ∈ f.core ↔ f x = ⊤ := Iff.rfl

/-- An $L$-fuzzy set `f` is **normal** if its core `{x | f x = ⊤}` is nonempty. -/
def IsNormal [Top L] (f : LFuzzySet L X) : Prop := f.core.Nonempty

/-- Definitional unfolding of `LFuzzySet.IsNormal`. -/
lemma isNormal_iff [Top L] {f : LFuzzySet L X} : f.IsNormal ↔ ∃ x : X, f x = ⊤ := Iff.rfl

/-- Crisp characteristic $L$-fuzzy set `1_A` taking `⊤` on `A` and `⊥` outside `A`. -/
def characteristic [CompleteLattice L] (A : Set X) : LFuzzySet L X := levelSet ⊤ A

/-- Definitional unfolding of `LFuzzySet.characteristic`. -/
lemma characteristic_def [CompleteLattice L] (A : Set X) :
    (characteristic A : LFuzzySet L X) = levelSet ⊤ A := rfl

/-- On `x ∈ A`, the characteristic $L$-fuzzy set `characteristic A` evaluates to `⊤`. -/
@[simp, grind =]
lemma characteristic_apply_of_mem [CompleteLattice L] {A : Set X} {x : X} (hx : x ∈ A) :
    (characteristic A : LFuzzySet L X) x = ⊤ :=
  levelSet_apply_of_mem ⊤ hx

/-- On `x ∉ A`, the characteristic $L$-fuzzy set `characteristic A` evaluates to `⊥`. -/
@[simp, grind =]
lemma characteristic_apply_of_notMem [CompleteLattice L] {A : Set X} {x : X} (hx : x ∉ A) :
    (characteristic A : LFuzzySet L X) x = ⊥ :=
  levelSet_apply_of_notMem ⊤ hx

/-- Pointwise `if`-expression for `characteristic A`. -/
lemma characteristic_apply_ite [CompleteLattice L] (A : Set X) (x : X) [Decidable (x ∈ A)] :
    (characteristic A : LFuzzySet L X) x = if x ∈ A then ⊤ else ⊥ := by
  split_ifs with h
  · exact characteristic_apply_of_mem h
  · exact characteristic_apply_of_notMem h

/-- For `A = {x}`, `characteristic {x} y` is `⊤` when `y = x` and `⊥` otherwise. -/
lemma characteristic_singleton_apply_ne [CompleteLattice L] {x y : X} (h : y ≠ x) :
    (characteristic ({x} : Set X) : LFuzzySet L X) y = ⊥ :=
  characteristic_apply_of_notMem h

/-- Pointwise complementation `N(f)` of an $L$-fuzzy set `f` by a map `N : L → L`. -/
def compNeg (N : L → L) (f : LFuzzySet L X) : LFuzzySet L X where
  memGrade x := N (f x)

/-- Definitional unfolding of `LFuzzySet.compNeg`. -/
lemma compNeg_def (N : L → L) (f : LFuzzySet L X) : compNeg N f = ⟨fun x ↦ N (f x)⟩ := rfl

/-- Pointwise evaluation of `LFuzzySet.compNeg`. -/
@[simp, grind =]
lemma compNeg_apply (N : L → L) (f : LFuzzySet L X) (x : X) : compNeg N f x = N (f x) := rfl

/-- Double negation cancels pointwise when `N` is involutive. -/
@[simp]
lemma compNeg_compNeg {N : L → L} (hN : Function.Involutive N) (f : LFuzzySet L X) :
    compNeg N (compNeg N f) = f := by
  ext x; simp [hN (f x)]

/-- Pointwise binary combination `op(f, g)` of two $L$-fuzzy sets. -/
def map₂ (op : L → L → L) (f g : LFuzzySet L X) : LFuzzySet L X where
  memGrade x := op (f x) (g x)

/-- Definitional unfolding of `LFuzzySet.map₂`. -/
lemma map₂_def (op : L → L → L) (f g : LFuzzySet L X) :
    map₂ op f g = ⟨fun x ↦ op (f x) (g x)⟩ := rfl

/-- Pointwise evaluation of `LFuzzySet.map₂`. -/
@[simp, grind =]
lemma map₂_apply (op : L → L → L) (f g : LFuzzySet L X) (x : X) :
    map₂ op f g x = op (f x) (g x) := rfl

end FuzzySet.LFuzzySet

end LFuzzySetOperations

section OverlapAndGroupingMaps

/-- Predicate characterizing an **overlap map** `θ : L → L → L` over a complete lattice `L`:
commutativity, zero-divisor-freeness, top characterization, right monotonicity, arbitrary join
preservation in the second argument, and nonempty meet preservation in the first argument. -/
def IsOverlapMap {L : Type*} [CompleteLattice L] (θ : L → L → L) : Prop :=
  (∀ u v, θ u v = θ v u) ∧
  (∀ u v, θ u v = ⊥ ↔ u = ⊥ ∨ v = ⊥) ∧
  (∀ u v, θ u v = ⊤ ↔ u = ⊤ ∧ v = ⊤) ∧
  (∀ u ⦃v w⦄, v ≤ w → θ u v ≤ θ u w) ∧
  (∀ u (S : Set L), θ u (sSup S) = sSup ((θ u) '' S)) ∧
  (∀ ⦃S : Set L⦄, S.Nonempty → ∀ v, θ (sInf S) v = sInf ((fun u ↦ θ u v) '' S))

/-- Definitional unfolding of `IsOverlapMap`. -/
@[simp, grind =]
lemma isOverlapMap_iff {L : Type*} [CompleteLattice L] {θ : L → L → L} :
    IsOverlapMap θ ↔
      (∀ u v, θ u v = θ v u) ∧
      (∀ u v, θ u v = ⊥ ↔ u = ⊥ ∨ v = ⊥) ∧
      (∀ u v, θ u v = ⊤ ↔ u = ⊤ ∧ v = ⊤) ∧
      (∀ u ⦃v w⦄, v ≤ w → θ u v ≤ θ u w) ∧
      (∀ u (S : Set L), θ u (sSup S) = sSup ((θ u) '' S)) ∧
      (∀ ⦃S : Set L⦄, S.Nonempty → ∀ v, θ (sInf S) v = sInf ((fun u ↦ θ u v) '' S)) := Iff.rfl

/-- Bundled structure of an **overlap map** on a complete lattice `L`. -/
structure OverlapMap (L : Type*) [CompleteLattice L] where
  /-- Underlying binary map `L → L → L`. -/
  toFun : L → L → L
  /-- Commutativity: `toFun u v = toFun v u`. -/
  comm' : ∀ u v, toFun u v = toFun v u
  /-- Zero characterization: `toFun u v = ⊥ ↔ u = ⊥ ∨ v = ⊥`. -/
  eq_bot_iff' : ∀ u v, toFun u v = ⊥ ↔ u = ⊥ ∨ v = ⊥
  /-- Top characterization: `toFun u v = ⊤ ↔ u = ⊤ ∧ v = ⊤`. -/
  eq_top_iff' : ∀ u v, toFun u v = ⊤ ↔ u = ⊤ ∧ v = ⊤
  /-- Monotonicity in the second argument: `v ≤ w → toFun u v ≤ toFun u w`. -/
  mono_right' : ∀ u ⦃v w⦄, v ≤ w → toFun u v ≤ toFun u w
  /-- Preservation of arbitrary suprema in the second argument. -/
  map_sSup_right' : ∀ u (S : Set L), toFun u (sSup S) = sSup ((toFun u) '' S)
  /-- Preservation of nonempty infima in the first argument. -/
  map_sInf_left' : ∀ ⦃S : Set L⦄, S.Nonempty → ∀ v,
    toFun (sInf S) v = sInf ((fun u ↦ toFun u v) '' S)

namespace OverlapMap

variable {L : Type*} [CompleteLattice L]

/-- Underlying curried binary function of an `OverlapMap L`. -/
@[coe]
def coeFn (θ : OverlapMap L) : L → L → L := θ.toFun

/-- Coercion of `OverlapMap L` to `L → L → L`. -/
instance instCoeFun : CoeFun (OverlapMap L) (fun _ ↦ L → L → L) where
  coe := coeFn

/-- Raw `OverlapMap.toFun` agrees with function coercion. -/
@[simp, grind =]
lemma toFun_eq_coe (θ : OverlapMap L) : θ.toFun = ⇑θ := rfl

/-- Two overlap maps on `L` are equal iff they agree pointwise. -/
@[ext]
lemma ext {θ₁ θ₂ : OverlapMap L} (h : ∀ u v, θ₁ u v = θ₂ u v) : θ₁ = θ₂ := by
  cases θ₁; cases θ₂; congr; funext u v; exact h u v

/-- Pointwise dominance partial order on `OverlapMap L`. -/
instance instPartialOrder : PartialOrder (OverlapMap L) where
  le θ₁ θ₂ := ∀ u v, θ₁ u v ≤ θ₂ u v
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ u v := (h₁₂ u v).trans (h₂₃ u v)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun u v ↦ le_antisymm (h₁₂ u v) (h₂₁ u v)

/-- Pointwise order characterization on `OverlapMap L`. -/
lemma le_def {θ₁ θ₂ : OverlapMap L} : θ₁ ≤ θ₂ ↔ ∀ u v, θ₁ u v ≤ θ₂ u v := Iff.rfl

/-- Every bundled `OverlapMap` satisfies `IsOverlapMap`. -/
lemma isOverlapMap (θ : OverlapMap L) : IsOverlapMap θ :=
  ⟨θ.comm', θ.eq_bot_iff', θ.eq_top_iff', θ.mono_right', θ.map_sSup_right', θ.map_sInf_left'⟩

/-- Construct a bundled `OverlapMap` from a map satisfying `IsOverlapMap`. -/
def ofIsOverlapMap (f : L → L → L) (hf : IsOverlapMap f) : OverlapMap L where
  toFun := f
  comm' := hf.1
  eq_bot_iff' := hf.2.1
  eq_top_iff' := hf.2.2.1
  mono_right' := hf.2.2.2.1
  map_sSup_right' := hf.2.2.2.2.1
  map_sInf_left' := hf.2.2.2.2.2

/-- Pointwise evaluation of `OverlapMap.ofIsOverlapMap`. -/
@[simp, grind =]
lemma ofIsOverlapMap_apply (f : L → L → L) (hf : IsOverlapMap f) (u v : L) :
    ofIsOverlapMap f hf u v = f u v := rfl

/-- Commutativity of an overlap map: `θ u v = θ v u`. -/
lemma comm (θ : OverlapMap L) (u v : L) : θ u v = θ v u := θ.comm' u v

/-- Zero characterization: `θ u v = ⊥ ↔ u = ⊥ ∨ v = ⊥`. -/
@[simp]
lemma eq_bot_iff (θ : OverlapMap L) {u v : L} : θ u v = ⊥ ↔ u = ⊥ ∨ v = ⊥ := θ.eq_bot_iff' u v

/-- Left zero absorption: `θ ⊥ u = ⊥`. -/
@[simp, grind =]
lemma bot_left (θ : OverlapMap L) (u : L) : θ ⊥ u = ⊥ := (θ.eq_bot_iff).mpr (Or.inl rfl)

/-- Right zero absorption: `θ u ⊥ = ⊥`. -/
@[simp, grind =]
lemma bot_right (θ : OverlapMap L) (u : L) : θ u ⊥ = ⊥ := (θ.eq_bot_iff).mpr (Or.inr rfl)

/-- Top characterization: `θ u v = ⊤ ↔ u = ⊤ ∧ v = ⊤`. -/
@[simp]
lemma eq_top_iff (θ : OverlapMap L) {u v : L} : θ u v = ⊤ ↔ u = ⊤ ∧ v = ⊤ := θ.eq_top_iff' u v

/-- Top pair identity: `θ ⊤ ⊤ = ⊤`. -/
@[simp, grind =]
lemma top_top (θ : OverlapMap L) : θ ⊤ ⊤ = ⊤ := (θ.eq_top_iff).mpr ⟨rfl, rfl⟩

/-- Monotonicity of `θ u` in its second argument. -/
lemma mono_right (θ : OverlapMap L) (u : L) : Monotone (fun v ↦ θ u v) :=
  fun _ _ h ↦ θ.mono_right' u h

/-- Monotonicity of `fun u ↦ θ u v` in its first argument. -/
lemma mono_left (θ : OverlapMap L) (v : L) : Monotone (fun u ↦ θ u v) := fun u₁ u₂ h ↦ by
  change θ u₁ v ≤ θ u₂ v
  rw [θ.comm u₁ v, θ.comm u₂ v]; exact θ.mono_right v h

/-- Joint monotonicity of an overlap map in both arguments. -/
lemma mono (θ : OverlapMap L) {u₁ u₂ v₁ v₂ : L} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    θ u₁ v₁ ≤ θ u₂ v₂ :=
  (θ.mono_left v₁ hu).trans (θ.mono_right u₂ hv)

/-- Preservation of arbitrary set suprema in the second argument. -/
lemma map_sSup_right (θ : OverlapMap L) (u : L) (S : Set L) :
    θ u (sSup S) = sSup ((θ u) '' S) := θ.map_sSup_right' u S

/-- Preservation of arbitrary set suprema in the first argument. -/
lemma map_sSup_left (θ : OverlapMap L) (S : Set L) (v : L) :
    θ (sSup S) v = sSup ((fun u ↦ θ u v) '' S) := by
  simpa only [θ.comm _ v] using θ.map_sSup_right v S

/-- Preservation of arbitrary indexed suprema in the second argument. -/
theorem map_iSup_right (θ : OverlapMap L) (u : L) {ι : Sort*} (f : ι → L) :
    θ u (⨆ i, f i) = ⨆ i, θ u (f i) := by
  simp only [iSup, θ.map_sSup_right, ← Set.range_comp]; rfl

/-- Preservation of arbitrary indexed suprema in the first argument. -/
theorem map_iSup_left (θ : OverlapMap L) {ι : Sort*} (f : ι → L) (v : L) :
    θ (⨆ i, f i) v = ⨆ i, θ (f i) v := by
  simp only [θ.comm _ v, θ.map_iSup_right]

/-- Preservation of nonempty set infima in the first argument. -/
lemma map_sInf_left (θ : OverlapMap L) {S : Set L} (hS : S.Nonempty) (v : L) :
    θ (sInf S) v = sInf ((fun u ↦ θ u v) '' S) := θ.map_sInf_left' hS v

/-- Preservation of nonempty set infima in the second argument. -/
lemma map_sInf_right (θ : OverlapMap L) (u : L) {S : Set L} (hS : S.Nonempty) :
    θ u (sInf S) = sInf ((θ u) '' S) := by
  simpa only [θ.comm u _] using θ.map_sInf_left hS u

/-- Preservation of nonempty indexed infima in the first argument. -/
theorem map_iInf_left (θ : OverlapMap L) {ι : Sort*} [Nonempty ι] (f : ι → L) (v : L) :
    θ (⨅ i, f i) v = ⨅ i, θ (f i) v := by
  simp only [iInf, θ.map_sInf_left (Set.range_nonempty f), ← Set.range_comp]; rfl

/-- Preservation of nonempty indexed infima in the second argument. -/
theorem map_iInf_right (θ : OverlapMap L) (u : L) {ι : Sort*} [Nonempty ι] (f : ι → L) :
    θ u (⨅ i, f i) = ⨅ i, θ u (f i) := by
  simp only [θ.comm u _, θ.map_iInf_left]

/-- An overlap map `θ` has `⊤` as a neutral element if `θ ⊤ u = u` for all `u : L`. -/
def HasNeutralOne (θ : OverlapMap L) : Prop := ∀ u, θ ⊤ u = u

/-- Definitional unfolding of `OverlapMap.HasNeutralOne`. -/
@[simp, grind =]
lemma hasNeutralOne_iff {θ : OverlapMap L} : θ.HasNeutralOne ↔ ∀ u, θ ⊤ u = u := Iff.rfl

/-- Neutrality at the right argument for `OverlapMap.HasNeutralOne`. -/
lemma HasNeutralOne.apply_top {θ : OverlapMap L} (h : θ.HasNeutralOne) (u : L) : θ u ⊤ = u := by
  rw [θ.comm, h u]

/-- An overlap map `θ` is a **deflation** overlap map if `θ ⊤ u ≤ u` for all `u : L`. -/
def IsDeflation (θ : OverlapMap L) : Prop := ∀ u, θ ⊤ u ≤ u

/-- Definitional unfolding of `OverlapMap.IsDeflation`. -/
@[simp, grind =]
lemma isDeflation_iff {θ : OverlapMap L} : θ.IsDeflation ↔ ∀ u, θ ⊤ u ≤ u := Iff.rfl

/-- Every deflation overlap map satisfies `θ u v ≤ u ⊓ v`. -/
lemma IsDeflation.le_inf {θ : OverlapMap L} (h : θ.IsDeflation) (u v : L) : θ u v ≤ u ⊓ v := by
  have h1 : θ u v ≤ u := (θ.mono_right u (le_top : v ≤ ⊤)).trans (by
    change θ u ⊤ ≤ u; rw [θ.comm]; exact h u)
  have h2 : θ u v ≤ v := (θ.mono_left v (le_top : u ≤ ⊤)).trans (h v)
  exact _root_.le_inf h1 h2

/-- An overlap map `θ` is an **inflation** overlap map if `u ≤ θ ⊤ u` for all `u : L`. -/
def IsInflation (θ : OverlapMap L) : Prop := ∀ u, u ≤ θ ⊤ u

/-- Definitional unfolding of `OverlapMap.IsInflation`. -/
@[simp, grind =]
lemma isInflation_iff {θ : OverlapMap L} : θ.IsInflation ↔ ∀ u, u ≤ θ ⊤ u := Iff.rfl

/-- An overlap map has `⊤` as neutral element iff it is both a deflation and an inflation. -/
lemma hasNeutralOne_iff_isDeflation_and_isInflation {θ : OverlapMap L} :
    θ.HasNeutralOne ↔ θ.IsDeflation ∧ θ.IsInflation :=
  ⟨fun h ↦ ⟨fun u ↦ (h u).le, fun u ↦ (h u).ge⟩,
   fun ⟨hd, hi⟩ u ↦ le_antisymm (hd u) (hi u)⟩

/-- An overlap map `θ` satisfies the exchange principle (`EP`-overlap map) if
`θ u (θ v w) = θ v (θ u w)` for all `u, v, w : L`. -/
def IsEP (θ : OverlapMap L) : Prop := ∀ u v w, θ u (θ v w) = θ v (θ u w)

/-- Definitional unfolding of `OverlapMap.IsEP`. -/
@[simp, grind =]
lemma isEP_iff {θ : OverlapMap L} : θ.IsEP ↔ ∀ u v w, θ u (θ v w) = θ v (θ u w) := Iff.rfl

/-- An `EP`-overlap map is associative. -/
lemma IsEP.assoc {θ : OverlapMap L} (h : θ.IsEP) (u v w : L) : θ (θ u v) w = θ u (θ v w) := by
  calc
    θ (θ u v) w = θ w (θ u v) := θ.comm _ _
    _ = θ w (θ v u) := by rw [θ.comm u v]
    _ = θ v (θ w u) := h w v u
    _ = θ v (θ u w) := by rw [θ.comm w u]
    _ = θ u (θ v w) := h v u w

end OverlapMap

/-- Predicate characterizing a **grouping map** `η : L → L → L` over a complete lattice `L`:
commutativity, zero characterization, `⊤`-divisor-freeness, right monotonicity, nonempty join
preservation in the second argument, and arbitrary meet preservation in the first argument. -/
def IsGroupingMap {L : Type*} [CompleteLattice L] (η : L → L → L) : Prop :=
  (∀ u v, η u v = η v u) ∧
  (∀ u v, η u v = ⊥ ↔ u = ⊥ ∧ v = ⊥) ∧
  (∀ u v, η u v = ⊤ ↔ u = ⊤ ∨ v = ⊤) ∧
  (∀ u ⦃v w⦄, v ≤ w → η u v ≤ η u w) ∧
  (∀ u ⦃S : Set L⦄, S.Nonempty → η u (sSup S) = sSup ((η u) '' S)) ∧
  (∀ (S : Set L) v, η (sInf S) v = sInf ((fun u ↦ η u v) '' S))

/-- Definitional unfolding of `IsGroupingMap`. -/
@[simp, grind =]
lemma isGroupingMap_iff {L : Type*} [CompleteLattice L] {η : L → L → L} :
    IsGroupingMap η ↔
      (∀ u v, η u v = η v u) ∧
      (∀ u v, η u v = ⊥ ↔ u = ⊥ ∧ v = ⊥) ∧
      (∀ u v, η u v = ⊤ ↔ u = ⊤ ∨ v = ⊤) ∧
      (∀ u ⦃v w⦄, v ≤ w → η u v ≤ η u w) ∧
      (∀ u ⦃S : Set L⦄, S.Nonempty → η u (sSup S) = sSup ((η u) '' S)) ∧
      (∀ (S : Set L) v, η (sInf S) v = sInf ((fun u ↦ η u v) '' S)) := Iff.rfl

/-- Bundled structure of a **grouping map** on a complete lattice `L`. -/
structure GroupingMap (L : Type*) [CompleteLattice L] where
  /-- Underlying binary map `L → L → L`. -/
  toFun : L → L → L
  /-- Commutativity: `toFun u v = toFun v u`. -/
  comm' : ∀ u v, toFun u v = toFun v u
  /-- Zero characterization: `toFun u v = ⊥ ↔ u = ⊥ ∧ v = ⊥`. -/
  eq_bot_iff' : ∀ u v, toFun u v = ⊥ ↔ u = ⊥ ∧ v = ⊥
  /-- Top characterization: `toFun u v = ⊤ ↔ u = ⊤ ∨ v = ⊤`. -/
  eq_top_iff' : ∀ u v, toFun u v = ⊤ ↔ u = ⊤ ∨ v = ⊤
  /-- Monotonicity in the second argument: `v ≤ w → toFun u v ≤ toFun u w`. -/
  mono_right' : ∀ u ⦃v w⦄, v ≤ w → toFun u v ≤ toFun u w
  /-- Preservation of nonempty suprema in the second argument. -/
  map_sSup_right' : ∀ u ⦃S : Set L⦄, S.Nonempty → toFun u (sSup S) = sSup ((toFun u) '' S)
  /-- Preservation of arbitrary infima in the first argument. -/
  map_sInf_left' : ∀ (S : Set L) v, toFun (sInf S) v = sInf ((fun u ↦ toFun u v) '' S)

namespace GroupingMap

variable {L : Type*} [CompleteLattice L]

/-- Underlying curried binary function of a `GroupingMap L`. -/
@[coe]
def coeFn (η : GroupingMap L) : L → L → L := η.toFun

/-- Coercion of `GroupingMap L` to `L → L → L`. -/
instance instCoeFun : CoeFun (GroupingMap L) (fun _ ↦ L → L → L) where
  coe := coeFn

/-- Raw `GroupingMap.toFun` agrees with function coercion. -/
@[simp, grind =]
lemma toFun_eq_coe (η : GroupingMap L) : η.toFun = ⇑η := rfl

/-- Two grouping maps on `L` are equal iff they agree pointwise. -/
@[ext]
lemma ext {η₁ η₂ : GroupingMap L} (h : ∀ u v, η₁ u v = η₂ u v) : η₁ = η₂ := by
  cases η₁; cases η₂; congr; funext u v; exact h u v

/-- Pointwise dominance partial order on `GroupingMap L`. -/
instance instPartialOrder : PartialOrder (GroupingMap L) where
  le η₁ η₂ := ∀ u v, η₁ u v ≤ η₂ u v
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ u v := (h₁₂ u v).trans (h₂₃ u v)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun u v ↦ le_antisymm (h₁₂ u v) (h₂₁ u v)

/-- Pointwise order characterization on `GroupingMap L`. -/
lemma le_def {η₁ η₂ : GroupingMap L} : η₁ ≤ η₂ ↔ ∀ u v, η₁ u v ≤ η₂ u v := Iff.rfl

/-- Every bundled `GroupingMap` satisfies `IsGroupingMap`. -/
lemma isGroupingMap (η : GroupingMap L) : IsGroupingMap η :=
  ⟨η.comm', η.eq_bot_iff', η.eq_top_iff', η.mono_right', η.map_sSup_right', η.map_sInf_left'⟩

/-- Construct a bundled `GroupingMap` from a map satisfying `IsGroupingMap`. -/
def ofIsGroupingMap (f : L → L → L) (hf : IsGroupingMap f) : GroupingMap L where
  toFun := f
  comm' := hf.1
  eq_bot_iff' := hf.2.1
  eq_top_iff' := hf.2.2.1
  mono_right' := hf.2.2.2.1
  map_sSup_right' := hf.2.2.2.2.1
  map_sInf_left' := hf.2.2.2.2.2

/-- Pointwise evaluation of `GroupingMap.ofIsGroupingMap`. -/
@[simp, grind =]
lemma ofIsGroupingMap_apply (f : L → L → L) (hf : IsGroupingMap f) (u v : L) :
    ofIsGroupingMap f hf u v = f u v := rfl

/-- View a grouping map on `L` as an overlap map on `Lᵒᵈ`. -/
def toOverlapMapDual (η : GroupingMap L) : OverlapMap Lᵒᵈ where
  toFun u v := OrderDual.toDual (η (OrderDual.ofDual u) (OrderDual.ofDual v))
  comm' u v := congrArg OrderDual.toDual (η.comm' (OrderDual.ofDual u) (OrderDual.ofDual v))
  eq_bot_iff' u v := η.eq_top_iff' (OrderDual.ofDual u) (OrderDual.ofDual v)
  eq_top_iff' u v := η.eq_bot_iff' (OrderDual.ofDual u) (OrderDual.ofDual v)
  mono_right' u _ _ h := η.mono_right' (OrderDual.ofDual u) h
  map_sSup_right' u S := by
    let T : Set L := {x : L | OrderDual.toDual x ∈ S}
    have hs : OrderDual.ofDual (sSup S) = sInf T :=
      le_antisymm (le_sInf fun x hx ↦ (le_sSup hx : OrderDual.toDual x ≤ sSup S))
        (show sSup S ≤ OrderDual.toDual (sInf T) from
          sSup_le fun y hy ↦ (sInf_le hy : sInf T ≤ OrderDual.ofDual y))
    have hlhs : η.toFun (OrderDual.ofDual u) (OrderDual.ofDual (sSup S)) =
        sInf ((fun x ↦ η.toFun x (OrderDual.ofDual u)) '' T) := by
      rw [hs, η.comm' (OrderDual.ofDual u), η.map_sInf_left' T (OrderDual.ofDual u)]
    have hrhs : OrderDual.ofDual (sSup ((fun v ↦
        OrderDual.toDual (η.toFun (OrderDual.ofDual u) (OrderDual.ofDual v))) '' S)) =
        sInf ((fun x ↦ η.toFun x (OrderDual.ofDual u)) '' T) := by
      refine le_antisymm (le_sInf ?_) ?_
      · rintro _ ⟨x, hx, rfl⟩
        have hmem : OrderDual.toDual (η.toFun (OrderDual.ofDual u) x) ∈
            (fun v ↦ OrderDual.toDual (η.toFun (OrderDual.ofDual u) (OrderDual.ofDual v))) '' S :=
          ⟨OrderDual.toDual x, hx, rfl⟩
        dsimp only; rw [η.comm']
        exact (le_sSup hmem : OrderDual.toDual (η.toFun (OrderDual.ofDual u) x) ≤ sSup _)
      · refine OrderDual.toDual_le_toDual.mp (sSup_le ?_)
        rintro _ ⟨y, hy, rfl⟩
        have hmem : η.toFun (OrderDual.ofDual y) (OrderDual.ofDual u) ∈
            (fun x ↦ η.toFun x (OrderDual.ofDual u)) '' T :=
          ⟨OrderDual.ofDual y, hy, rfl⟩
        exact OrderDual.toDual_le_toDual.mpr ((sInf_le hmem).trans (η.comm' _ _).le)
    exact OrderDual.ofDual.injective (hlhs.trans hrhs.symm)
  map_sInf_left' S hS v := by
    let T : Set L := {x : L | OrderDual.toDual x ∈ S}
    have hT : T.Nonempty := let ⟨y, hy⟩ := hS; ⟨OrderDual.ofDual y, hy⟩
    have hs : OrderDual.ofDual (sInf S) = sSup T :=
      le_antisymm
        (show OrderDual.toDual (sSup T) ≤ sInf S from
          le_sInf fun y hy ↦ (le_sSup hy : OrderDual.ofDual y ≤ sSup T))
        (sSup_le fun x hx ↦ (sInf_le hx : sInf S ≤ OrderDual.toDual x))
    have hlhs : η.toFun (OrderDual.ofDual (sInf S)) (OrderDual.ofDual v) =
        sSup (η.toFun (OrderDual.ofDual v) '' T) := by
      rw [hs, η.comm' _ (OrderDual.ofDual v), η.map_sSup_right' (OrderDual.ofDual v) hT]
    have hrhs : OrderDual.ofDual (sInf ((fun u ↦
        OrderDual.toDual (η.toFun (OrderDual.ofDual u) (OrderDual.ofDual v))) '' S)) =
        sSup (η.toFun (OrderDual.ofDual v) '' T) := by
      refine le_antisymm ?_ (sSup_le ?_)
      · refine OrderDual.toDual_le_toDual.mp (le_sInf ?_)
        rintro _ ⟨y, hy, rfl⟩
        have hmem : η.toFun (OrderDual.ofDual v) (OrderDual.ofDual y) ∈
            η.toFun (OrderDual.ofDual v) '' T :=
          ⟨OrderDual.ofDual y, hy, rfl⟩
        exact OrderDual.toDual_le_toDual.mpr ((η.comm' _ _).le.trans (le_sSup hmem))
      · rintro _ ⟨x, hx, rfl⟩
        have hmem : OrderDual.toDual (η.toFun x (OrderDual.ofDual v)) ∈
            (fun u ↦ OrderDual.toDual (η.toFun (OrderDual.ofDual u) (OrderDual.ofDual v))) '' S :=
          ⟨OrderDual.toDual x, hx, rfl⟩
        rw [η.comm']
        exact (sInf_le hmem : sInf _ ≤ OrderDual.toDual (η.toFun x (OrderDual.ofDual v)))
    exact OrderDual.ofDual.injective (hlhs.trans hrhs.symm)

/-- Pointwise evaluation of `GroupingMap.toOverlapMapDual`. -/
@[simp, grind =]
lemma toOverlapMapDual_apply (η : GroupingMap L) (u v : Lᵒᵈ) :
    η.toOverlapMapDual u v = OrderDual.toDual (η (OrderDual.ofDual u) (OrderDual.ofDual v)) := rfl

/-- Construct a grouping map on `L` from an overlap map on `Lᵒᵈ`. -/
def ofOverlapMapDual (θ : OverlapMap Lᵒᵈ) : GroupingMap L where
  toFun u v := OrderDual.ofDual (θ (OrderDual.toDual u) (OrderDual.toDual v))
  comm' u v := congrArg OrderDual.ofDual (θ.comm (OrderDual.toDual u) (OrderDual.toDual v))
  eq_bot_iff' u v := θ.eq_top_iff (u := OrderDual.toDual u) (v := OrderDual.toDual v)
  eq_top_iff' u v := θ.eq_bot_iff (u := OrderDual.toDual u) (v := OrderDual.toDual v)
  mono_right' u _ _ h := θ.mono_right (OrderDual.toDual u) h
  map_sSup_right' u S hS := by
    have hs : OrderDual.toDual (sSup S) = sInf (OrderDual.toDual '' S) :=
      le_antisymm (le_sInf fun _ ⟨y, hy, hyx⟩ ↦ hyx ▸ (le_sSup hy : y ≤ sSup S))
        (show sSup S ≤ OrderDual.ofDual (sInf (OrderDual.toDual '' S)) from
          sSup_le fun y hy ↦ (sInf_le (Set.mem_image_of_mem OrderDual.toDual hy) : _))
    rw [hs, θ.map_sInf_right (OrderDual.toDual u) (hS.image _)]
    refine le_antisymm ?_ ?_
    · refine OrderDual.ofDual_le_ofDual.mpr (le_sInf ?_)
      rintro _ ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      have hmem : OrderDual.ofDual (θ (OrderDual.toDual u) (OrderDual.toDual y)) ∈
          (fun v ↦ OrderDual.ofDual (θ (OrderDual.toDual u) (OrderDual.toDual v))) '' S :=
        ⟨y, hy, rfl⟩
      exact (le_sSup hmem :
        OrderDual.ofDual (θ (OrderDual.toDual u) (OrderDual.toDual y)) ≤ sSup _)
    · refine sSup_le ?_
      rintro _ ⟨y, hy, rfl⟩
      have hmem : θ (OrderDual.toDual u) (OrderDual.toDual y) ∈
          (θ (OrderDual.toDual u)) '' (OrderDual.toDual '' S) :=
        ⟨OrderDual.toDual y, ⟨y, hy, rfl⟩, rfl⟩
      exact OrderDual.ofDual_le_ofDual.mpr (sInf_le hmem)
  map_sInf_left' S v := by
    have hs : OrderDual.toDual (sInf S) = sSup (OrderDual.toDual '' S) :=
      le_antisymm
        (show OrderDual.ofDual (sSup (OrderDual.toDual '' S)) ≤ sInf S from
          le_sInf fun y hy ↦ (le_sSup (Set.mem_image_of_mem OrderDual.toDual hy) : _))
        (sSup_le fun _ ⟨y, hy, hyx⟩ ↦ hyx ▸ (sInf_le hy : sInf S ≤ y))
    rw [hs, θ.map_sSup_left (OrderDual.toDual '' S) (OrderDual.toDual v)]
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_
      rintro _ ⟨y, hy, rfl⟩
      have hmem : θ (OrderDual.toDual y) (OrderDual.toDual v) ∈
          (fun u ↦ θ u (OrderDual.toDual v)) '' (OrderDual.toDual '' S) :=
        ⟨OrderDual.toDual y, ⟨y, hy, rfl⟩, rfl⟩
      exact OrderDual.ofDual_le_ofDual.mpr (le_sSup hmem)
    · refine OrderDual.ofDual_le_ofDual.mpr (sSup_le ?_)
      rintro _ ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      have hmem : OrderDual.ofDual (θ (OrderDual.toDual y) (OrderDual.toDual v)) ∈
          (fun u ↦ OrderDual.ofDual (θ (OrderDual.toDual u) (OrderDual.toDual v))) '' S :=
        ⟨y, hy, rfl⟩
      exact (sInf_le hmem :
        sInf _ ≤ OrderDual.ofDual (θ (OrderDual.toDual y) (OrderDual.toDual v)))

/-- Pointwise evaluation of `GroupingMap.ofOverlapMapDual`. -/
@[simp, grind =]
lemma ofOverlapMapDual_apply (θ : OverlapMap Lᵒᵈ) (u v : L) :
    ofOverlapMapDual θ u v = OrderDual.ofDual (θ (OrderDual.toDual u) (OrderDual.toDual v)) := rfl

/-- Canonical equivalence between `GroupingMap L` and `OverlapMap Lᵒᵈ`. -/
def dualEquivOverlapMap : GroupingMap L ≃ OverlapMap Lᵒᵈ where
  toFun := toOverlapMapDual
  invFun := ofOverlapMapDual
  left_inv _ := rfl
  right_inv _ := rfl

/-- Commutativity of a grouping map: `η u v = η v u`. -/
lemma comm (η : GroupingMap L) (u v : L) : η u v = η v u := η.comm' u v

/-- Zero characterization: `η u v = ⊥ ↔ u = ⊥ ∧ v = ⊥`. -/
@[simp]
lemma eq_bot_iff (η : GroupingMap L) {u v : L} : η u v = ⊥ ↔ u = ⊥ ∧ v = ⊥ := η.eq_bot_iff' u v

/-- Bottom pair identity: `η ⊥ ⊥ = ⊥`. -/
@[simp, grind =]
lemma bot_bot (η : GroupingMap L) : η ⊥ ⊥ = ⊥ := (η.eq_bot_iff).mpr ⟨rfl, rfl⟩

/-- Top characterization: `η u v = ⊤ ↔ u = ⊤ ∨ v = ⊤`. -/
@[simp]
lemma eq_top_iff (η : GroupingMap L) {u v : L} : η u v = ⊤ ↔ u = ⊤ ∨ v = ⊤ := η.eq_top_iff' u v

/-- Left top absorption: `η ⊤ u = ⊤`. -/
@[simp, grind =]
lemma top_left (η : GroupingMap L) (u : L) : η ⊤ u = ⊤ := (η.eq_top_iff).mpr (Or.inl rfl)

/-- Right top absorption: `η u ⊤ = ⊤`. -/
@[simp, grind =]
lemma top_right (η : GroupingMap L) (u : L) : η u ⊤ = ⊤ := (η.eq_top_iff).mpr (Or.inr rfl)

/-- Monotonicity of `η u` in its second argument. -/
lemma mono_right (η : GroupingMap L) (u : L) : Monotone (fun v ↦ η u v) :=
  fun _ _ h ↦ η.mono_right' u h

/-- Monotonicity of `fun u ↦ η u v` in its first argument. -/
lemma mono_left (η : GroupingMap L) (v : L) : Monotone (fun u ↦ η u v) := fun u₁ u₂ h ↦ by
  change η u₁ v ≤ η u₂ v
  rw [η.comm u₁ v, η.comm u₂ v]; exact η.mono_right v h

/-- Joint monotonicity of a grouping map in both arguments. -/
lemma mono (η : GroupingMap L) {u₁ u₂ v₁ v₂ : L} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    η u₁ v₁ ≤ η u₂ v₂ :=
  (η.mono_left v₁ hu).trans (η.mono_right u₂ hv)

/-- Preservation of nonempty set suprema in the second argument. -/
lemma map_sSup_right (η : GroupingMap L) (u : L) {S : Set L} (hS : S.Nonempty) :
    η u (sSup S) = sSup ((η u) '' S) := η.map_sSup_right' u hS

/-- Preservation of nonempty set suprema in the first argument. -/
lemma map_sSup_left (η : GroupingMap L) {S : Set L} (hS : S.Nonempty) (v : L) :
    η (sSup S) v = sSup ((fun u ↦ η u v) '' S) := by
  simpa only [η.comm _ v] using η.map_sSup_right v hS

/-- Preservation of nonempty indexed suprema in the second argument. -/
theorem map_iSup_right (η : GroupingMap L) (u : L) {ι : Sort*} [Nonempty ι] (f : ι → L) :
    η u (⨆ i, f i) = ⨆ i, η u (f i) := by
  simp only [iSup, η.map_sSup_right u (Set.range_nonempty f), ← Set.range_comp]; rfl

/-- Preservation of nonempty indexed suprema in the first argument. -/
theorem map_iSup_left (η : GroupingMap L) {ι : Sort*} [Nonempty ι] (f : ι → L) (v : L) :
    η (⨆ i, f i) v = ⨆ i, η (f i) v := by
  simp only [η.comm _ v, η.map_iSup_right]

/-- Preservation of arbitrary set infima in the first argument. -/
lemma map_sInf_left (η : GroupingMap L) (S : Set L) (v : L) :
    η (sInf S) v = sInf ((fun u ↦ η u v) '' S) := η.map_sInf_left' S v

/-- Preservation of arbitrary set infima in the second argument. -/
lemma map_sInf_right (η : GroupingMap L) (u : L) (S : Set L) :
    η u (sInf S) = sInf ((η u) '' S) := by
  simpa only [η.comm u _] using η.map_sInf_left S u

/-- Preservation of arbitrary indexed infima in the first argument. -/
theorem map_iInf_left (η : GroupingMap L) {ι : Sort*} (f : ι → L) (v : L) :
    η (⨅ i, f i) v = ⨅ i, η (f i) v := by
  simp only [iInf, η.map_sInf_left, ← Set.range_comp]; rfl

/-- Preservation of arbitrary indexed infima in the second argument. -/
theorem map_iInf_right (η : GroupingMap L) (u : L) {ι : Sort*} (f : ι → L) :
    η u (⨅ i, f i) = ⨅ i, η u (f i) := by
  simp only [η.comm u _, η.map_iInf_left]

/-- A grouping map `η` has `⊥` as a neutral element if `η ⊥ u = u` for all `u : L`. -/
def HasNeutralZero (η : GroupingMap L) : Prop := ∀ u, η ⊥ u = u

/-- Definitional unfolding of `GroupingMap.HasNeutralZero`. -/
@[simp, grind =]
lemma hasNeutralZero_iff {η : GroupingMap L} : η.HasNeutralZero ↔ ∀ u, η ⊥ u = u := Iff.rfl

/-- Neutrality at the right argument for `GroupingMap.HasNeutralZero`. -/
lemma HasNeutralZero.apply_bot {η : GroupingMap L} (h : η.HasNeutralZero) (u : L) : η u ⊥ = u := by
  rw [η.comm, h u]

/-- A grouping map `η` is a **deflation** grouping map if `u ≤ η ⊥ u` for all `u : L`. -/
def IsDeflation (η : GroupingMap L) : Prop := ∀ u, u ≤ η ⊥ u

/-- Definitional unfolding of `GroupingMap.IsDeflation`. -/
@[simp, grind =]
lemma isDeflation_iff {η : GroupingMap L} : η.IsDeflation ↔ ∀ u, u ≤ η ⊥ u := Iff.rfl

/-- A grouping map `η` is an **inflation** grouping map if `η ⊥ u ≤ u` for all `u : L`. -/
def IsInflation (η : GroupingMap L) : Prop := ∀ u, η ⊥ u ≤ u

/-- Definitional unfolding of `GroupingMap.IsInflation`. -/
@[simp, grind =]
lemma isInflation_iff {η : GroupingMap L} : η.IsInflation ↔ ∀ u, η ⊥ u ≤ u := Iff.rfl

/-- A grouping map has `⊥` as neutral element iff it is both a deflation and an inflation. -/
lemma hasNeutralZero_iff_isDeflation_and_isInflation {η : GroupingMap L} :
    η.HasNeutralZero ↔ η.IsDeflation ∧ η.IsInflation :=
  ⟨fun h ↦ ⟨fun u ↦ (h u).ge, fun u ↦ (h u).le⟩,
   fun ⟨hd, hi⟩ u ↦ le_antisymm (hi u) (hd u)⟩

/-- A grouping map `η` satisfies the exchange principle (`EP`-grouping map) if
`η u (η v w) = η v (η u w)` for all `u, v, w : L`. -/
def IsEP (η : GroupingMap L) : Prop := ∀ u v w, η u (η v w) = η v (η u w)

/-- Definitional unfolding of `GroupingMap.IsEP`. -/
@[simp, grind =]
lemma isEP_iff {η : GroupingMap L} : η.IsEP ↔ ∀ u v w, η u (η v w) = η v (η u w) := Iff.rfl

/-- `η` has neutral element `⊥` iff `η.toOverlapMapDual` has neutral element `⊤`. -/
lemma hasNeutralOne_toOverlapMapDual_iff {η : GroupingMap L} :
    η.toOverlapMapDual.HasNeutralOne ↔ η.HasNeutralZero :=
  ⟨fun h u ↦ congrArg OrderDual.ofDual (h (OrderDual.toDual u)),
   fun h u ↦ congrArg OrderDual.toDual (h (OrderDual.ofDual u))⟩

/-- `η` is deflation iff `η.toOverlapMapDual` is deflation. -/
lemma isDeflation_toOverlapMapDual_iff {η : GroupingMap L} :
    η.toOverlapMapDual.IsDeflation ↔ η.IsDeflation :=
  ⟨fun h u ↦ h (OrderDual.toDual u), fun h u ↦ h (OrderDual.ofDual u)⟩

/-- `η` is inflation iff `η.toOverlapMapDual` is inflation. -/
lemma isInflation_toOverlapMapDual_iff {η : GroupingMap L} :
    η.toOverlapMapDual.IsInflation ↔ η.IsInflation :=
  ⟨fun h u ↦ h (OrderDual.toDual u), fun h u ↦ h (OrderDual.ofDual u)⟩

/-- `η` is `EP` iff `η.toOverlapMapDual` is `EP`. -/
lemma isEP_toOverlapMapDual_iff {η : GroupingMap L} :
    η.toOverlapMapDual.IsEP ↔ η.IsEP :=
  ⟨fun h u v w ↦ congrArg OrderDual.ofDual
      (h (OrderDual.toDual u) (OrderDual.toDual v) (OrderDual.toDual w)),
   fun h u v w ↦ congrArg OrderDual.toDual
      (h (OrderDual.ofDual u) (OrderDual.ofDual v) (OrderDual.ofDual w))⟩

/-- An `EP`-grouping map is associative. -/
lemma IsEP.assoc {η : GroupingMap L} (h : η.IsEP) (u v w : L) : η (η u v) w = η u (η v w) := by
  calc
    η (η u v) w = η w (η u v) := η.comm _ _
    _ = η w (η v u) := by rw [η.comm u v]
    _ = η v (η w u) := h w v u
    _ = η v (η u w) := by rw [η.comm w u]
    _ = η u (η v w) := h v u w

end GroupingMap

section Duality

/-- An overlap map `θ` and grouping map `η` are **dual** with respect to a negator `N` if
`η (N u) (N v) = N (θ u v)` and `θ (N u) (N v) = N (η u v)` for all `u, v : L`. -/
def IsDualOverlapGrouping {L : Type*} (θ η : L → L → L) (N : L → L) : Prop :=
  (∀ u v, η (N u) (N v) = N (θ u v)) ∧ (∀ u v, θ (N u) (N v) = N (η u v))

/-- Definitional unfolding of `IsDualOverlapGrouping`. -/
@[simp, grind =]
lemma isDualOverlapGrouping_iff {L : Type*} {θ η : L → L → L} {N : L → L} :
    IsDualOverlapGrouping θ η N ↔
      (∀ u v, η (N u) (N v) = N (θ u v)) ∧ (∀ u v, θ (N u) (N v) = N (η u v)) := Iff.rfl

/-- Symmetry of `IsDualOverlapGrouping`: swapping `θ` and `η` preserves duality. -/
lemma isDualOverlapGrouping_comm {L : Type*} {θ η : L → L → L} {N : L → L} :
    IsDualOverlapGrouping θ η N ↔ IsDualOverlapGrouping η θ N :=
  ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

variable {L : Type*} [CompleteLattice L]

/-- When `N` is an involutive lattice negator, `η (N u) (N v) = N (θ u v)` for all `u, v`
implies the symmetric identity `θ (N u) (N v) = N (η u v)`. -/
lemma isDualOverlapGrouping_of_involutive {θ η : L → L → L} {N : LatticeNegator L}
    (hN : N.IsInvolutive) (h : ∀ u v, η (N u) (N v) = N (θ u v)) :
    IsDualOverlapGrouping θ η N :=
  ⟨h, fun u v ↦ by
    have hu := h (N u) (N v)
    rw [hN u, hN v] at hu
    simpa [hN _] using congrArg N hu.symm⟩

/-- The dual grouping map `θ_N(u, v) = N(θ(N u, N v))` associated to an overlap map `θ` and an
involutive lattice negator `N`. -/
def OverlapMap.dualGrouping (θ : OverlapMap L) (N : LatticeNegator L) (hN : N.IsInvolutive) :
    GroupingMap L where
  toFun u v := N (θ (N u) (N v))
  comm' u v := by rw [θ.comm]
  eq_bot_iff' u v := by rw [hN.eq_bot_iff, θ.eq_top_iff, hN.eq_top_iff, hN.eq_top_iff]
  eq_top_iff' u v := by rw [hN.eq_top_iff, θ.eq_bot_iff, hN.eq_bot_iff, hN.eq_bot_iff]
  mono_right' u _ _ h := N.antitone (θ.mono_right (N u) (N.antitone h))
  map_sSup_right' u S hS := by
    rw [hN.map_sSup, θ.map_sInf_right (N u) (hS.image N), hN.map_sInf]
    congr 1; ext y; simp only [Set.mem_image, exists_exists_and_eq_and]
  map_sInf_left' S v := by
    rw [hN.map_sInf, θ.map_sSup_left (N '' S) (N v), hN.map_sSup]
    congr 1; ext y; simp only [Set.mem_image, exists_exists_and_eq_and]

/-- Pointwise evaluation of `OverlapMap.dualGrouping`. -/
@[simp, grind =]
lemma OverlapMap.dualGrouping_apply (θ : OverlapMap L) (N : LatticeNegator L)
    (hN : N.IsInvolutive) (u v : L) : θ.dualGrouping N hN u v = N (θ (N u) (N v)) := rfl

/-- `θ` and `θ.dualGrouping N hN` are dual with respect to `N`. -/
lemma OverlapMap.isDualOverlapGrouping_dualGrouping (θ : OverlapMap L) (N : LatticeNegator L)
    (hN : N.IsInvolutive) : IsDualOverlapGrouping θ (θ.dualGrouping N hN) N :=
  isDualOverlapGrouping_of_involutive hN fun u v ↦ by simp [hN u, hN v]

/-- The dual overlap map `η_N(u, v) = N(η(N u, N v))` associated to a grouping map `η` and an
involutive lattice negator `N`. -/
def GroupingMap.dualOverlap (η : GroupingMap L) (N : LatticeNegator L) (hN : N.IsInvolutive) :
    OverlapMap L where
  toFun u v := N (η (N u) (N v))
  comm' u v := by rw [η.comm]
  eq_bot_iff' u v := by rw [hN.eq_bot_iff, η.eq_top_iff, hN.eq_top_iff, hN.eq_top_iff]
  eq_top_iff' u v := by rw [hN.eq_top_iff, η.eq_bot_iff, hN.eq_bot_iff, hN.eq_bot_iff]
  mono_right' u _ _ h := N.antitone (η.mono_right (N u) (N.antitone h))
  map_sSup_right' u S := by
    rw [hN.map_sSup, η.map_sInf_right (N u) (N '' S), hN.map_sInf]
    congr 1; ext y; simp only [Set.mem_image, exists_exists_and_eq_and]
  map_sInf_left' S hS v := by
    rw [hN.map_sInf, η.map_sSup_left (hS.image N) (N v), hN.map_sSup]
    congr 1; ext y; simp only [Set.mem_image, exists_exists_and_eq_and]

/-- Pointwise evaluation of `GroupingMap.dualOverlap`. -/
@[simp, grind =]
lemma GroupingMap.dualOverlap_apply (η : GroupingMap L) (N : LatticeNegator L)
    (hN : N.IsInvolutive) (u v : L) : η.dualOverlap N hN u v = N (η (N u) (N v)) := rfl

/-- `η.dualOverlap N hN` and `η` are dual with respect to `N`. -/
lemma GroupingMap.isDualOverlapGrouping_dualOverlap (η : GroupingMap L) (N : LatticeNegator L)
    (hN : N.IsInvolutive) : IsDualOverlapGrouping (η.dualOverlap N hN) η N :=
  isDualOverlapGrouping_comm.mp
    (isDualOverlapGrouping_of_involutive hN fun u v ↦ by simp [hN u, hN v])

/-- When `θ` and `η` are dual w.r.t. an involutive negator `N`, `⊤` is neutral for `θ` iff
`⊥` is neutral for `η`. -/
lemma IsDualOverlapGrouping.hasNeutralOne_iff {θ : OverlapMap L} {η : GroupingMap L}
    {N : LatticeNegator L} (hN : N.IsInvolutive) (hd : IsDualOverlapGrouping θ η N) :
    θ.HasNeutralOne ↔ η.HasNeutralZero := by
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · have hu := hd.1 ⊤ (N u)
    rw [N.map_top, hN u, h (N u), hN u] at hu; exact hu
  · have hu := hd.2 ⊥ (N u)
    rw [N.map_bot, hN u, h (N u), hN u] at hu; exact hu

/-- When `θ` and `η` are dual w.r.t. an involutive negator `N`, `θ` is `EP` iff `η` is `EP`. -/
lemma IsDualOverlapGrouping.isEP_iff {θ : OverlapMap L} {η : GroupingMap L}
    {N : LatticeNegator L} (hN : N.IsInvolutive) (hd : IsDualOverlapGrouping θ η N) :
    θ.IsEP ↔ η.IsEP := by
  refine ⟨fun h u v w ↦ ?_, fun h u v w ↦ ?_⟩
  · have heq := congrArg N (h (N u) (N v) (N w))
    rw [← hd.1 _ _, ← hd.1 _ _, hN _, ← hd.1 _ _, ← hd.1 _ _, hN _] at heq
    simpa [hN u, hN v, hN w] using heq
  · have heq := congrArg N (h (N u) (N v) (N w))
    rw [← hd.2 _ _, ← hd.2 _ _, hN _, ← hd.2 _ _, ← hd.2 _ _, hN _] at heq
    simpa [hN u, hN v, hN w] using heq

end Duality

end OverlapAndGroupingMaps

section ConcreteInstances

open unitInterval

/-- Every continuous triangular norm `T` on `[0, 1]` with no nontrivial zero divisors defines an
`OverlapMap unitInterval`. -/
def TNorm.toOverlapMap (T : TNorm)
    (hcont : Continuous (fun p : I × I ↦ T p.1 p.2))
    (hzero : ∀ x y : I, T x y = 0 → x = 0 ∨ y = 0) : OverlapMap I where
  toFun := T
  comm' := T.comm
  eq_bot_iff' x y := ⟨hzero x y, fun h ↦ by
    rcases h with rfl | rfl
    · exact T.zero_left _
    · exact T.zero_right _⟩
  eq_top_iff' _ _ := T.eq_one_iff
  mono_right' := T.mono_right
  map_sSup_right' u S := by
    by_cases hS : S.Nonempty
    · exact (isLeftContinuousSecond_of_continuous hcont).map_sSup T.mono_right u hS
    · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.image_empty, sSup_empty]
      exact T.zero_right u
  map_sInf_left' S hS v := by
    rw [T.comm (sInf S) v]
    have himg : ((fun u ↦ T u v) '' S) = ((T v) '' S) := by
      congr 1; funext u; exact T.comm u v
    rw [himg]
    exact (isRightContinuousSecond_of_continuous hcont).map_sInf T.mono_right v hS

/-- Pointwise evaluation of `TNorm.toOverlapMap`. -/
@[simp, grind =]
lemma TNorm.toOverlapMap_apply (T : TNorm)
    (hcont : Continuous (fun p : I × I ↦ T p.1 p.2))
    (hzero : ∀ x y : I, T x y = 0 → x = 0 ∨ y = 0) (x y : I) :
    T.toOverlapMap hcont hzero x y = T x y := rfl

/-- Every `TNorm.toOverlapMap` has `⊤` (`1`) as a neutral element. -/
lemma TNorm.hasNeutralOne_toOverlapMap (T : TNorm)
    (hcont : Continuous (fun p : I × I ↦ T p.1 p.2))
    (hzero : ∀ x y : I, T x y = 0 → x = 0 ∨ y = 0) :
    (T.toOverlapMap hcont hzero).HasNeutralOne := T.one_left

/-- Every `TNorm.toOverlapMap` is an `EP`-overlap map. -/
lemma TNorm.isEP_toOverlapMap (T : TNorm)
    (hcont : Continuous (fun p : I × I ↦ T p.1 p.2))
    (hzero : ∀ x y : I, T x y = 0 → x = 0 ∨ y = 0) :
    (T.toOverlapMap hcont hzero).IsEP := fun u v w ↦ by
  change T u (T v w) = T v (T u w)
  rw [← T.assoc, T.comm u v, T.assoc]

/-- Every continuous triangular conorm `S` on `[0, 1]` with no nontrivial `1`-divisors
(`S x y = 1 → x = 1 ∨ y = 1`) defines a `GroupingMap unitInterval`. -/
def SNorm.toGroupingMap (S : SNorm)
    (hcont : Continuous (fun p : I × I ↦ S p.1 p.2))
    (hone : ∀ x y : I, S x y = 1 → x = 1 ∨ y = 1) : GroupingMap I where
  toFun := S
  comm' := S.comm
  eq_bot_iff' _ _ := S.eq_zero_iff
  eq_top_iff' x y := ⟨hone x y, fun h ↦ by
    rcases h with rfl | rfl
    · exact S.one_left _
    · exact S.one_right _⟩
  mono_right' := S.mono_right
  map_sSup_right' u A hA :=
    (isLeftContinuousSecond_of_continuous hcont).map_sSup S.mono_right u hA
  map_sInf_left' A v := by
    by_cases hA : A.Nonempty
    · rw [S.comm (sInf A) v]
      have himg : ((fun u ↦ S u v) '' A) = ((S v) '' A) := by
        congr 1; funext u; exact S.comm u v
      rw [himg]
      exact (isRightContinuousSecond_of_continuous hcont).map_sInf S.mono_right v hA
    · rw [Set.not_nonempty_iff_eq_empty.mp hA, Set.image_empty, sInf_empty]
      exact S.one_left v

/-- Pointwise evaluation of `SNorm.toGroupingMap`. -/
@[simp, grind =]
lemma SNorm.toGroupingMap_apply (S : SNorm)
    (hcont : Continuous (fun p : I × I ↦ S p.1 p.2))
    (hone : ∀ x y : I, S x y = 1 → x = 1 ∨ y = 1) (x y : I) :
    S.toGroupingMap hcont hone x y = S x y := rfl

/-- Every `SNorm.toGroupingMap` has `⊥` (`0`) as a neutral element. -/
lemma SNorm.hasNeutralZero_toGroupingMap (S : SNorm)
    (hcont : Continuous (fun p : I × I ↦ S p.1 p.2))
    (hone : ∀ x y : I, S x y = 1 → x = 1 ∨ y = 1) :
    (S.toGroupingMap hcont hone).HasNeutralZero := S.zero_left

/-- Every `SNorm.toGroupingMap` is an `EP`-grouping map. -/
lemma SNorm.isEP_toGroupingMap (S : SNorm)
    (hcont : Continuous (fun p : I × I ↦ S p.1 p.2))
    (hone : ∀ x y : I, S x y = 1 → x = 1 ∨ y = 1) :
    (S.toGroupingMap hcont hone).IsEP := fun u v w ↦ by
  change S u (S v w) = S v (S u w)
  rw [← S.assoc, S.comm u v, S.assoc]

/-- Meet `u ⊓ v` on a frame `L` whose bottom element `⊥` is prime defines an `OverlapMap L`. -/
def OverlapMap.ofFramePrimeBot (L : Type*) [Order.Frame L]
    (hprime : ∀ u v : L, u ⊓ v = ⊥ → u = ⊥ ∨ v = ⊥) : OverlapMap L where
  toFun := (· ⊓ ·)
  comm' := inf_comm
  eq_bot_iff' u v := ⟨hprime u v, by rintro (rfl | rfl) <;> simp⟩
  eq_top_iff' u v := inf_eq_top_iff
  mono_right' _ _ _ h := inf_le_inf_left _ h
  map_sSup_right' u S := by rw [inf_sSup_eq, sSup_image]
  map_sInf_left' S hS v := by
    refine le_antisymm (le_sInf ?_) (le_inf ?_ ?_)
    · rintro _ ⟨u, hu, rfl⟩; exact inf_le_inf_right v (sInf_le hu)
    · exact le_sInf fun u hu ↦ (sInf_le (Set.mem_image_of_mem _ hu)).trans inf_le_left
    · obtain ⟨u₀, hu₀⟩ := hS
      exact (sInf_le (Set.mem_image_of_mem _ hu₀)).trans inf_le_right

/-- Pointwise evaluation of `OverlapMap.ofFramePrimeBot`. -/
@[simp, grind =]
lemma OverlapMap.ofFramePrimeBot_apply (L : Type*) [Order.Frame L]
    (hprime : ∀ u v : L, u ⊓ v = ⊥ → u = ⊥ ∨ v = ⊥) (u v : L) :
    OverlapMap.ofFramePrimeBot L hprime u v = u ⊓ v := rfl

/-- Join `u ⊔ v` on a coframe `L` whose top element `⊤` is co-prime defines a `GroupingMap L`. -/
def GroupingMap.ofCoframeCoprimeTop (L : Type*) [Order.Coframe L]
    (hcoprime : ∀ u v : L, u ⊔ v = ⊤ → u = ⊤ ∨ v = ⊤) : GroupingMap L where
  toFun := (· ⊔ ·)
  comm' := sup_comm
  eq_bot_iff' u v := sup_eq_bot_iff
  eq_top_iff' u v := ⟨hcoprime u v, by rintro (rfl | rfl) <;> simp⟩
  mono_right' _ _ _ h := sup_le_sup_left h _
  map_sSup_right' u S hS := by
    refine le_antisymm (sup_le ?_ ?_) (sSup_le ?_)
    · obtain ⟨v₀, hv₀⟩ := hS
      exact le_sup_left.trans (le_sSup (Set.mem_image_of_mem _ hv₀))
    · exact sSup_le fun v hv ↦ le_sup_right.trans (le_sSup (Set.mem_image_of_mem _ hv))
    · rintro _ ⟨v, hv, rfl⟩; exact sup_le_sup_left (le_sSup hv) u
  map_sInf_left' S v := by rw [sup_comm, sup_sInf_eq, sInf_image]; simp [sup_comm]

/-- Pointwise evaluation of `GroupingMap.ofCoframeCoprimeTop`. -/
@[simp, grind =]
lemma GroupingMap.ofCoframeCoprimeTop_apply (L : Type*) [Order.Coframe L]
    (hcoprime : ∀ u v : L, u ⊔ v = ⊤ → u = ⊤ ∨ v = ⊤) (u v : L) :
    GroupingMap.ofCoframeCoprimeTop L hcoprime u v = u ⊔ v := rfl

/-- Gödel overlap map `min` on `unitInterval`. -/
def OverlapMap.godelUnitInterval : OverlapMap I :=
  TNorm.godel.toOverlapMap TNorm.continuous_godel fun _ _ h ↦ min_eq_zero_iff.mp h

/-- Product overlap map `x * y` on `unitInterval`. -/
def OverlapMap.productUnitInterval : OverlapMap I :=
  TNorm.product.toOverlapMap TNorm.continuous_product fun _ _ h ↦ by
    have hr : (_ : ℝ) * (_ : ℝ) = 0 := congrArg Subtype.val h
    rcases mul_eq_zero.mp hr with hx | hy
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr (Subtype.ext hy)

/-- Gödel grouping map `max` on `unitInterval`. -/
def GroupingMap.godelUnitInterval : GroupingMap I :=
  SNorm.godel.toGroupingMap SNorm.continuous_godel fun _ _ h ↦ max_eq_one_iff.mp h

/-- Product grouping map `x + y - x * y` on `unitInterval`. -/
def GroupingMap.productUnitInterval : GroupingMap I :=
  SNorm.product.toGroupingMap SNorm.continuous_product fun x y h ↦ by
    have hr : (x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ) = 1 := congrArg Subtype.val h
    have hfac : (1 - (x : ℝ)) * (1 - (y : ℝ)) = 0 := by linarith
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    rcases mul_eq_zero.mp hfac with hx | hy
    · exact Or.inl (Subtype.ext (by rw [h1]; linarith))
    · exact Or.inr (Subtype.ext (by rw [h1]; linarith))

/-- `OverlapMap unitInterval` is nontrivial, witnessed by Gödel and product overlap maps. -/
instance OverlapMap.instNontrivialUnitInterval : Nontrivial (OverlapMap I) := by
  refine ⟨godelUnitInterval, productUnitInterval, fun h ↦ ?_⟩
  have hval : (godelUnitInterval halfUnitInterval halfUnitInterval : ℝ) =
      (productUnitInterval halfUnitInterval halfUnitInterval : ℝ) :=
    congrArg Subtype.val (congrFun₂ (congrArg toFun h) halfUnitInterval halfUnitInterval)
  have heq : min (1 / 2 : ℝ) (1 / 2) = (1 / 2 : ℝ) * (1 / 2) := hval
  norm_num at heq

/-- `GroupingMap unitInterval` is nontrivial, witnessed by Gödel and product grouping maps. -/
instance GroupingMap.instNontrivialUnitInterval : Nontrivial (GroupingMap I) := by
  refine ⟨godelUnitInterval, productUnitInterval, fun h ↦ ?_⟩
  have hval : (godelUnitInterval halfUnitInterval halfUnitInterval : ℝ) =
      (productUnitInterval halfUnitInterval halfUnitInterval : ℝ) :=
    congrArg Subtype.val (congrFun₂ (congrArg toFun h) halfUnitInterval halfUnitInterval)
  have heq : max (1 / 2 : ℝ) (1 / 2) = (1 / 2 : ℝ) + (1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / 2) := hval
  norm_num at heq

/-- Classical negation on `Prop` as an involutive lattice negator. -/
noncomputable def LatticeNegator.propNot : LatticeNegator Prop where
  toFun := Not
  antitone' _ _ h np p := np (h p)
  map_bot' := propext ⟨fun _ ↦ trivial, fun _ h ↦ h⟩
  map_top' := propext ⟨fun h ↦ h trivial, fun h _ ↦ h⟩

/-- `LatticeNegator.propNot` is involutive. -/
lemma LatticeNegator.isInvolutive_propNot : LatticeNegator.propNot.IsInvolutive := fun _ ↦
  propext not_not

/-- Conjunction on `Prop` as an overlap map. -/
def OverlapMap.propInf : OverlapMap Prop :=
  OverlapMap.ofFramePrimeBot Prop fun a b h ↦ by
    classical by_cases ha : a <;> by_cases hb : b <;> simp_all

/-- Disjunction on `Prop` as a grouping map. -/
def GroupingMap.propSup : GroupingMap Prop :=
  GroupingMap.ofCoframeCoprimeTop Prop fun a b h ↦ by
    classical by_cases ha : a <;> by_cases hb : b <;> simp_all

end ConcreteInstances
