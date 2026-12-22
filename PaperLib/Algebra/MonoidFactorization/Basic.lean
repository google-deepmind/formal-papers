module

public import PaperLib.Algebra.AffineMonoid.Basic
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Data.NNRat.Defs

import PaperLib.Algebra.Group.Equiv.FinsuppAut
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFounded

/-!
# Atomic Monoids, Factorization Sets, Length Sets, and Factorization Classes

This module develops the foundational arithmetic theory of additive commutative monoids under
standard Lean axioms: additive atoms (`AddIrreducible`) and their behavior under unit reduction
`ReducedAddMonoid`, the free commutative monoid of additive factorizations
`PaperLib.AddCommMonoid.AddFactorization M`, factorization sets `addFactorizationsOf` and length
sets `addFactorizationLengths`, the seven classical factorization classes
(`PaperLib.IsAtomicAddMonoid`, `PaperLib.IsAntimatterAddMonoid`, `PaperLib.IsACCPAddMonoid`,
`PaperLib.IsBoundedFactorizationAddMonoid`, `PaperLib.IsFiniteFactorizationAddMonoid`,
`PaperLib.IsHalfFactorialAddMonoid`, `PaperLib.IsUniqueFactorizationAddMonoid`), isomorphism and
reduction invariance, group and free-monoid instances, and concrete `[Nontrivial]` witnesses
(`ℕ`, `ℤ`, and `ℚ≥0`).

## Main declarations

- `PaperLib.AddCommMonoid.addAtomSet`,
  `PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits`,
  `PaperLib.AddCommMonoid.addIrreducible_toReduced_iff`,
  `PaperLib.AddCommMonoid.addAtomSet_eq_empty_of_forall_isAddUnit`: additive atoms and
  unit-reduction transport.
- `PaperLib.AddCommMonoid.AddFactorization`, `PaperLib.AddCommMonoid.addFactorizationMap`,
  `PaperLib.AddCommMonoid.addFactorizationMap_eq_zero_iff`,
  `PaperLib.AddCommMonoid.addFactorizationLength`, `PaperLib.AddCommMonoid.addFactorizationsOf`,
  `PaperLib.AddCommMonoid.addFactorizationLengths`, `PaperLib.IsAddUnit.addFactorizationsOf_eq`,
  `PaperLib.IsAddUnit.addFactorizationLengths_eq`, `PaperLib.addFactorizationsOf_zero`,
  `PaperLib.addFactorizationLengths_zero`, `PaperLib.pos_of_mem_addFactorizationLengths`,
  `PaperLib.add_mem_addFactorizationsOf_add`, `PaperLib.add_mem_addFactorizationLengths_add`,
  `PaperLib.AddIrreducible.addFactorizationsOf_eq`,
  `PaperLib.AddIrreducible.addFactorizationLengths_eq`:
  the free commutative monoid of factorizations, evaluation map, length homomorphism, and
  factorization and length sets.
- `PaperLib.IsAtomicAddMonoid`, `PaperLib.IsAntimatterAddMonoid`, `PaperLib.IsACCPAddMonoid`,
  `PaperLib.IsBoundedFactorizationAddMonoid`, `PaperLib.IsFiniteFactorizationAddMonoid`,
  `PaperLib.IsHalfFactorialAddMonoid`, `PaperLib.IsUniqueFactorizationAddMonoid`: the seven
  factorization property classes, with `PaperLib.isACCPAddMonoid_iff_not_exists_strict_chain`,
  `PaperLib.isACCPAddMonoid_iff_not_exists_strict_dvd_chain`,
  `PaperLib.isACCPAddMonoid_iff_principal_ideal_acc`, and
  `PaperLib.IsUniqueFactorizationAddMonoid.existsUnique_factorization`.
- `PaperLib.AddEquiv.addFactorizationEquiv`, `PaperLib.AddEquiv.isAtomicAddMonoid_iff`,
  `PaperLib.AddEquiv.isAntimatterAddMonoid_iff`, `PaperLib.AddEquiv.isACCPAddMonoid_iff`,
  `PaperLib.AddEquiv.isBoundedFactorizationAddMonoid_iff`,
  `PaperLib.AddEquiv.isFiniteFactorizationAddMonoid_iff`,
  `PaperLib.AddEquiv.isHalfFactorialAddMonoid_iff`,
  `PaperLib.AddEquiv.isUniqueFactorizationAddMonoid_iff`: isomorphism invariance.
- `PaperLib.reducedAddMonoid_isAtomicAddMonoid_iff`,
  `PaperLib.reducedAddMonoid_isAntimatterAddMonoid_iff`,
  `PaperLib.reducedAddMonoid_isACCPAddMonoid_iff`,
  `PaperLib.reducedAddMonoid_isBoundedFactorizationAddMonoid_iff`,
  `PaperLib.reducedAddMonoid_isFiniteFactorizationAddMonoid_iff`,
  `PaperLib.reducedAddMonoid_isHalfFactorialAddMonoid_iff`,
  `PaperLib.reducedAddMonoid_isUniqueFactorizationAddMonoid_iff`: reduction invariance.
- `PaperLib.AddCommGroup.instIsUniqueFactorizationAddMonoid`,
  `PaperLib.AddCommGroup.instIsAntimatterAddMonoid`,
  `PaperLib.Finsupp.instIsUniqueFactorizationAddMonoid`: factorization classes for additive abelian
  groups and free commutative monoids `ι →₀ ℕ`.
- `PaperLib.Nat.instIsUniqueFactorizationAddMonoid`, `PaperLib.Int.isUniqueFactorizationAddMonoid`,
  `PaperLib.Int.isAntimatterAddMonoid`, `PaperLib.NNRat.instIsAntimatterAddMonoid`,
  `PaperLib.NNRat.not_isAtomicAddMonoid`: concrete `[Nontrivial]` positive and negative witnesses.

## References

- A. Geroldinger, F. Halter-Koch, *Non-Unique Factorizations*, Chapman and Hall/CRC, 2006,
  `doi:10.1201/9781420003208`.
- D. D. Anderson, D. F. Anderson, M. Zafrullah, *Factorization in integral domains*,
  J. Pure Appl. Algebra 69 (1990), 1–19, `doi:10.1016/0022-4049(90)90074-r`.
- F. Halter-Koch, *Finiteness theorems for factorizations*, Semigroup Forum 44 (1992), 112–117,
  `doi:10.1007/bf02574329`.
-/

public section

open Function
open _root_.AddCommMonoid
open scoped NNRat

namespace PaperLib

/-! ### Additive Atoms and Unit Reduction -/

namespace AddCommMonoid

section Atoms

/-- The set of additive atoms (`AddIrreducible` elements) of an additive commutative monoid `M`. -/
def addAtomSet (M : Type*) [AddCommMonoid M] : Set M :=
  {a : M | AddIrreducible a}

/-- Definitional unfolding of `addAtomSet`. -/
lemma addAtomSet_def (M : Type*) [AddCommMonoid M] :
    addAtomSet M = {a : M | AddIrreducible a} := by
  rfl

variable {M : Type*} [AddCommMonoid M]

/-- An element belongs to `addAtomSet M` if and only if it is additively irreducible. -/
@[simp, grind =]
lemma mem_addAtomSet_iff {a : M} : a ∈ addAtomSet M ↔ AddIrreducible a := by
  rfl

/-- In a pointed additive commutative monoid (`Subsingleton (AddUnits M)`), `AddIrreducible x`
means `x ≠ 0` and every sum `x = a + b` has `a = 0` or `b = 0`. -/
theorem addIrreducible_iff_of_subsingleton_addUnits [Subsingleton (AddUnits M)] {x : M} :
    AddIrreducible x ↔ x ≠ 0 ∧ ∀ a b : M, x = a + b → a = 0 ∨ b = 0 := by
  rw [addIrreducible_iff, isAddUnit_iff_eq_zero]
  refine and_congr_right' ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · simpa only [isAddUnit_iff_eq_zero] using h hab
  · simpa only [isAddUnit_iff_eq_zero] using h a b hab

/-- If every element of `M` is an additive unit, then `addAtomSet M = ∅`. -/
theorem addAtomSet_eq_empty_of_forall_isAddUnit (h : ∀ x : M, IsAddUnit x) :
    addAtomSet M = ∅ := by
  ext a
  simp [mem_addAtomSet_iff, addIrreducible_iff, h a]

/-- In any additive commutative monoid `M`, an element `a : M` is additively irreducible if and
only if its reduced image `toReduced a` is additively irreducible in `ReducedAddMonoid M`. -/
theorem addIrreducible_toReduced_iff {a : M} :
    AddIrreducible (toReduced a) ↔ AddIrreducible a := by
  rw [addIrreducible_iff_of_subsingleton_addUnits, addIrreducible_iff,
    ne_eq, toReduced_eq_zero_iff]
  refine and_congr_right fun ha ↦ ?_
  constructor
  · intro h x y hxy
    have hsum : toReduced a = toReduced x + toReduced y := by
      rw [← map_add, hxy]
    rcases h (toReduced x) (toReduced y) hsum with hx0 | hy0
    · exact Or.inl (toReduced_eq_zero_iff.mp hx0)
    · exact Or.inr (toReduced_eq_zero_iff.mp hy0)
  · intro h u v huv
    obtain ⟨x, rfl⟩ := toReduced_surjective u
    obtain ⟨y, rfl⟩ := toReduced_surjective v
    rw [← map_add, toReduced_eq_iff] at huv
    obtain ⟨w, hw⟩ := huv
    have hdec : a = x + (y + (-w : AddUnits M)) := by
      have hw' : a + (w : M) + (-w : AddUnits M) = (x + y) + (-w : AddUnits M) := by
        rw [hw]
      rw [add_assoc a (w : M) ((-w : AddUnits M) : M), AddUnits.add_neg, add_zero] at hw'
      rw [hw', add_assoc]
    rcases h hdec with hx | hyw
    · exact Or.inl (toReduced_eq_zero_iff.mpr hx)
    · have hy : IsAddUnit y := (IsAddUnit.add_iff.mp hyw).1
      exact Or.inr (toReduced_eq_zero_iff.mpr hy)

end Atoms

end AddCommMonoid

/-! ### Free Commutative Monoid of Additive Factorizations -/

namespace AddCommMonoid

section Factorizations

variable (M : Type*) [AddCommMonoid M]

/-- The free additive commutative monoid `{a : ReducedAddMonoid M // AddIrreducible a} →₀ ℕ` of
formal additive factorizations over the reduced atoms of `M`. -/
abbrev AddFactorization : Type _ :=
  {a : ReducedAddMonoid M // AddIrreducible a} →₀ ℕ

/-- The canonical evaluation homomorphism `AddFactorization M →+ ReducedAddMonoid M` summing
each reduced atom with its multiplicity. -/
noncomputable def addFactorizationMap : AddFactorization M →+ ReducedAddMonoid M where
  toFun z := z.sum fun a n ↦ n • (a : ReducedAddMonoid M)
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ zero_nsmul _) (fun _ ↦ add_nsmul _)

variable {M}

/-- Evaluation formula for `addFactorizationMap`. -/
@[grind =]
lemma addFactorizationMap_apply (z : AddFactorization M) :
    addFactorizationMap M z = z.sum fun a n ↦ n • (a : ReducedAddMonoid M) := by
  rfl

/-- `addFactorizationMap` sends `Finsupp.single a n` to `n • a`. -/
@[simp]
lemma addFactorizationMap_single (a : {a : ReducedAddMonoid M // AddIrreducible a}) (n : ℕ) :
    addFactorizationMap M (Finsupp.single a n) = n • (a : ReducedAddMonoid M) := by
  rw [addFactorizationMap_apply]
  exact Finsupp.sum_single_index (zero_nsmul (a : ReducedAddMonoid M))

variable (M)

/-- The factorization length homomorphism `AddFactorization M →+ ℕ` counting total multiplicity
of reduced atoms. -/
noncomputable def addFactorizationLength : AddFactorization M →+ ℕ where
  toFun z := z.sum fun _ n ↦ n
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

variable {M}

/-- Evaluation formula for `addFactorizationLength`. -/
@[grind =]
lemma addFactorizationLength_apply (z : AddFactorization M) :
    addFactorizationLength M z = z.sum fun _ n ↦ n := by
  rfl

/-- `addFactorizationLength` sends `Finsupp.single a n` to `n`. -/
@[simp]
lemma addFactorizationLength_single (a : {a : ReducedAddMonoid M // AddIrreducible a}) (n : ℕ) :
    addFactorizationLength M (Finsupp.single a n) = n := by
  rw [addFactorizationLength_apply, Finsupp.sum_single_index rfl]

/-- A formal factorization `z : AddFactorization M` has length `0` if and only if `z = 0`. -/
@[simp, grind =]
lemma addFactorizationLength_eq_zero_iff {z : AddFactorization M} :
    addFactorizationLength M z = 0 ↔ z = 0 := by
  rw [addFactorizationLength_apply, Finsupp.sum, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext a
    by_cases ha : a ∈ z.support
    · exact h a ha
    · exact Finsupp.notMem_support_iff.mp ha
  · rintro rfl a ha
    simp at ha

/-- The set of additive factorizations of `x : M`, consisting of all `z : AddFactorization M`
whose image under `addFactorizationMap` equals `toReduced x`. -/
def addFactorizationsOf (x : M) : Set (AddFactorization M) :=
  {z : AddFactorization M | addFactorizationMap M z = toReduced x}

/-- Definitional unfolding of `addFactorizationsOf`. -/
lemma addFactorizationsOf_def (x : M) :
    addFactorizationsOf x = {z : AddFactorization M | addFactorizationMap M z = toReduced x} := by
  rfl

/-- Membership criterion for `addFactorizationsOf x`. -/
@[simp, grind =]
lemma mem_addFactorizationsOf_iff {x : M} {z : AddFactorization M} :
    z ∈ addFactorizationsOf x ↔ addFactorizationMap M z = toReduced x := by
  rfl

/-- The set of factorization lengths of `x : M`. -/
noncomputable def addFactorizationLengths (x : M) : Set ℕ :=
  addFactorizationLength M '' addFactorizationsOf x

/-- Definitional unfolding of `addFactorizationLengths`. -/
lemma addFactorizationLengths_def (x : M) :
    addFactorizationLengths x = addFactorizationLength M '' addFactorizationsOf x := by
  rfl

/-- Membership criterion for `addFactorizationLengths x`. -/
@[grind =]
lemma mem_addFactorizationLengths_iff {x : M} {n : ℕ} :
    n ∈ addFactorizationLengths x ↔
      ∃ z ∈ addFactorizationsOf x, addFactorizationLength M z = n := by
  rfl

/-- A formal factorization `z : AddFactorization M` evaluates to `0` under `addFactorizationMap`
if and only if `z = 0`. -/
@[simp, grind =]
theorem addFactorizationMap_eq_zero_iff (z : AddFactorization M) :
    addFactorizationMap M z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    ext a
    by_contra hza
    have ha_supp : a ∈ z.support := Finsupp.mem_support_iff.mpr hza
    have hsplit :
        z.sum (fun b n ↦ n • (b : ReducedAddMonoid M)) =
          z a • (a : ReducedAddMonoid M) +
            (z.erase a).sum (fun b n ↦ n • (b : ReducedAddMonoid M)) :=
      (Finsupp.add_sum_erase z a _ ha_supp).symm
    rw [addFactorizationMap_apply] at hz
    rw [hz] at hsplit
    have hunit : IsAddUnit (z a • (a : ReducedAddMonoid M)) :=
      (IsAddUnit.add_iff.mp (hsplit ▸ isAddUnit_zero)).1
    have hza_pos : ∃ k : ℕ, z a = k + 1 := Nat.exists_eq_succ_of_ne_zero hza
    obtain ⟨k, hk⟩ := hza_pos
    rw [hk, succ_nsmul'] at hunit
    exact a.property.not_isAddUnit (IsAddUnit.add_iff.mp hunit).1
  · rintro rfl
    exact map_zero _

end Factorizations

end AddCommMonoid

section UnitAndAtomFactorizations

open _root_.PaperLib.AddCommMonoid

variable {M : Type*} [AddCommMonoid M]

/-- An additive unit `u : M` has the unique empty factorization `0`. -/
theorem IsAddUnit.addFactorizationsOf_eq {u : M} (hu : IsAddUnit u) :
    addFactorizationsOf u = {0} := by
  ext z
  simp only [mem_addFactorizationsOf_iff, Set.mem_singleton_iff,
    toReduced_eq_zero_iff.mpr hu, addFactorizationMap_eq_zero_iff]

/-- An additive unit `u : M` has length set `{0}`. -/
theorem IsAddUnit.addFactorizationLengths_eq {u : M} (hu : IsAddUnit u) :
    addFactorizationLengths u = {0} := by
  simp [addFactorizationLengths_def, IsAddUnit.addFactorizationsOf_eq hu]

/-- The additive identity `0 : M` has the unique empty factorization `0`. -/
theorem addFactorizationsOf_zero : addFactorizationsOf (0 : M) = {0} :=
  IsAddUnit.addFactorizationsOf_eq isAddUnit_zero

/-- The additive identity `0 : M` has length set `{0}`. -/
theorem addFactorizationLengths_zero : addFactorizationLengths (0 : M) = {0} :=
  IsAddUnit.addFactorizationLengths_eq isAddUnit_zero

/-- Any factorization length of a non-unit `x : M` is strictly positive. -/
theorem pos_of_mem_addFactorizationLengths {x : M} (hx : ¬ IsAddUnit x) {n : ℕ}
    (hn : n ∈ addFactorizationLengths x) : 0 < n := by
  obtain ⟨z, hz, rfl⟩ := hn
  refine Nat.pos_of_ne_zero fun hz0 ↦ hx ?_
  have hz_eq : z = 0 := addFactorizationLength_eq_zero_iff.mp hz0
  rw [mem_addFactorizationsOf_iff, hz_eq, map_zero, eq_comm, toReduced_eq_zero_iff] at hz
  exact hz

/-- Factorizations combine additively under `+`. -/
theorem add_mem_addFactorizationsOf_add {x y : M} {zx zy : AddFactorization M}
    (hx : zx ∈ addFactorizationsOf x) (hy : zy ∈ addFactorizationsOf y) :
    zx + zy ∈ addFactorizationsOf (x + y) := by
  rw [mem_addFactorizationsOf_iff] at hx hy ⊢
  rw [map_add, map_add, hx, hy]

/-- Factorization lengths combine additively under `+`. -/
theorem add_mem_addFactorizationLengths_add {x y : M} {m n : ℕ}
    (hm : m ∈ addFactorizationLengths x) (hn : n ∈ addFactorizationLengths y) :
    m + n ∈ addFactorizationLengths (x + y) := by
  obtain ⟨zx, hzx, rfl⟩ := hm
  obtain ⟨zy, hzy, rfl⟩ := hn
  exact ⟨zx + zy, add_mem_addFactorizationsOf_add hzx hzy, map_add _ _ _⟩

/-- An atom `x : M` admits the unique factorization `Finsupp.single ⟨toReduced x, ...⟩ 1`. -/
theorem AddIrreducible.addFactorizationsOf_eq {x : M} (hx : AddIrreducible x) :
    addFactorizationsOf x =
      {Finsupp.single ⟨toReduced x, addIrreducible_toReduced_iff.mpr hx⟩ 1} := by
  have hx_red : AddIrreducible (toReduced x) := addIrreducible_toReduced_iff.mpr hx
  ext z
  rw [mem_addFactorizationsOf_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    have hlen : addFactorizationLength M z ≠ 0 := by
      intro h0
      have hz0 : z = 0 := addFactorizationLength_eq_zero_iff.mp h0
      rw [hz0, map_zero, eq_comm, toReduced_eq_zero_iff] at hz
      exact hx.not_isAddUnit hz
    have hsupp : z.support.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hz0 : z = 0 := Finsupp.support_eq_empty.mp hne
      exact hlen (addFactorizationLength_eq_zero_iff.mpr hz0)
    obtain ⟨a, ha_supp⟩ := hsupp
    have hza_ne : z a ≠ 0 := Finsupp.mem_support_iff.mp ha_supp
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hza_ne
    have hsplit :
        toReduced x = (a : ReducedAddMonoid M) +
          (k • (a : ReducedAddMonoid M) +
            (z.erase a).sum fun b n ↦ n • (b : ReducedAddMonoid M)) := by
      have hs := (Finsupp.add_sum_erase z a (fun b n ↦ n • (b : ReducedAddMonoid M)) ha_supp).symm
      rw [← addFactorizationMap_apply, hz] at hs
      rw [hs, hk, succ_nsmul', add_assoc]
    rcases hx_red.isAddUnit_or_isAddUnit hsplit with ha_u | hrem_u
    · exact absurd ha_u a.property.not_isAddUnit
    · have ha_u_eq : (a : ReducedAddMonoid M) = toReduced x := by
        rw [isAddUnit_iff_eq_zero] at hrem_u
        rw [hsplit, hrem_u, add_zero]
      have ha_eq : a = ⟨toReduced x, hx_red⟩ := Subtype.ext ha_u_eq
      have hrem_zero :
          k • (a : ReducedAddMonoid M) +
            (z.erase a).sum (fun b n ↦ n • (b : ReducedAddMonoid M)) = 0 :=
        isAddUnit_iff_eq_zero.mp hrem_u
      have hk0 : k = 0 := by
        by_contra hk_ne
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
        rw [hm, succ_nsmul', add_assoc] at hrem_zero
        exact a.property.not_isAddUnit (IsAddUnit.add_iff.mp (hrem_zero ▸ isAddUnit_zero)).1
      have herase0 :
          addFactorizationMap M (z.erase a) = 0 := by
        rw [addFactorizationMap_apply]
        simpa [hk0] using hrem_zero
      have hze : z.erase a = 0 := (addFactorizationMap_eq_zero_iff (z.erase a)).mp herase0
      ext b
      by_cases hba : b = a
      · subst b
        have hza1 : z a = 1 := by rw [hk, hk0]
        rw [← ha_eq, Finsupp.single_eq_same]
        exact hza1
      · have hzb : z b = (z.erase a) b := (Finsupp.erase_ne hba).symm
        rw [hzb, hze, FunLike.coe_zero, Pi.zero_apply,
          Finsupp.single_eq_of_ne (fun h ↦ hba (h.trans ha_eq.symm))]
  · rintro rfl
    simp

/-- Every atom `x : M` has length set `{1}`. -/
theorem AddIrreducible.addFactorizationLengths_eq {x : M} (hx : AddIrreducible x) :
    addFactorizationLengths x = {1} := by
  simp [addFactorizationLengths_def, AddIrreducible.addFactorizationsOf_eq hx]

end UnitAndAtomFactorizations

/-! ### The Seven Factorization Classes -/

section Classes

open _root_.PaperLib.AddCommMonoid

/-- An additive commutative monoid `M` is *atomic* if every additive non-unit admits at least one
additive factorization into reduced atoms. -/
class IsAtomicAddMonoid (M : Type*) [AddCommMonoid M] : Prop where
  /-- Every non-unit element has a nonempty set of additive factorizations. -/
  exists_factorization : ∀ x : M, ¬ IsAddUnit x → (addFactorizationsOf x).Nonempty

/-- Explicit characterization of `IsAtomicAddMonoid M`. -/
theorem isAtomicAddMonoid_iff (M : Type*) [AddCommMonoid M] :
    IsAtomicAddMonoid M ↔ ∀ x : M, ¬ IsAddUnit x → (addFactorizationsOf x).Nonempty :=
  ⟨fun h ↦ h.exists_factorization, fun h ↦ ⟨h⟩⟩

/-- In an atomic additive commutative monoid, every element (including units) has at least one
additive factorization. -/
theorem IsAtomicAddMonoid.addFactorizationsOf_nonempty {M : Type*} [AddCommMonoid M]
    [IsAtomicAddMonoid M] (x : M) : (addFactorizationsOf x).Nonempty := by
  by_cases hx : IsAddUnit x
  · rw [IsAddUnit.addFactorizationsOf_eq hx]
    exact Set.singleton_nonempty 0
  · exact IsAtomicAddMonoid.exists_factorization x hx

/-- In an atomic additive commutative monoid, every element has a nonempty set of factorization
lengths. -/
theorem IsAtomicAddMonoid.addFactorizationLengths_nonempty {M : Type*} [AddCommMonoid M]
    [IsAtomicAddMonoid M] (x : M) : (addFactorizationLengths x).Nonempty :=
  (IsAtomicAddMonoid.addFactorizationsOf_nonempty x).image _

/-- An additive commutative monoid `M` is *antimatter* if it has no additively irreducible
elements. -/
class IsAntimatterAddMonoid (M : Type*) [AddCommMonoid M] : Prop where
  /-- No element of `M` is additively irreducible. -/
  not_addIrreducible : ∀ a : M, ¬ AddIrreducible a

/-- Explicit characterization of `IsAntimatterAddMonoid M`. -/
theorem isAntimatterAddMonoid_iff (M : Type*) [AddCommMonoid M] :
    IsAntimatterAddMonoid M ↔ ∀ a : M, ¬ AddIrreducible a :=
  ⟨fun h ↦ h.not_addIrreducible, fun h ↦ ⟨h⟩⟩

/-- `M` is antimatter if and only if `addAtomSet M = ∅`. -/
theorem eq_empty_addAtomSet_iff (M : Type*) [AddCommMonoid M] :
    addAtomSet M = ∅ ↔ IsAntimatterAddMonoid M := by
  rw [isAntimatterAddMonoid_iff, Set.eq_empty_iff_forall_notMem]
  simp [mem_addAtomSet_iff]

/-- An additive commutative monoid `M` satisfies the *ascending chain condition on principal
ideals* (ACCP) if the strict principal ideal inclusion relation `x + M ⊂neq y + M`, i.e.,
`fun y x ↦ (∃ d, x = y + d) ∧ ¬ ∃ d, y = x + d`, is well-founded. -/
class IsACCPAddMonoid (M : Type*) [AddCommMonoid M] : Prop where
  /-- Well-foundedness of strict principal ideal inclusion `x + M ⊂neq y + M`. -/
  wf_strictPrincipalIdeal :
    WellFounded (fun y x : M ↦ (∃ d : M, x = y + d) ∧ ¬ ∃ d : M, y = x + d)

/-- `IsACCPAddMonoid M` is equivalent to the nonexistence of an infinite strictly ascending
chain of principal ideals `f n + M ⊂neq f (n + 1) + M`. -/
theorem isACCPAddMonoid_iff_not_exists_strict_chain (M : Type*) [AddCommMonoid M] :
    IsACCPAddMonoid M ↔
      ¬ ∃ f : ℕ → M, ∀ n : ℕ,
        (∃ d : M, f n = f (n + 1) + d) ∧ ¬ ∃ d : M, f (n + 1) = f n + d := by
  constructor
  · intro h
    obtain ⟨wf⟩ := h
    rw [wellFounded_iff_isEmpty_descending_chain] at wf
    rintro ⟨f, hf⟩
    exact wf.false ⟨f, hf⟩
  · intro h
    refine ⟨wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨f, hf⟩ ↦ h ⟨f, hf⟩⟩⟩

/-- In a cancellative additive commutative monoid `M`, `IsACCPAddMonoid M` is equivalent to the
nonexistence of an infinite strict divisibility chain `f n = f (n + 1) + d` with
`¬ IsAddUnit d`. -/
theorem isACCPAddMonoid_iff_not_exists_strict_dvd_chain (M : Type*) [AddCommMonoid M]
    [IsCancelAdd M] :
    IsACCPAddMonoid M ↔
      ¬ ∃ f : ℕ → M, ∀ n : ℕ, ∃ d : M, ¬ IsAddUnit d ∧ f n = f (n + 1) + d := by
  rw [isACCPAddMonoid_iff_not_exists_strict_chain]
  refine not_congr (exists_congr fun f ↦ forall_congr' fun n ↦ ?_)
  constructor
  · rintro ⟨⟨d, hd⟩, hnot⟩
    refine ⟨d, fun hdu ↦ hnot ⟨(-hdu.addUnit : AddUnits M), ?_⟩, hd⟩
    calc
      f (n + 1) = f (n + 1) + ((hdu.addUnit : M) + (-hdu.addUnit : AddUnits M)) := by
          rw [AddUnits.add_neg, add_zero]
      _ = (f (n + 1) + d) + (-hdu.addUnit : AddUnits M) := by
          rw [← add_assoc, IsAddUnit.addUnit_spec hdu]
      _ = f n + (-hdu.addUnit : AddUnits M) := by rw [hd]
  · rintro ⟨d, hd, hfd⟩
    refine ⟨⟨d, hfd⟩, fun ⟨e, he⟩ ↦ hd ?_⟩
    have hcancel : f (n + 1) + (d + e) = f (n + 1) + 0 := by
      rw [← add_assoc, ← hfd, ← he, add_zero]
    have hde : d + e = 0 := add_left_cancel hcancel
    exact ⟨⟨d, e, hde, (add_comm d e).symm.trans hde⟩, rfl⟩

/-- In a cancellative additive commutative monoid satisfying ACCP, the strict divisibility
relation `fun y x ↦ ∃ d, ¬ IsAddUnit d ∧ x = y + d` is well-founded. -/
theorem wf_strictDvd_of_isACCPAddMonoid (M : Type*) [AddCommMonoid M] [IsCancelAdd M]
    [IsACCPAddMonoid M] :
    WellFounded (fun y x : M ↦ ∃ d : M, ¬ IsAddUnit d ∧ x = y + d) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  exact ⟨fun ⟨f, hf⟩ ↦ (isACCPAddMonoid_iff_not_exists_strict_dvd_chain M).mp ‹_› ⟨f, hf⟩⟩

/-- In a cancellative additive commutative monoid `M`, `IsACCPAddMonoid M` is equivalent to the
ascending chain condition on principal ideals: every increasing sequence of principal ideals
`f n + M ⊆ f (n + 1) + M` stabilizes up to additive units. -/
theorem isACCPAddMonoid_iff_principal_ideal_acc (M : Type*) [AddCommMonoid M] [IsCancelAdd M] :
    IsACCPAddMonoid M ↔
      ∀ f : ℕ → M, (∀ n : ℕ, ∃ d : M, f n = f (n + 1) + d) →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ u : AddUnits M, f n = f N + (u : M) := by
  rw [isACCPAddMonoid_iff_not_exists_strict_dvd_chain]
  constructor
  · intro h f hf
    by_contra hnot
    push Not at hnot
    have hstep : ∀ N : ℕ, ∃ m : ℕ, N < m ∧ ∃ d : M, ¬ IsAddUnit d ∧ f N = f m + d := by
      intro N
      obtain ⟨n, hnN, hnu⟩ := hnot N
      have hlt : N < n := by
        refine lt_of_le_of_ne hnN ?_
        rintro rfl
        exact hnu 0 (add_zero _).symm
      have hdiff : ∀ a b : ℕ, a ≤ b → ∃ d : M, f a = f b + d := by
        intro a b hab
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction k with
        | zero => exact ⟨0, (add_zero _).symm⟩
        | succ k ih =>
          obtain ⟨d₁, hd₁⟩ := ih (Nat.le_add_right a k)
          obtain ⟨d₂, hd₂⟩ := hf (a + k)
          refine ⟨d₂ + d₁, ?_⟩
          rw [hd₁, hd₂, add_assoc]
          rfl
      obtain ⟨d, hd⟩ := hdiff N n hlt.le
      refine ⟨n, hlt, d, fun hdu ↦ ?_, hd⟩
      refine hnu (-hdu.addUnit) ?_
      calc
        f n = f n + ((hdu.addUnit : M) + (-hdu.addUnit : AddUnits M)) := by
            rw [AddUnits.add_neg, add_zero]
        _ = (f n + (hdu.addUnit : M)) + (-hdu.addUnit : AddUnits M) := (add_assoc _ _ _).symm
        _ = (f n + d) + (-hdu.addUnit : AddUnits M) := by rw [IsAddUnit.addUnit_spec hdu]
        _ = f N + (-hdu.addUnit : AddUnits M) := by rw [hd]
    let g : ℕ → ℕ := Nat.rec 0 (fun _ k ↦ Classical.choose (hstep k))
    have hg : ∀ k : ℕ, ∃ d : M, ¬ IsAddUnit d ∧ f (g k) = f (g (k + 1)) + d :=
      fun k ↦ (Classical.choose_spec (hstep (g k))).2
    exact h ⟨fun k ↦ f (g k), hg⟩
  · intro h ⟨f, hf⟩
    obtain ⟨N, hN⟩ := h f (fun n ↦ let ⟨d, _, hd⟩ := hf n; ⟨d, hd⟩)
    obtain ⟨d, hd_nu, hfd⟩ := hf N
    obtain ⟨u, hu⟩ := hN (N + 1) (Nat.le_succ N)
    have hcancel : f (N + 1) + d = f (N + 1) + (-(u : AddUnits M) : AddUnits M) := by
      calc
        f (N + 1) + d = f N := hfd.symm
        _ = f N + ((u : M) + (-(u : AddUnits M) : AddUnits M)) := by
            rw [AddUnits.add_neg, add_zero]
        _ = (f N + (u : M)) + (-(u : AddUnits M) : AddUnits M) := (add_assoc _ _ _).symm
        _ = f (N + 1) + (-(u : AddUnits M) : AddUnits M) := by rw [← hu]
    have hd_unit : IsAddUnit d := by
      rw [add_left_cancel hcancel]
      exact AddUnits.isAddUnit _
    exact hd_nu hd_unit

/-- An additive commutative monoid `M` is a *bounded factorization monoid* (BFM) if it is atomic
and every element has a finite set of factorization lengths. -/
class IsBoundedFactorizationAddMonoid (M : Type*) [AddCommMonoid M] : Prop
    extends IsAtomicAddMonoid M where
  /-- Every element has finitely many factorization lengths. -/
  finite_lengths : ∀ x : M, (addFactorizationLengths x).Finite

/-- Explicit characterization of `IsBoundedFactorizationAddMonoid M`. -/
theorem isBoundedFactorizationAddMonoid_iff (M : Type*) [AddCommMonoid M] :
    IsBoundedFactorizationAddMonoid M ↔
      IsAtomicAddMonoid M ∧ ∀ x : M, (addFactorizationLengths x).Finite :=
  ⟨fun h ↦ ⟨h.toIsAtomicAddMonoid, h.finite_lengths⟩, fun ⟨_, h⟩ ↦ ⟨h⟩⟩

/-- An additive commutative monoid `M` is a *finite factorization monoid* (FFM) if it is atomic
and every element has finitely many additive factorizations. -/
class IsFiniteFactorizationAddMonoid (M : Type*) [AddCommMonoid M] : Prop
    extends IsAtomicAddMonoid M where
  /-- Every element has finitely many additive factorizations. -/
  finite_factorizations : ∀ x : M, (addFactorizationsOf x).Finite

/-- Explicit characterization of `IsFiniteFactorizationAddMonoid M`. -/
theorem isFiniteFactorizationAddMonoid_iff (M : Type*) [AddCommMonoid M] :
    IsFiniteFactorizationAddMonoid M ↔
      IsAtomicAddMonoid M ∧ ∀ x : M, (addFactorizationsOf x).Finite :=
  ⟨fun h ↦ ⟨h.toIsAtomicAddMonoid, h.finite_factorizations⟩, fun ⟨_, h⟩ ↦ ⟨h⟩⟩

/-- An additive commutative monoid `M` is a *half-factorial monoid* (HFM) if it is atomic and
all additive factorizations of any given element have the same length. -/
class IsHalfFactorialAddMonoid (M : Type*) [AddCommMonoid M] : Prop
    extends IsAtomicAddMonoid M where
  /-- Every element has at most one factorization length. -/
  subsingleton_lengths : ∀ x : M, (addFactorizationLengths x).Subsingleton

/-- Explicit characterization of `IsHalfFactorialAddMonoid M`. -/
theorem isHalfFactorialAddMonoid_iff (M : Type*) [AddCommMonoid M] :
    IsHalfFactorialAddMonoid M ↔
      IsAtomicAddMonoid M ∧ ∀ x : M, (addFactorizationLengths x).Subsingleton :=
  ⟨fun h ↦ ⟨h.toIsAtomicAddMonoid, h.subsingleton_lengths⟩, fun ⟨_, h⟩ ↦ ⟨h⟩⟩

/-- An additive commutative monoid `M` is a *unique factorization monoid* (UFM) if it is atomic
and every element has at most one additive factorization. -/
class IsUniqueFactorizationAddMonoid (M : Type*) [AddCommMonoid M] : Prop
    extends IsAtomicAddMonoid M where
  /-- Every element has at most one additive factorization. -/
  subsingleton_factorizations : ∀ x : M, (addFactorizationsOf x).Subsingleton

/-- Explicit characterization of `IsUniqueFactorizationAddMonoid M`. -/
theorem isUniqueFactorizationAddMonoid_iff (M : Type*) [AddCommMonoid M] :
    IsUniqueFactorizationAddMonoid M ↔
      IsAtomicAddMonoid M ∧ ∀ x : M, (addFactorizationsOf x).Subsingleton :=
  ⟨fun h ↦ ⟨h.toIsAtomicAddMonoid, h.subsingleton_factorizations⟩, fun ⟨_, h⟩ ↦ ⟨h⟩⟩

/-- In a unique factorization additive monoid, every element admits a unique additive
factorization. -/
theorem IsUniqueFactorizationAddMonoid.existsUnique_factorization {M : Type*} [AddCommMonoid M]
    [IsUniqueFactorizationAddMonoid M] (x : M) :
    ∃! z : AddFactorization M, z ∈ addFactorizationsOf x :=
  let ⟨z, hz⟩ := IsAtomicAddMonoid.addFactorizationsOf_nonempty x
  ⟨z, hz, fun _ hw ↦ IsUniqueFactorizationAddMonoid.subsingleton_factorizations x hw hz⟩

end Classes

/-! ### Isomorphism and Reduction Invariance -/

section EquivAndReduction

open _root_.PaperLib.AddCommMonoid

namespace AddEquiv

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- An additive equivalence `e : M ≃+ N` induces an additive equivalence between the reduced unit
quotients `ReducedAddMonoid M ≃+ ReducedAddMonoid N`. -/
def toReducedAddEquiv (e : M ≃+ N) : ReducedAddMonoid M ≃+ ReducedAddMonoid N :=
  let fwdHom : M →+ ReducedAddMonoid N := toReduced.comp e.toAddMonoidHom
  let invHom : N →+ ReducedAddMonoid M := toReduced.comp e.symm.toAddMonoidHom
  let fwd : ReducedAddMonoid M →+ ReducedAddMonoid N :=
    (unitAddCon M).lift fwdHom fun a b hab ↦ by
      obtain ⟨u, hu⟩ := unitAddCon_rel.mp hab
      change toReduced (e a) = toReduced (e b)
      rw [toReduced_eq_iff]
      refine ⟨AddUnits.map e.toAddMonoidHom u, ?_⟩
      rw [AddUnits.coe_map, AddEquiv.coe_toAddMonoidHom, ← map_add, hu]
  let inv : ReducedAddMonoid N →+ ReducedAddMonoid M :=
    (unitAddCon N).lift invHom fun a b hab ↦ by
      obtain ⟨u, hu⟩ := unitAddCon_rel.mp hab
      change toReduced (e.symm a) = toReduced (e.symm b)
      rw [toReduced_eq_iff]
      refine ⟨AddUnits.map e.symm.toAddMonoidHom u, ?_⟩
      rw [AddUnits.coe_map, AddEquiv.coe_toAddMonoidHom, ← map_add, hu]
  AddMonoidHom.toAddEquiv fwd inv
    (AddMonoidHom.ext fun x ↦ by
      induction x using ReducedAddMonoid.induction_on with
      | h a =>
        change inv (fwd (toReduced a)) = toReduced a
        have h1 : fwd (toReduced a) = toReduced (e a) := rfl
        have h2 : inv (toReduced (e a)) = toReduced (e.symm (e a)) := rfl
        rw [h1, h2, e.symm_apply_apply])
    (AddMonoidHom.ext fun y ↦ by
      induction y using ReducedAddMonoid.induction_on with
      | h b =>
        change fwd (inv (toReduced b)) = toReduced b
        have h1 : inv (toReduced b) = toReduced (e.symm b) := rfl
        have h2 : fwd (toReduced (e.symm b)) = toReduced (e (e.symm b)) := rfl
        rw [h1, h2, e.apply_symm_apply])

/-- Evaluation of `PaperLib.AddEquiv.toReducedAddEquiv e` on `toReduced a`. -/
@[simp, grind =]
lemma toReducedAddEquiv_toReduced (e : M ≃+ N) (a : M) :
    toReducedAddEquiv e (toReduced a) = toReduced (e a) := by
  rfl

/-- Evaluation of `(PaperLib.AddEquiv.toReducedAddEquiv e).symm` on `toReduced b`. -/
@[simp, grind =]
lemma toReducedAddEquiv_symm_toReduced (e : M ≃+ N) (b : N) :
    (toReducedAddEquiv e).symm (toReduced b) = toReduced (e.symm b) := by
  rfl

/-- An additive equivalence `e : M ≃+ N` induces a bijection between the reduced atoms of `M`
and the reduced atoms of `N`. -/
def addIrreducibleReducedEquiv (e : M ≃+ N) :
    {a : ReducedAddMonoid M // AddIrreducible a} ≃
      {b : ReducedAddMonoid N // AddIrreducible b} where
  toFun a := ⟨toReducedAddEquiv e a.val, a.property.map (toReducedAddEquiv e)⟩
  invFun b := ⟨(toReducedAddEquiv e).symm b.val, b.property.map (toReducedAddEquiv e).symm⟩
  left_inv a := Subtype.ext ((toReducedAddEquiv e).symm_apply_apply a.val)
  right_inv b := Subtype.ext ((toReducedAddEquiv e).apply_symm_apply b.val)

/-- Evaluation of `PaperLib.AddEquiv.addIrreducibleReducedEquiv e`. -/
@[simp, grind =]
lemma coe_addIrreducibleReducedEquiv (e : M ≃+ N)
    (a : {a : ReducedAddMonoid M // AddIrreducible a}) :
    ((addIrreducibleReducedEquiv e a : {b : ReducedAddMonoid N // AddIrreducible b}) :
      ReducedAddMonoid N) = toReducedAddEquiv e a.val := by
  rfl

/-- An additive equivalence `e : M ≃+ N` induces an additive equivalence between factorization
monoids `AddFactorization M ≃+ AddFactorization N`. -/
def addFactorizationEquiv (e : M ≃+ N) : AddFactorization M ≃+ AddFactorization N :=
  Finsupp.domCongr (addIrreducibleReducedEquiv e)

private lemma addFactorizationEquiv_single (e : M ≃+ N)
    (a : {a : ReducedAddMonoid M // AddIrreducible a}) (n : ℕ) :
    addFactorizationEquiv e (Finsupp.single a n) =
      Finsupp.single (addIrreducibleReducedEquiv e a) n :=
  PaperLib.Finsupp.domCongr_single (addIrreducibleReducedEquiv e) a n

/-- `addFactorizationEquiv e` intertwines `addFactorizationMap` and `toReducedAddEquiv`. -/
theorem addFactorizationMap_addFactorizationEquiv (e : M ≃+ N) (z : AddFactorization M) :
    addFactorizationMap N (addFactorizationEquiv e z) =
      toReducedAddEquiv e (addFactorizationMap M z) := by
  refine z.induction ?_ ?_
  · rw [map_zero, map_zero]
    exact (map_zero (toReducedAddEquiv e)).symm
  · intro a n f _ _ ih
    rw [map_add, map_add, addFactorizationEquiv_single,
      addFactorizationMap_single, coe_addIrreducibleReducedEquiv, ih]
    change n • toReducedAddEquiv e a.val + toReducedAddEquiv e (addFactorizationMap M f) =
      toReducedAddEquiv e (addFactorizationMap M (Finsupp.single a n + f))
    rw [map_add, addFactorizationMap_single, map_add, map_nsmul]

/-- `addFactorizationEquiv e` preserves `addFactorizationLength`. -/
@[simp, grind =]
theorem addFactorizationLength_addFactorizationEquiv (e : M ≃+ N) (z : AddFactorization M) :
    addFactorizationLength N (addFactorizationEquiv e z) = addFactorizationLength M z := by
  refine z.induction ?_ ?_
  · rw [map_zero, map_zero, map_zero]
  · intro a n f _ _ ih
    simp only [map_add, addFactorizationEquiv_single, addFactorizationLength_single, ih]

private theorem mem_addFactorizationsOf_addFactorizationEquiv (e : M ≃+ N) (x : M)
    (z : AddFactorization M) :
    addFactorizationEquiv e z ∈ addFactorizationsOf (e x) ↔ z ∈ addFactorizationsOf x := by
  rw [mem_addFactorizationsOf_iff, mem_addFactorizationsOf_iff,
    addFactorizationMap_addFactorizationEquiv, ← toReducedAddEquiv_toReduced e x,
    (toReducedAddEquiv e).injective.eq_iff]

private theorem addFactorizationsOf_map_equiv (e : M ≃+ N) (x : M) :
    addFactorizationsOf (e x) = addFactorizationEquiv e '' addFactorizationsOf x := by
  ext w
  constructor
  · intro hw
    refine ⟨(addFactorizationEquiv e).symm w, ?_, (addFactorizationEquiv e).apply_symm_apply w⟩
    rw [← mem_addFactorizationsOf_addFactorizationEquiv e x,
      (addFactorizationEquiv e).apply_symm_apply]
    exact hw
  · rintro ⟨z, hz, rfl⟩
    exact (mem_addFactorizationsOf_addFactorizationEquiv e x z).mpr hz

private theorem addFactorizationLengths_map_equiv (e : M ≃+ N) (x : M) :
    addFactorizationLengths (e x) = addFactorizationLengths x := by
  ext n
  simp only [mem_addFactorizationLengths_iff, addFactorizationsOf_map_equiv]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, (addFactorizationLength_addFactorizationEquiv e z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨addFactorizationEquiv e z, ⟨z, hz, rfl⟩,
      addFactorizationLength_addFactorizationEquiv e z⟩

/-- Additive equivalences preserve `IsAtomicAddMonoid`. -/
theorem isAtomicAddMonoid_iff (e : M ≃+ N) :
    IsAtomicAddMonoid M ↔ IsAtomicAddMonoid N := by
  simp only [PaperLib.isAtomicAddMonoid_iff]
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : ¬ IsAddUnit x := fun hx' ↦ hy ((_root_.AddEquiv.isAddUnit_map e).mpr hx')
    rw [addFactorizationsOf_map_equiv]
    exact (h x hx).image _
  · intro h x hx
    have hex : ¬ IsAddUnit (e x) := fun hx' ↦ hx ((_root_.AddEquiv.isAddUnit_map e).mp hx')
    obtain ⟨w, hw⟩ := h (e x) hex
    rw [addFactorizationsOf_map_equiv] at hw
    obtain ⟨z, hz, _⟩ := hw
    exact ⟨z, hz⟩

/-- Additive equivalences preserve `IsAntimatterAddMonoid`. -/
theorem isAntimatterAddMonoid_iff (e : M ≃+ N) :
    IsAntimatterAddMonoid M ↔ IsAntimatterAddMonoid N := by
  simp only [PaperLib.isAntimatterAddMonoid_iff]
  constructor
  · intro h b hb
    exact h (e.symm b) (hb.map e.symm)
  · intro h a ha
    exact h (e a) (ha.map e)

/-- Additive equivalences preserve `IsACCPAddMonoid`. -/
theorem isACCPAddMonoid_iff (e : M ≃+ N) :
    IsACCPAddMonoid M ↔ IsACCPAddMonoid N := by
  simp only [PaperLib.isACCPAddMonoid_iff_not_exists_strict_chain]
  constructor
  · intro h ⟨g, hg⟩
    refine h ⟨fun n ↦ e.symm (g n), fun n ↦ ?_⟩
    obtain ⟨⟨d, hgn⟩, hnot⟩ := hg n
    refine ⟨⟨e.symm d, by rw [← map_add, ← hgn]⟩, ?_⟩
    rintro ⟨d', hd'⟩
    refine hnot ⟨e d', ?_⟩
    have := congrArg e hd'
    simpa [map_add] using this
  · intro h ⟨f, hf⟩
    refine h ⟨fun n ↦ e (f n), fun n ↦ ?_⟩
    obtain ⟨⟨d, hfn⟩, hnot⟩ := hf n
    refine ⟨⟨e d, by rw [← map_add, ← hfn]⟩, ?_⟩
    rintro ⟨d', hd'⟩
    refine hnot ⟨e.symm d', ?_⟩
    have := congrArg e.symm hd'
    simpa [map_add] using this

/-- Additive equivalences preserve `IsBoundedFactorizationAddMonoid`. -/
theorem isBoundedFactorizationAddMonoid_iff (e : M ≃+ N) :
    IsBoundedFactorizationAddMonoid M ↔ IsBoundedFactorizationAddMonoid N := by
  rw [PaperLib.isBoundedFactorizationAddMonoid_iff,
    PaperLib.isBoundedFactorizationAddMonoid_iff, isAtomicAddMonoid_iff e]
  refine and_congr_right fun _ ↦ ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [addFactorizationLengths_map_equiv]
    exact h x
  · rw [← addFactorizationLengths_map_equiv e x]
    exact h (e x)

/-- Additive equivalences preserve `IsFiniteFactorizationAddMonoid`. -/
theorem isFiniteFactorizationAddMonoid_iff (e : M ≃+ N) :
    IsFiniteFactorizationAddMonoid M ↔ IsFiniteFactorizationAddMonoid N := by
  rw [PaperLib.isFiniteFactorizationAddMonoid_iff,
    PaperLib.isFiniteFactorizationAddMonoid_iff, isAtomicAddMonoid_iff e]
  refine and_congr_right fun _ ↦ ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [addFactorizationsOf_map_equiv]
    exact (h x).image _
  · have himg : (addFactorizationEquiv e '' addFactorizationsOf x).Finite := by
      rw [← addFactorizationsOf_map_equiv]
      exact h (e x)
    exact himg.of_finite_image (addFactorizationEquiv e).injective.injOn

/-- Additive equivalences preserve `IsHalfFactorialAddMonoid`. -/
theorem isHalfFactorialAddMonoid_iff (e : M ≃+ N) :
    IsHalfFactorialAddMonoid M ↔ IsHalfFactorialAddMonoid N := by
  rw [PaperLib.isHalfFactorialAddMonoid_iff,
    PaperLib.isHalfFactorialAddMonoid_iff, isAtomicAddMonoid_iff e]
  refine and_congr_right fun _ ↦ ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [addFactorizationLengths_map_equiv]
    exact h x
  · rw [← addFactorizationLengths_map_equiv e x]
    exact h (e x)

/-- Additive equivalences preserve `IsUniqueFactorizationAddMonoid`. -/
theorem isUniqueFactorizationAddMonoid_iff (e : M ≃+ N) :
    IsUniqueFactorizationAddMonoid M ↔ IsUniqueFactorizationAddMonoid N := by
  rw [PaperLib.isUniqueFactorizationAddMonoid_iff,
    PaperLib.isUniqueFactorizationAddMonoid_iff, isAtomicAddMonoid_iff e]
  refine and_congr_right fun _ ↦ ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [addFactorizationsOf_map_equiv]
    exact (h x).image _
  · have hsub : (addFactorizationEquiv e '' addFactorizationsOf x).Subsingleton := by
      rw [← addFactorizationsOf_map_equiv]
      exact h (e x)
    exact fun z₁ hz₁ z₂ hz₂ ↦
      (addFactorizationEquiv e).injective (hsub ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩)

end AddEquiv

section ReductionInvariance

variable (M : Type*) [AddCommMonoid M]

/-- The projection `toReduced : M →+ ReducedAddMonoid M` induces an additive equivalence from
`ReducedAddMonoid M` to `ReducedAddMonoid (ReducedAddMonoid M)`. -/
def reducedAddEquivReducedReduced :
    ReducedAddMonoid M ≃+ ReducedAddMonoid (ReducedAddMonoid M) :=
  AddMonoidHom.toAddEquiv toReduced
    ((unitAddCon (ReducedAddMonoid M)).lift (AddMonoidHom.id _) fun a b hab ↦ by
      obtain ⟨u, hu⟩ := unitAddCon_rel.mp hab
      rw [AddUnits.eq_zero u, AddUnits.val_zero, add_zero] at hu
      exact hu)
    (AddMonoidHom.ext fun _ ↦ rfl)
    (AddMonoidHom.ext fun y ↦ by
      induction y using ReducedAddMonoid.induction_on with
      | h _ => rfl)

/-- Canonical additive equivalence `AddFactorization M ≃+ AddFactorization (ReducedAddMonoid M)`
induced by `reducedAddEquivReducedReduced M`. -/
def addFactorizationReducedEquiv :
    AddFactorization M ≃+ AddFactorization (ReducedAddMonoid M) :=
  let atomEquiv :
      {a : ReducedAddMonoid M // AddIrreducible a} ≃
        {b : ReducedAddMonoid (ReducedAddMonoid M) // AddIrreducible b} :=
    { toFun := fun a ↦
        ⟨reducedAddEquivReducedReduced M a.val, a.property.map (reducedAddEquivReducedReduced M)⟩
      invFun := fun b ↦
        ⟨(reducedAddEquivReducedReduced M).symm b.val,
          b.property.map (reducedAddEquivReducedReduced M).symm⟩
      left_inv := fun a ↦ Subtype.ext ((reducedAddEquivReducedReduced M).symm_apply_apply a.val)
      right_inv := fun b ↦ Subtype.ext ((reducedAddEquivReducedReduced M).apply_symm_apply b.val) }
  Finsupp.domCongr atomEquiv

private lemma addFactorizationReducedEquiv_single
    (a : {a : ReducedAddMonoid M // AddIrreducible a}) (n : ℕ) :
    addFactorizationReducedEquiv M (Finsupp.single a n) =
      Finsupp.single
        ⟨reducedAddEquivReducedReduced M a.val, a.property.map
            (reducedAddEquivReducedReduced M)⟩ n :=
  PaperLib.Finsupp.domCongr_single _ a n

private theorem addFactorizationMap_addFactorizationReducedEquiv (z : AddFactorization M) :
    addFactorizationMap (ReducedAddMonoid M) (addFactorizationReducedEquiv M z) =
      toReduced (addFactorizationMap M z) := by
  refine z.induction ?_ ?_
  · rw [map_zero, map_zero]
    exact (map_zero (toReduced (M := ReducedAddMonoid M))).symm
  · intro a n f _ _ ih
    rw [map_add, map_add, addFactorizationReducedEquiv_single,
      addFactorizationMap_single, ih]
    change n • toReduced a.val + toReduced (addFactorizationMap M f) =
      toReduced (addFactorizationMap M (Finsupp.single a n + f))
    rw [map_add, addFactorizationMap_single, map_add, map_nsmul]

private theorem addFactorizationLength_addFactorizationReducedEquiv (z : AddFactorization M) :
    addFactorizationLength (ReducedAddMonoid M) (addFactorizationReducedEquiv M z) =
      addFactorizationLength M z := by
  refine z.induction ?_ ?_
  · rw [map_zero, map_zero, map_zero]
  · intro a n f _ _ ih
    simp only [map_add, addFactorizationReducedEquiv_single, addFactorizationLength_single, ih]

private theorem addFactorizationsOf_toReduced (x : M) :
    addFactorizationsOf (toReduced x) =
      addFactorizationReducedEquiv M '' addFactorizationsOf x := by
  ext w
  constructor
  · intro hw
    refine ⟨(addFactorizationReducedEquiv M).symm w, ?_,
      (addFactorizationReducedEquiv M).apply_symm_apply w⟩
    rw [mem_addFactorizationsOf_iff]
    have hw' := hw
    rw [mem_addFactorizationsOf_iff,
      ← (addFactorizationReducedEquiv M).apply_symm_apply w,
      addFactorizationMap_addFactorizationReducedEquiv] at hw'
    exact (reducedAddEquivReducedReduced M).injective hw'
  · rintro ⟨z, hz, rfl⟩
    rw [mem_addFactorizationsOf_iff] at hz ⊢
    rw [addFactorizationMap_addFactorizationReducedEquiv, hz]

private theorem addFactorizationLengths_toReduced (x : M) :
    addFactorizationLengths (toReduced x) = addFactorizationLengths x := by
  ext n
  simp only [mem_addFactorizationLengths_iff, addFactorizationsOf_toReduced]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, (addFactorizationLength_addFactorizationReducedEquiv M z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨addFactorizationReducedEquiv M z, ⟨z, hz, rfl⟩,
      addFactorizationLength_addFactorizationReducedEquiv M z⟩

/-- Atomicity is invariant under passing to the reduced unit quotient `ReducedAddMonoid M`. -/
theorem reducedAddMonoid_isAtomicAddMonoid_iff :
    IsAtomicAddMonoid (ReducedAddMonoid M) ↔ IsAtomicAddMonoid M := by
  simp only [isAtomicAddMonoid_iff]
  constructor
  · intro h x hx
    have hrx : ¬ IsAddUnit (toReduced x) := by
      rwa [isAddUnit_iff_eq_zero, toReduced_eq_zero_iff]
    obtain ⟨w, hw⟩ := h (toReduced x) hrx
    rw [addFactorizationsOf_toReduced] at hw
    obtain ⟨z, hz, _⟩ := hw
    exact ⟨z, hz⟩
  · intro h y hy
    obtain ⟨x, rfl⟩ := toReduced_surjective y
    have hx : ¬ IsAddUnit x := fun hux ↦
      hy (by rw [toReduced_eq_zero_iff.mpr hux]; exact isAddUnit_zero)
    rw [addFactorizationsOf_toReduced]
    exact (h x hx).image _

/-- Bounded factorization is invariant under passing to `ReducedAddMonoid M`. -/
theorem reducedAddMonoid_isBoundedFactorizationAddMonoid_iff :
    IsBoundedFactorizationAddMonoid (ReducedAddMonoid M) ↔
      IsBoundedFactorizationAddMonoid M := by
  rw [isBoundedFactorizationAddMonoid_iff, isBoundedFactorizationAddMonoid_iff,
    reducedAddMonoid_isAtomicAddMonoid_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · rw [← addFactorizationLengths_toReduced M x]
    exact h (toReduced x)
  · obtain ⟨x, rfl⟩ := toReduced_surjective y
    rw [addFactorizationLengths_toReduced]
    exact h x

/-- Finite factorization is invariant under passing to `ReducedAddMonoid M`. -/
theorem reducedAddMonoid_isFiniteFactorizationAddMonoid_iff :
    IsFiniteFactorizationAddMonoid (ReducedAddMonoid M) ↔
      IsFiniteFactorizationAddMonoid M := by
  rw [isFiniteFactorizationAddMonoid_iff, isFiniteFactorizationAddMonoid_iff,
    reducedAddMonoid_isAtomicAddMonoid_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have himg : (addFactorizationReducedEquiv M '' addFactorizationsOf x).Finite := by
      rw [← addFactorizationsOf_toReduced]
      exact h (toReduced x)
    exact himg.of_finite_image (addFactorizationReducedEquiv M).injective.injOn
  · obtain ⟨x, rfl⟩ := toReduced_surjective y
    rw [addFactorizationsOf_toReduced]
    exact (h x).image _

/-- Half-factoriality is invariant under passing to `ReducedAddMonoid M`. -/
theorem reducedAddMonoid_isHalfFactorialAddMonoid_iff :
    IsHalfFactorialAddMonoid (ReducedAddMonoid M) ↔ IsHalfFactorialAddMonoid M := by
  rw [isHalfFactorialAddMonoid_iff, isHalfFactorialAddMonoid_iff,
    reducedAddMonoid_isAtomicAddMonoid_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · rw [← addFactorizationLengths_toReduced M x]
    exact h (toReduced x)
  · obtain ⟨x, rfl⟩ := toReduced_surjective y
    rw [addFactorizationLengths_toReduced]
    exact h x

/-- Unique factorization is invariant under passing to `ReducedAddMonoid M`. -/
theorem reducedAddMonoid_isUniqueFactorizationAddMonoid_iff :
    IsUniqueFactorizationAddMonoid (ReducedAddMonoid M) ↔
      IsUniqueFactorizationAddMonoid M := by
  rw [isUniqueFactorizationAddMonoid_iff, isUniqueFactorizationAddMonoid_iff,
    reducedAddMonoid_isAtomicAddMonoid_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hsub : (addFactorizationReducedEquiv M '' addFactorizationsOf x).Subsingleton := by
      rw [← addFactorizationsOf_toReduced]
      exact h (toReduced x)
    exact fun z₁ hz₁ z₂ hz₂ ↦
      (addFactorizationReducedEquiv M).injective (hsub ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩)
  · obtain ⟨x, rfl⟩ := toReduced_surjective y
    rw [addFactorizationsOf_toReduced]
    exact (h x).image _

/-- `ReducedAddMonoid M` is antimatter if and only if `M` is antimatter. -/
theorem reducedAddMonoid_isAntimatterAddMonoid_iff :
    IsAntimatterAddMonoid (ReducedAddMonoid M) ↔ IsAntimatterAddMonoid M := by
  simp only [isAntimatterAddMonoid_iff]
  constructor
  · intro h a ha
    exact h (toReduced a) (addIrreducible_toReduced_iff.mpr ha)
  · intro h y hy
    obtain ⟨a, rfl⟩ := toReduced_surjective y
    exact h a (addIrreducible_toReduced_iff.mp hy)

/-- `ReducedAddMonoid M` satisfies ACCP if and only if `M` satisfies ACCP. -/
theorem reducedAddMonoid_isACCPAddMonoid_iff :
    IsACCPAddMonoid (ReducedAddMonoid M) ↔ IsACCPAddMonoid M := by
  simp only [isACCPAddMonoid_iff_not_exists_strict_chain]
  constructor
  · intro h ⟨f, hf⟩
    refine h ⟨fun n ↦ toReduced (f n), fun n ↦ ?_⟩
    obtain ⟨⟨d, hfn⟩, hnot⟩ := hf n
    refine ⟨⟨toReduced d, by rw [← map_add, ← hfn]⟩, ?_⟩
    rintro ⟨r, hr⟩
    obtain ⟨d₀, rfl⟩ := toReduced_surjective r
    rw [← map_add, toReduced_eq_iff] at hr
    obtain ⟨u, hu⟩ := hr
    refine hnot ⟨d₀ + (-u : AddUnits M), ?_⟩
    have hu' : f (n + 1) + (u : M) + (-u : AddUnits M) = (f n + d₀) + (-u : AddUnits M) := by
      rw [hu]
    rw [add_assoc (f (n + 1)) (u : M) ((-u : AddUnits M) : M), AddUnits.add_neg,
      add_zero, add_assoc] at hu'
    exact hu'
  · intro h ⟨g, hg⟩
    choose a ha using fun n ↦ toReduced_surjective (g n)
    refine h ⟨a, fun n ↦ ?_⟩
    obtain ⟨⟨r, hgn⟩, hnot⟩ := hg n
    obtain ⟨d₀, hd₀⟩ := toReduced_surjective r
    have hrel : toReduced (a n) = toReduced (a (n + 1) + d₀) := by
      rw [map_add, ha, ha, hd₀, hgn]
    obtain ⟨u, hu⟩ := toReduced_eq_iff.mp hrel.symm
    refine ⟨⟨d₀ + (u : M), by rw [← hu, add_assoc]⟩, ?_⟩
    rintro ⟨d', hd'⟩
    refine hnot ⟨toReduced d', ?_⟩
    rw [← ha (n + 1), ← ha n, ← map_add, hd']

end ReductionInvariance

end EquivAndReduction

/-! ### Groups, Free Commutative Monoids, and Concrete Witnesses -/

section GroupsAndFree

open _root_.PaperLib.AddCommMonoid

section UnitMonoids

variable {M : Type*} [AddCommMonoid M]

/-- An additive commutative monoid consisting entirely of additive units is atomic vacuously. -/
theorem isAtomicAddMonoid_of_forall_isAddUnit (h : ∀ x : M, IsAddUnit x) :
    IsAtomicAddMonoid M :=
  ⟨fun x hx ↦ absurd (h x) hx⟩

/-- An additive commutative monoid consisting entirely of additive units is antimatter. -/
theorem isAntimatterAddMonoid_of_forall_isAddUnit (h : ∀ x : M, IsAddUnit x) :
    IsAntimatterAddMonoid M :=
  ⟨fun a ha ↦ ha.not_isAddUnit (h a)⟩

/-- An additive commutative monoid consisting entirely of additive units satisfies ACCP. -/
theorem isACCPAddMonoid_of_forall_isAddUnit (h : ∀ x : M, IsAddUnit x) :
    IsACCPAddMonoid M :=
  (isACCPAddMonoid_iff_not_exists_strict_chain M).mpr fun ⟨f, hf⟩ ↦ by
    obtain ⟨_, hnot⟩ := hf 0
    let u := (h (f 0)).addUnit
    let v := (h (f 1)).addUnit
    refine hnot ⟨((-u + v : AddUnits M) : M), ?_⟩
    calc
      f 1 = (v : M) := (IsAddUnit.addUnit_spec (h (f 1))).symm
      _ = ((u : M) + (-u : AddUnits M)) + (v : M) := by
          rw [AddUnits.add_neg, zero_add]
      _ = f 0 + ((-u + v : AddUnits M) : M) := by
          rw [IsAddUnit.addUnit_spec (h (f 0)), add_assoc, AddUnits.val_add]

/-- An additive commutative monoid consisting entirely of additive units is a bounded
factorization monoid. -/
theorem isBoundedFactorizationAddMonoid_of_forall_isAddUnit (h : ∀ x : M, IsAddUnit x) :
    IsBoundedFactorizationAddMonoid M :=
  { toIsAtomicAddMonoid := isAtomicAddMonoid_of_forall_isAddUnit h
    finite_lengths := fun x ↦ by
      rw [IsAddUnit.addFactorizationLengths_eq (h x)]
      exact Set.finite_singleton 0 }

/-- An additive commutative monoid consisting entirely of additive units is a finite
factorization monoid. -/
theorem isFiniteFactorizationAddMonoid_of_forall_isAddUnit (h : ∀ x : M, IsAddUnit x) :
    IsFiniteFactorizationAddMonoid M :=
  { toIsAtomicAddMonoid := isAtomicAddMonoid_of_forall_isAddUnit h
    finite_factorizations := fun x ↦ by
      rw [IsAddUnit.addFactorizationsOf_eq (h x)]
      exact Set.finite_singleton 0 }

/-- An additive commutative monoid consisting entirely of additive units is half-factorial. -/
theorem isHalfFactorialAddMonoid_of_forall_isAddUnit (h : ∀ x : M, IsAddUnit x) :
    IsHalfFactorialAddMonoid M :=
  { toIsAtomicAddMonoid := isAtomicAddMonoid_of_forall_isAddUnit h
    subsingleton_lengths := fun x ↦ by
      rw [IsAddUnit.addFactorizationLengths_eq (h x)]
      exact Set.subsingleton_singleton }

/-- An additive commutative monoid consisting entirely of additive units is a unique
factorization monoid. -/
theorem isUniqueFactorizationAddMonoid_of_forall_isAddUnit (h : ∀ x : M, IsAddUnit x) :
    IsUniqueFactorizationAddMonoid M :=
  { toIsAtomicAddMonoid := isAtomicAddMonoid_of_forall_isAddUnit h
    subsingleton_factorizations := fun x ↦ by
      rw [IsAddUnit.addFactorizationsOf_eq (h x)]
      exact Set.subsingleton_singleton }

end UnitMonoids

/-- Every additive commutative group is a unique factorization additive monoid (vacuously, as
every element is a unit). -/
instance AddCommGroup.instIsUniqueFactorizationAddMonoid (G : Type*) [AddCommGroup G] :
    IsUniqueFactorizationAddMonoid G :=
  isUniqueFactorizationAddMonoid_of_forall_isAddUnit AddGroup.isAddUnit

/-- Every additive commutative group is antimatter, having no additively irreducible elements. -/
instance AddCommGroup.instIsAntimatterAddMonoid (G : Type*) [AddCommGroup G] :
    IsAntimatterAddMonoid G :=
  isAntimatterAddMonoid_of_forall_isAddUnit AddGroup.isAddUnit

namespace Finsupp

open scoped PaperLib.Finsupp

private noncomputable def finsuppReducedEquiv (ι : Type*) :
    (ι →₀ ℕ) ≃+ ReducedAddMonoid (ι →₀ ℕ) :=
  AddMonoidHom.toAddEquiv toReduced
    ((unitAddCon (ι →₀ ℕ)).lift (AddMonoidHom.id _) fun a b hab ↦ by
      obtain ⟨u, hu⟩ := unitAddCon_rel.mp hab
      rw [AddUnits.eq_zero u, AddUnits.val_zero, add_zero] at hu
      exact hu)
    (AddMonoidHom.ext fun _ ↦ rfl)
    (AddMonoidHom.ext fun y ↦ by
      induction y using ReducedAddMonoid.induction_on with
      | h _ => rfl)

private noncomputable def finsuppAtomEquiv (ι : Type*) :
    {a : ReducedAddMonoid (ι →₀ ℕ) // AddIrreducible a} ≃ ι where
  toFun a :=
    Classical.choose <|
      (PaperLib.Finsupp.addIrreducible_iff_mem_range_single_one
        ((finsuppReducedEquiv ι).symm a.val)).mp (a.property.map (finsuppReducedEquiv ι).symm)
  invFun i :=
    ⟨toReduced (_root_.Finsupp.single i 1),
      addIrreducible_toReduced_iff.mpr (PaperLib.Finsupp.addIrreducible_single_one i)⟩
  left_inv a := by
    apply Subtype.ext
    have hirr : AddIrreducible ((finsuppReducedEquiv ι).symm a.val) :=
      a.property.map (finsuppReducedEquiv ι).symm
    have h1 := Classical.choose_spec <|
      (PaperLib.Finsupp.addIrreducible_iff_mem_range_single_one _).mp hirr
    have h2 : toReduced ((finsuppReducedEquiv ι).symm a.val) = a.val := by
      change (finsuppReducedEquiv ι) ((finsuppReducedEquiv ι).symm a.val) = a.val
      exact (finsuppReducedEquiv ι).apply_symm_apply a.val
    rw [← h1] at h2
    exact h2
  right_inv i := by
    have hirr :
        AddIrreducible ((finsuppReducedEquiv ι).symm (toReduced (_root_.Finsupp.single i 1))) :=
      (addIrreducible_toReduced_iff.mpr (PaperLib.Finsupp.addIrreducible_single_one i)).map
        (finsuppReducedEquiv ι).symm
    have hspec := Classical.choose_spec <|
      (PaperLib.Finsupp.addIrreducible_iff_mem_range_single_one _).mp hirr
    have hinv :
        (finsuppReducedEquiv ι).symm (toReduced (_root_.Finsupp.single i 1)) =
          _root_.Finsupp.single i 1 :=
      (finsuppReducedEquiv ι).symm_apply_apply (_root_.Finsupp.single i 1)
    exact _root_.Finsupp.single_left_injective one_ne_zero (hspec.trans hinv)

private noncomputable def factorEquivFinsupp (ι : Type*) :
    AddFactorization (ι →₀ ℕ) ≃+ (ι →₀ ℕ) :=
  _root_.Finsupp.domCongr (finsuppAtomEquiv ι)

private lemma addFactorizationMap_eq_finsuppReducedEquiv (ι : Type*)
    (z : AddFactorization (ι →₀ ℕ)) :
    addFactorizationMap (ι →₀ ℕ) z = finsuppReducedEquiv ι (factorEquivFinsupp ι z) := by
  refine z.induction ?_ ?_
  · rw [map_zero, map_zero]
    exact (map_zero (finsuppReducedEquiv ι)).symm
  · intro a n f _ _ ih
    rw [map_add, ih]
    have hspec := Classical.choose_spec <|
      (PaperLib.Finsupp.addIrreducible_iff_mem_range_single_one
        ((finsuppReducedEquiv ι).symm a.val)).mp (a.property.map (finsuppReducedEquiv ι).symm)
    have hatom :
        finsuppReducedEquiv ι (_root_.Finsupp.single (finsuppAtomEquiv ι a) 1) = a.val := by
      rw [show _root_.Finsupp.single (finsuppAtomEquiv ι a) (1 : ℕ) =
        (finsuppReducedEquiv ι).symm a.val from hspec]
      exact (finsuppReducedEquiv ι).apply_symm_apply a.val
    have hsn :
        _root_.Finsupp.single (finsuppAtomEquiv ι a) n =
          n • _root_.Finsupp.single (finsuppAtomEquiv ι a) (1 : ℕ) := by
      rw [_root_.Finsupp.smul_single, smul_eq_mul, mul_one]
    have hsingle :
        addFactorizationMap (ι →₀ ℕ) (_root_.Finsupp.single a n) =
          finsuppReducedEquiv ι (factorEquivFinsupp ι (_root_.Finsupp.single a n)) := by
      rw [factorEquivFinsupp, PaperLib.Finsupp.domCongr_single, addFactorizationMap_single,
        hsn, map_nsmul, hatom]
    rw [hsingle, ← map_add, ← map_add]

/-- Every free commutative monoid `ι →₀ ℕ` is a unique factorization additive monoid. -/
instance instIsUniqueFactorizationAddMonoid (ι : Type*) :
    IsUniqueFactorizationAddMonoid (ι →₀ ℕ) where
  exists_factorization x _ := by
    refine ⟨(factorEquivFinsupp ι).symm x, ?_⟩
    rw [mem_addFactorizationsOf_iff, addFactorizationMap_eq_finsuppReducedEquiv,
      (factorEquivFinsupp ι).apply_symm_apply]
    rfl
  subsingleton_factorizations x z₁ hz₁ z₂ hz₂ := by
    rw [mem_addFactorizationsOf_iff, addFactorizationMap_eq_finsuppReducedEquiv] at hz₁ hz₂
    have heq :
        finsuppReducedEquiv ι (factorEquivFinsupp ι z₁) =
          finsuppReducedEquiv ι (factorEquivFinsupp ι z₂) :=
      hz₁.trans hz₂.symm
    exact (factorEquivFinsupp ι).injective ((finsuppReducedEquiv ι).injective heq)

end Finsupp

/-- The additive monoid `ℕ` is a unique factorization additive monoid (generated uniquely by
`1`). -/
instance Nat.instIsUniqueFactorizationAddMonoid : IsUniqueFactorizationAddMonoid ℕ := by
  let e : (Unit →₀ ℕ) ≃+ ℕ :=
    { toFun := fun f ↦ f ()
      invFun := fun n ↦ _root_.Finsupp.single () n
      left_inv := fun f ↦ _root_.Finsupp.ext fun _ ↦ by simp
      right_inv := fun n ↦ by simp
      map_add' := fun _ _ ↦ rfl }
  exact (PaperLib.AddEquiv.isUniqueFactorizationAddMonoid_iff e).mp inferInstance

/-- The nontrivial additive group `ℤ` is a unique factorization additive monoid. -/
theorem Int.isUniqueFactorizationAddMonoid : IsUniqueFactorizationAddMonoid ℤ :=
  inferInstance

/-- The nontrivial additive group `ℤ` is an antimatter additive monoid. -/
theorem Int.isAntimatterAddMonoid : IsAntimatterAddMonoid ℤ :=
  inferInstance

/-- The nontrivial cancellative pointed monoid `(ℚ≥0, +, 0)` is antimatter, because every nonzero
`q` splits as `q / 2 + q / 2`. -/
instance NNRat.instIsAntimatterAddMonoid : IsAntimatterAddMonoid ℚ≥0 where
  not_addIrreducible q hq := by
    have hq0 : q ≠ 0 := hq.ne_zero
    have hdiv : (Rat.divInt 1 2 : ℚ) = (1 : ℚ) / 2 := by
      rw [Rat.divInt_eq_div]
      norm_num
    have hhalf : q = q * NNRat.divNat 1 2 + q * NNRat.divNat 1 2 := by
      ext
      push_cast
      rw [hdiv]
      linarith
    rcases hq.isAddUnit_or_isAddUnit hhalf with hu | hu <;>
      · rw [isAddUnit_iff_eq_zero] at hu
        have hq_rat : (q : ℚ) * ((1 : ℚ) / 2) = 0 := by
          have hcoe := congrArg ((↑) : ℚ≥0 → ℚ) hu
          push_cast at hcoe
          rwa [hdiv] at hcoe
        have hq0' : (q : ℚ) = 0 := by linarith
        exact hq0 (NNRat.coe_injective hq0')

/-- The nontrivial cancellative pointed monoid `(ℚ≥0, +, 0)` is not atomic, because `1` is a
non-unit with no additive factorizations. -/
theorem NNRat.not_isAtomicAddMonoid : ¬ IsAtomicAddMonoid ℚ≥0 := by
  intro h
  obtain ⟨z, hz⟩ := h.exists_factorization 1 (by simp [isAddUnit_iff_eq_zero])
  have h1 : (1 : ℚ≥0) ≠ 0 := one_ne_zero
  have hz_ne : z ≠ 0 := by
    rintro rfl
    rw [mem_addFactorizationsOf_iff, map_zero, eq_comm, toReduced_eq_zero_iff,
      isAddUnit_iff_eq_zero] at hz
    exact h1 hz
  obtain ⟨a, _⟩ := _root_.Finsupp.support_nonempty_iff.mpr hz_ne
  obtain ⟨x, hx⟩ := toReduced_surjective a.val
  have hirr_x : AddIrreducible x := addIrreducible_toReduced_iff.mp (hx ▸ a.property)
  exact NNRat.instIsAntimatterAddMonoid.not_addIrreducible x hirr_x

/- The finite absorbing monoid `AffineAddMonoid.MaxBool` satisfies principal-ideal ACCP
(`IsACCPAddMonoid`) while failing atomicity (`IsAtomicAddMonoid`). -/
example : IsACCPAddMonoid AffineAddMonoid.MaxBool ∧
    ¬ IsAtomicAddMonoid AffineAddMonoid.MaxBool := by
  refine ⟨(isACCPAddMonoid_iff_not_exists_strict_chain _).mpr ?_, fun hat ↦ ?_⟩
  · rintro ⟨f, hf⟩
    have hf0 := hf 0
    have hf1 := hf 1
    cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;>
      simp only [h0, h1, h2] at hf0 hf1
    all_goals
      first
      | exact hf0.2 ⟨AffineAddMonoid.MaxBool.zero, rfl⟩
      | exact hf0.2 ⟨AffineAddMonoid.MaxBool.top, rfl⟩
      | exact hf1.2 ⟨AffineAddMonoid.MaxBool.zero, rfl⟩
      | exact hf1.2 ⟨AffineAddMonoid.MaxBool.top, rfl⟩
  · have hnu : ¬ IsAddUnit AffineAddMonoid.MaxBool.top := by
      rintro ⟨u, hu⟩
      have := congrArg (fun x : AffineAddMonoid.MaxBool ↦ x) u.add_neg
      cases hu' : (u : AffineAddMonoid.MaxBool) <;> cases hv' : ((-u : AddUnits _) :
          AffineAddMonoid.MaxBool) <;> simp_all
    obtain ⟨z, hz⟩ := hat.exists_factorization AffineAddMonoid.MaxBool.top hnu
    have hz_ne : z ≠ 0 := by
      rintro rfl
      rw [mem_addFactorizationsOf_iff, map_zero, eq_comm, toReduced_eq_zero_iff] at hz
      exact hnu hz
    obtain ⟨a, _⟩ := _root_.Finsupp.support_nonempty_iff.mpr hz_ne
    obtain ⟨x, hx⟩ := toReduced_surjective a.val
    have hirr : AddIrreducible x := addIrreducible_toReduced_iff.mp (hx ▸ a.property)
    cases x
    · exact hirr.not_isAddUnit isAddUnit_zero
    · rcases hirr.isAddUnit_or_isAddUnit (show AffineAddMonoid.MaxBool.top =
          AffineAddMonoid.MaxBool.top + AffineAddMonoid.MaxBool.top from rfl) with h | h <;>
        exact hnu h

end GroupsAndFree

end PaperLib
