module

public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Multiset.Count

/-!
# Bands and Idylls

This file defines bands, which are commutative monoids with zero equipped with a distinguished
null set of multisets axiomatizing formal zero sums, together with additive inversion calculus,
null families indexed by finite sets, and idylls.

## Main definitions

* `Band`: a commutative monoid with zero equipped with a `nullSet : Set (Multiset B)`
  satisfying zero, addition, scaling, and unique additive-inverse axioms.
* `Band.addInv`: the unique additive inverse of an element in a band.
* `Band.eps`: the additive inverse of `1` in a band.
* `Band.IsNullFamily`: the predicate that the image multiset of a finite set lies in `nullSet`.
* `Band.IsIdyll`: a nontrivial band in which every nonzero element is a unit.

## Main results

* `Band.singleton_mem_nullSet_iff`: a singleton multiset `{a}` lies in `nullSet` iff `a = 0`.
* `Band.addInv_eq_eps_mul`: additive inversion is given by multiplication by `eps B`.
* `Band.eps_mul_eps`: `eps B * eps B = 1`.
* `Band.isNullFamily_subset_of_zero_off`: extending a finite family by zeros preserves nullity.

## References

* N. Bourbaki, *Algebra I, Chapters 1–3*, Springer, 1989 (for commutative monoids with zero).
-/

@[expose] public section

/-- A band is a commutative monoid with zero equipped with a collection `nullSet` of
multisets representing formal sums equal to zero. -/
class Band (B : Type*) extends CommMonoidWithZero B where
  /-- The set of multisets in `B` considered formally null. -/
  nullSet : Set (Multiset B)
  /-- The empty multiset is null. -/
  zero_mem_nullSet : (0 : Multiset B) ∈ nullSet
  /-- Consing `0` onto a multiset preserves nullity. -/
  zero_cons_mem_nullSet : ∀ s : Multiset B, (0 : B) ::ₘ s ∈ nullSet ↔ s ∈ nullSet
  /-- The null set is closed under multiset addition. -/
  add_mem_nullSet : ∀ s t : Multiset B, s ∈ nullSet → t ∈ nullSet → s + t ∈ nullSet
  /-- Scaling a null multiset by any element of `B` yields a null multiset. -/
  mul_mem_nullSet : ∀ (a : B) (s : Multiset B), s ∈ nullSet → s.map (a * ·) ∈ nullSet
  /-- Every element has a unique partner forming a null pair. -/
  existsUnique_add_mem_nullSet : ∀ a : B, ∃! b : B, ({a, b} : Multiset B) ∈ nullSet

attribute [simp] Band.zero_mem_nullSet Band.zero_cons_mem_nullSet

namespace Band

section Calculus

/-- The unique additive inverse of an element `a` in a band `B`. -/
noncomputable def addInv {B : Type*} [Band B] (a : B) : B :=
  Classical.choose (existsUnique_add_mem_nullSet a).exists

/-- The additive inverse of `1` in a band `B`. -/
noncomputable def eps (B : Type*) [Band B] : B :=
  addInv (1 : B)

variable {B : Type*} [Band B]

theorem add_addInv_mem_nullSet (a : B) : ({a, addInv a} : Multiset B) ∈ nullSet :=
  Classical.choose_spec (existsUnique_add_mem_nullSet a).exists

theorem addInv_unique {a b : B} (h : ({a, b} : Multiset B) ∈ nullSet) : b = addInv a :=
  (existsUnique_add_mem_nullSet a).unique h (add_addInv_mem_nullSet a)

@[simp, grind =]
theorem singleton_mem_nullSet_iff {a : B} : ({a} : Multiset B) ∈ nullSet ↔ a = 0 := by
  constructor
  · intro h
    have h0a : ({(0 : B), a} : Multiset B) ∈ nullSet := by
      rw [Multiset.insert_eq_cons, zero_cons_mem_nullSet]
      exact h
    have h00 : ({(0 : B), 0} : Multiset B) ∈ nullSet := by
      rw [Multiset.insert_eq_cons, zero_cons_mem_nullSet, ← Multiset.cons_zero,
        zero_cons_mem_nullSet]
      exact zero_mem_nullSet
    exact (existsUnique_add_mem_nullSet (0 : B)).unique h0a h00
  · rintro rfl
    rw [← Multiset.cons_zero, zero_cons_mem_nullSet]
    exact zero_mem_nullSet

theorem addInv_eq_eps_mul (a : B) : addInv a = eps B * a := by
  have h1 : ({(1 : B), eps B} : Multiset B) ∈ nullSet := add_addInv_mem_nullSet 1
  have ha : ({a, eps B * a} : Multiset B) ∈ nullSet := by
    have hmap := mul_mem_nullSet a ({(1 : B), eps B} : Multiset B) h1
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, mul_one,
      mul_comm a (eps B), ← Multiset.insert_eq_cons] at hmap
    exact hmap
  exact (addInv_unique ha).symm

@[simp]
theorem addInv_addInv (a : B) : addInv (addInv a) = a := by
  have h : ({addInv a, a} : Multiset B) ∈ nullSet := by
    rw [Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.cons_swap,
      Multiset.cons_zero, ← Multiset.insert_eq_cons]
    exact add_addInv_mem_nullSet a
  exact (addInv_unique h).symm

theorem one_add_eps_mem_nullSet : ({(1 : B), eps B} : Multiset B) ∈ nullSet :=
  add_addInv_mem_nullSet 1

theorem eps_eq_iff {e : B} : eps B = e ↔ ({(1 : B), e} : Multiset B) ∈ nullSet := by
  constructor
  · rintro rfl
    exact one_add_eps_mem_nullSet
  · intro h
    exact (addInv_unique h).symm

@[simp]
theorem eps_mul_eps : eps B * eps B = 1 := by
  rw [← addInv_eq_eps_mul]
  exact addInv_addInv 1

end Calculus

section NullFamily

variable {B : Type*} [Band B]

private theorem add_mem_nullSet_iff_of_eq_zero (m u : Multiset B)
    (hu : ∀ x ∈ u, x = 0) : m + u ∈ Band.nullSet ↔ m ∈ Band.nullSet := by
  revert hu
  induction u using Multiset.induction_on
  · intro _
    rw [add_zero]
  · next a u ih =>
    intro hu
    have ha : a = 0 := hu a (Multiset.mem_cons_self a u)
    subst ha
    rw [Multiset.add_cons, Band.zero_cons_mem_nullSet]
    exact ih fun x hx ↦ hu x (Multiset.mem_cons_of_mem hx)

/-- Predicate stating that the multiset of values of `f` on `s` belongs to `Band.nullSet`. -/
def IsNullFamily {ι : Type*} (s : Finset ι) (f : ι → B) : Prop :=
  s.val.map f ∈ Band.nullSet

theorem isNullFamily_def {ι : Type*} (s : Finset ι) (f : ι → B) :
    IsNullFamily s f ↔ s.val.map f ∈ Band.nullSet :=
  Iff.rfl

@[simp]
theorem isNullFamily_empty {ι : Type*} (f : ι → B) : IsNullFamily (∅ : Finset ι) f := by
  rw [isNullFamily_def]
  change (0 : Multiset ι).map f ∈ nullSet
  rw [Multiset.map_zero]
  exact zero_mem_nullSet

theorem isNullFamily_mul_left {ι : Type*} (s : Finset ι) (a : B) {f : ι → B}
    (hf : IsNullFamily s f) : IsNullFamily s (fun i ↦ a * f i) := by
  rw [isNullFamily_def]
  have h := mul_mem_nullSet a (s.val.map f) hf
  rw [Multiset.map_map] at h
  exact h

theorem isNullFamily_congr {ι : Type*} {s t : Finset ι} (hst : s = t) {f g : ι → B}
    (hfg : ∀ i ∈ t, f i = g i) : IsNullFamily s f ↔ IsNullFamily t g := by
  subst hst
  rw [isNullFamily_def, isNullFamily_def, Multiset.map_congr rfl fun i hi ↦ hfg i hi]

theorem isNullFamily_subset_of_zero_off {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    {f : ι → B} (hzero : ∀ i ∈ t, i ∉ s → f i = 0) :
    IsNullFamily s f ↔ IsNullFamily t f := by
  classical
  have hfilt : t.val.filter (· ∈ s) = s.val := by
    change (t.filter (· ∈ s)).val = s.val
    congr 1
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun hi ↦ hi.2, fun hi ↦ ⟨hst hi, hi⟩⟩
  have hsplit := Multiset.filter_add_not (· ∈ s) t.val
  rw [hfilt] at hsplit
  rw [isNullFamily_def, isNullFamily_def, ← hsplit, Multiset.map_add]
  symm
  apply add_mem_nullSet_iff_of_eq_zero
  intro y hy
  rw [Multiset.mem_map] at hy
  rcases hy with ⟨i, hi, rfl⟩
  rw [Multiset.mem_filter] at hi
  exact hzero i hi.1 hi.2

end NullFamily

section Orthogonality

variable {B : Type*} [Band B]

end Orthogonality

section Idyll

/-- An idyll is a nontrivial band in which every nonzero element is invertible. -/
class IsIdyll (B : Type*) [Band B] : Prop extends Nontrivial B where
  /-- Every nonzero element of an idyll is a unit. -/
  isUnit_of_ne_zero : ∀ a : B, a ≠ 0 → IsUnit a

end Idyll

end Band

end
