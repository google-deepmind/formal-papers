module

public import PaperLib.Algebra.Order.OrderedSemigroup.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.UpperLower.Closure

/-!
# Positive Semigroup Powers, Antitonicity, and Downward-Closure Product Calculus

Extends `PaperLib.Algebra.Order.OrderedSemigroup.Basic` (`downClosure`) with:
1. **Positive powers (`elemPow`, `setPow`), `IsSubsemigroupSet`, and antitonicity**: additivity,
   monotonicity, monoid compatibility, principal absorbing bounds, antitonicity
   `setPow S r ⊆ setPow S t` (`1 ≤ t ≤ r`) for `S * S ⊆ S`, and strict drop on
   `ULift (Multiplicative ℕ+)`.
2. **Kehayopulu's downward-closure product calculus and `LowerMulSet A`**: bridge
   `downClosure_eq_lowerClosure`, intersection bounds, closure absorption
   `downClosure (downClosure S * downClosure T) = downClosure (S * T)` and `downClosure_setPow`,
   `lowerMul`, and the ordered semigroup `LowerMulSet A`.

## Main definitions

- `PaperLib.OrderedSemigroup.elemPow`, `PaperLib.OrderedSemigroup.setPow`,
  `PaperLib.OrderedSemigroup.IsSubsemigroupSet`, `PaperLib.OrderedSemigroup.lowerMul`,
  `PaperLib.OrderedSemigroup.LowerMulSet`.

## Main results

- `PaperLib.OrderedSemigroup.elemPow_add`, `PaperLib.OrderedSemigroup.setPow_add`,
  `PaperLib.OrderedSemigroup.setPow_anti_of_mul_subset`,
  `PaperLib.OrderedSemigroup.setPow_univ_anti`,
  `PaperLib.OrderedSemigroup.exists_setPow_univ_two_strictSubset_one`,
  `PaperLib.OrderedSemigroup.downClosure_eq_lowerClosure`,
  `PaperLib.OrderedSemigroup.downClosure_downClosure_mul_downClosure`,
  `PaperLib.OrderedSemigroup.downClosure_setPow`,
  `PaperLib.OrderedSemigroup.lowerMul_assoc`.

## References

- L. Fuchs, *Partially Ordered Algebraic Systems*, Pergamon Press, Oxford, 1963.
- T. S. Blyth, *Lattices and Ordered Algebraic Structures*, Springer, London, 2005,
  DOI `10.1007/b139095`.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  DOI `10.1093/oso/9780198511946.001.0001`.
- N. Kehayopulu, *On weakly prime ideals of ordered semigroups*, Math. Japon. 35 (1990), 1051–1056.
- N. Kehayopulu, *On prime, weakly prime ideals in ordered semigroups*, Semigroup Forum 44 (1992),
  341–346, DOI `10.1007/bf02574353`.
- N. Kehayopulu, *On intra-regular ordered semigroups*, Semigroup Forum 46 (1993), 271–278,
  DOI `10.1007/bf02573571`.
* Susmita Mallick, *On m-quasi-ideals in m-regular ordered semigroups*, arXiv:2203.10389 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace PaperLib.OrderedSemigroup

/-! ### 1. Positive Semigroup Element & Set Powers, Subsemigroups, and Antitonicity -/

section SemigroupPowers

variable {A : Type*} [Semigroup A]

/-- Positive power `elemPow a m` of `a : A` (`0, 1 ↦ a`, `n + 2 ↦ elemPow a (n + 1) * a`). -/
@[expose] def elemPow (a : A) : ℕ → A | 0 => a | 1 => a | n + 2 => elemPow a (n + 1) * a

/-- Definitional recursion formula for `PaperLib.OrderedSemigroup.elemPow`. -/
theorem elemPow_def (a : A) (m : ℕ) :
    elemPow a m = match m with | 0 => a | 1 => a | n + 2 => elemPow a (n + 1) * a := by
  cases m with | zero => rfl | succ n => cases n <;> rfl

@[simp, grind =] theorem elemPow_zero (a : A) : elemPow a 0 = a := rfl

@[simp, grind =] theorem elemPow_one (a : A) : elemPow a 1 = a := rfl

/-- Right recursion step `elemPow a (m + 1) = elemPow a m * a` for `1 ≤ m`. -/
theorem elemPow_succ (a : A) {m : ℕ} (hm : 1 ≤ m) : elemPow a (m + 1) = elemPow a m * a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; rfl

/-- Left recursion step `elemPow a (m + 1) = a * elemPow a m` for `1 ≤ m`. -/
theorem elemPow_succ' (a : A) {m : ℕ} (hm : 1 ≤ m) : elemPow a (m + 1) = a * elemPow a m := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    calc elemPow a (k + 2) = elemPow a (k + 1) * a := elemPow_succ a (Nat.le_succ_of_le hk)
      _ = a * (elemPow a k * a) := by rw [ih, mul_assoc]
      _ = a * elemPow a (k + 1) := by rw [elemPow_succ a hk]

/-- Square formula `elemPow a 2 = a * a`. -/
theorem elemPow_two (a : A) : elemPow a 2 = a * a := rfl

/-- Cube formula `elemPow a 3 = a * a * a`. -/
theorem elemPow_three (a : A) : elemPow a 3 = a * a * a := rfl

/-- Law of exponents `elemPow a (m + n) = elemPow a m * elemPow a n` for `1 ≤ m` and `1 ≤ n`. -/
theorem elemPow_add (a : A) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    elemPow a (m + n) = elemPow a m * elemPow a n := by
  induction n, hn using Nat.le_induction with
  | base => exact elemPow_succ a hm
  | succ k hk ih =>
    rw [← Nat.add_assoc, elemPow_succ a (by omega), ih, mul_assoc, ← elemPow_succ a hk]

/-- Every positive power `elemPow a m` (`1 ≤ m`) belongs to `Subsemigroup.closure {a}`. -/
theorem elemPow_mem_closure (a : A) {m : ℕ} (hm : 1 ≤ m) :
    elemPow a m ∈ Subsemigroup.closure ({a} : Set A) := by
  induction m, hm using Nat.le_induction with
  | base => exact Subsemigroup.mem_closure_of_mem (Set.mem_singleton a)
  | succ k hk ih =>
    rw [elemPow_succ a hk]; exact mul_mem ih (Subsemigroup.mem_closure_of_mem (Set.mem_singleton a))

/-- Positive subset power `setPow S m` (`0 ↦ ∅`, `1 ↦ S`, `n + 2 ↦ setPow S (n + 1) * S`). -/
@[expose] def setPow (S : Set A) : ℕ → Set A
  | 0 => ∅
  | 1 => S
  | n + 2 => setPow S (n + 1) * S

/-- Definitional recursion formula for `PaperLib.OrderedSemigroup.setPow`. -/
theorem setPow_def (S : Set A) (m : ℕ) :
    setPow S m = match m with | 0 => ∅ | 1 => S | n + 2 => setPow S (n + 1) * S := by
  cases m with | zero => rfl | succ n => cases n <;> rfl

@[simp, grind =] theorem setPow_zero (S : Set A) : setPow S 0 = ∅ := rfl

@[simp, grind =] theorem setPow_one (S : Set A) : setPow S 1 = S := rfl

/-- Right recursion step `setPow S (m + 1) = setPow S m * S` for `1 ≤ m`. -/
theorem setPow_succ (S : Set A) {m : ℕ} (hm : 1 ≤ m) : setPow S (m + 1) = setPow S m * S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; rfl

private lemma setPow_eq_elemPow (S : Set A) {m : ℕ} (hm : 1 ≤ m) : setPow S m = elemPow S m := by
  induction m, hm using Nat.le_induction with
  | base => rfl | succ k hk ih => rw [setPow_succ S hk, elemPow_succ S hk, ih]

/-- Left recursion step `setPow S (m + 1) = S * setPow S m` for `1 ≤ m`. -/
theorem setPow_succ' (S : Set A) {m : ℕ} (hm : 1 ≤ m) : setPow S (m + 1) = S * setPow S m := by
  rw [setPow_eq_elemPow S (Nat.le_succ_of_le hm), setPow_eq_elemPow S hm, elemPow_succ' S hm]

/-- Square formula `setPow S 2 = S * S`. -/
theorem setPow_two (S : Set A) : setPow S 2 = S * S := rfl

/-- Cube formula `setPow S 3 = S * S * S`. -/
theorem setPow_three (S : Set A) : setPow S 3 = S * S * S := rfl

/-- Law of exponents `setPow S (m + n) = setPow S m * setPow S n` for `1 ≤ m` and `1 ≤ n`. -/
theorem setPow_add (S : Set A) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    setPow S (m + n) = setPow S m * setPow S n := by
  rw [setPow_eq_elemPow S (by omega), setPow_eq_elemPow S hm, setPow_eq_elemPow S hn,
    elemPow_add S hm hn]

/-- Inclusion monotonicity of `PaperLib.OrderedSemigroup.setPow` in the base set. -/
theorem setPow_mono {S T : Set A} (hST : S ⊆ T) : ∀ m : ℕ, setPow S m ⊆ setPow T m
  | 0 => Set.Subset.rfl | 1 => hST | n + 2 => Set.mul_subset_mul (setPow_mono hST (n + 1)) hST

@[simp] theorem setPow_empty : ∀ m : ℕ, setPow (∅ : Set A) m = ∅
  | 0 => rfl | 1 => rfl | n + 2 => by simp [setPow, setPow_empty (n + 1)]

/-- Every positive power `elemPow a m` (`1 ≤ m`) of `a ∈ S` belongs to `setPow S m`. -/
theorem elemPow_mem_setPow {S : Set A} {a : A} (ha : a ∈ S) {m : ℕ} (hm : 1 ≤ m) :
    elemPow a m ∈ setPow S m := by
  induction m, hm using Nat.le_induction with
  | base => exact ha
  | succ k hk ih => rw [elemPow_succ a hk, setPow_succ S hk]; exact Set.mul_mem_mul ih ha

/-- Positive subset powers preserve nonemptiness for `1 ≤ m`. -/
theorem setPow_nonempty {S : Set A} (hS : S.Nonempty) {m : ℕ} (hm : 1 ≤ m) :
    (setPow S m).Nonempty := let ⟨a, ha⟩ := hS; ⟨elemPow a m, elemPow_mem_setPow ha hm⟩

/-- A subset `S ⊆ A` of a semigroup `A` is a subsemigroup subset if `S.Nonempty` and `S * S ⊆ S`. -/
@[expose] def IsSubsemigroupSet (S : Set A) : Prop := S.Nonempty ∧ S * S ⊆ S

/-- Definitional formula for `PaperLib.OrderedSemigroup.IsSubsemigroupSet`. -/
theorem isSubsemigroupSet_def (S : Set A) : IsSubsemigroupSet S = (S.Nonempty ∧ S * S ⊆ S) := rfl

@[simp, grind =] theorem isSubsemigroupSet_iff {S : Set A} :
    IsSubsemigroupSet S ↔ S.Nonempty ∧ S * S ⊆ S := Iff.rfl

theorem IsSubsemigroupSet.nonempty {S : Set A} (hS : IsSubsemigroupSet S) : S.Nonempty := hS.1

theorem IsSubsemigroupSet.mul_subset {S : Set A} (hS : IsSubsemigroupSet S) : S * S ⊆ S := hS.2

theorem IsSubsemigroupSet.mul_mem {S : Set A} (hS : IsSubsemigroupSet S) {a b : A}
    (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S := hS.mul_subset (Set.mul_mem_mul ha hb)

/-- Every subsemigroup subset contains all positive powers `elemPow a m` (`1 ≤ m`) of its elements.
-/
theorem IsSubsemigroupSet.elemPow_mem {S : Set A} (hS : IsSubsemigroupSet S) {a : A}
    (ha : a ∈ S) {m : ℕ} (hm : 1 ≤ m) : elemPow a m ∈ S := by
  induction m, hm using Nat.le_induction with
  | base => exact ha | succ k hk ih => rw [elemPow_succ a hk]; exact hS.mul_mem ih ha

/-- Bundled `Subsemigroup A` attached to `hS : IsSubsemigroupSet S`. -/
@[expose] def IsSubsemigroupSet.toSubsemigroup {S : Set A} (hS : IsSubsemigroupSet S) :
    Subsemigroup A :=
  ⟨S, fun ha hb ↦ hS.mul_mem ha hb⟩

@[simp] theorem IsSubsemigroupSet.coe_toSubsemigroup {S : Set A} (hS : IsSubsemigroupSet S) :
    (hS.toSubsemigroup : Set A) = S := rfl

@[simp] theorem IsSubsemigroupSet.mem_toSubsemigroup {S : Set A} (hS : IsSubsemigroupSet S)
    {x : A} : x ∈ hS.toSubsemigroup ↔ x ∈ S := Iff.rfl

/-- In a nonempty semigroup `A`, `Set.univ` is a subsemigroup subset. -/
theorem isSubsemigroupSet_univ [Nonempty A] : IsSubsemigroupSet (Set.univ : Set A) :=
  ⟨Set.univ_nonempty, Set.subset_univ _⟩

/-- The subsemigroup closure of any nonempty set `X ⊆ A` is a subsemigroup subset. -/
theorem isSubsemigroupSet_closure {X : Set A} (hX : X.Nonempty) :
    IsSubsemigroupSet (Subsemigroup.closure X : Set A) :=
  ⟨hX.mono Subsemigroup.subset_closure, Set.mul_subset_iff.mpr fun _ hx _ hy ↦ mul_mem hx hy⟩

/-- The monogenic subsemigroup closure `Subsemigroup.closure {a}` is a subsemigroup subset. -/
theorem isSubsemigroupSet_closure_singleton (a : A) :
    IsSubsemigroupSet (Subsemigroup.closure ({a} : Set A) : Set A) :=
  isSubsemigroupSet_closure (Set.singleton_nonempty a)

/-- Any nonempty indexed intersection of subsemigroup subsets is a subsemigroup subset. -/
theorem isSubsemigroupSet_iInter {ι : Sort*} {S : ι → Set A}
    (hS : ∀ i, IsSubsemigroupSet (S i)) (hne : (⋂ i, S i).Nonempty) :
    IsSubsemigroupSet (⋂ i, S i) :=
  ⟨hne, Set.mul_subset_iff.mpr fun _ hx _ hy ↦
    Set.mem_iInter.mpr fun i ↦ (hS i).mul_mem (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hy i)⟩

/-- Any nonempty set-family intersection of subsemigroup subsets is a subsemigroup subset. -/
theorem isSubsemigroupSet_sInter {𝒮 : Set (Set A)}
    (h𝒮 : ∀ S ∈ 𝒮, IsSubsemigroupSet S) (hne : (⋂₀ 𝒮).Nonempty) : IsSubsemigroupSet (⋂₀ 𝒮) :=
  ⟨hne, Set.mul_subset_iff.mpr fun _ hx _ hy S hS ↦ (h𝒮 S hS).mul_mem (hx S hS) (hy S hS)⟩

/-- Right absorbing upper bound `Subsemigroup.closure {a} ⊆ {a} ∪ {a} * Set.univ`. -/
theorem closure_singleton_subset_union_mul_univ (a : A) :
    (Subsemigroup.closure ({a} : Set A) : Set A) ⊆ {a} ∪ {a} * Set.univ := by
  let U : Subsemigroup A := ⟨{a} ∪ {a} * Set.univ, fun {x y} hx _ ↦ by
    rcases hx with hxa | hx'
    · rw [Set.mem_singleton_iff.mp hxa]
      exact Or.inr (Set.mul_mem_mul (Set.mem_singleton a) (Set.mem_univ y))
    · obtain ⟨u, hua, v, -, rfl⟩ := Set.mem_mul.mp hx'; rw [Set.mem_singleton_iff.mp hua, mul_assoc]
      exact Or.inr (Set.mul_mem_mul (Set.mem_singleton a) (Set.mem_univ (v * y)))⟩
  exact Subsemigroup.closure_le (S := U).mpr Set.subset_union_left

/-- Left absorbing upper bound `Subsemigroup.closure {a} ⊆ {a} ∪ Set.univ * {a}`. -/
theorem closure_singleton_subset_union_univ_mul (a : A) :
    (Subsemigroup.closure ({a} : Set A) : Set A) ⊆ {a} ∪ Set.univ * {a} := by
  let U : Subsemigroup A := ⟨{a} ∪ Set.univ * {a}, fun {x y} _ hy ↦ by
    rcases hy with hya | hy'
    · rw [Set.mem_singleton_iff.mp hya]
      exact Or.inr (Set.mul_mem_mul (Set.mem_univ x) (Set.mem_singleton a))
    · obtain ⟨u, -, v, hva, rfl⟩ := Set.mem_mul.mp hy'
      rw [Set.mem_singleton_iff.mp hva, ← mul_assoc]
      exact Or.inr (Set.mul_mem_mul (Set.mem_univ (x * u)) (Set.mem_singleton a))⟩
  exact Subsemigroup.closure_le (S := U).mpr Set.subset_union_left

/-- If `S * S ⊆ S`, then `setPow S m ⊆ S` for every `1 ≤ m`. -/
theorem setPow_subset_of_mul_subset {S : Set A} (hS : S * S ⊆ S) {m : ℕ} (hm : 1 ≤ m) :
    setPow S m ⊆ S := by
  induction m, hm using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ k hk ih => rw [setPow_succ S hk]; exact (Set.mul_subset_mul_right ih).trans hS

/-- Antitonicity of positive subset powers: `S * S ⊆ S → 1 ≤ t → t ≤ r → setPow S r ⊆ setPow S t`.
-/
theorem setPow_anti_of_mul_subset {S : Set A} (hS : S * S ⊆ S) {t r : ℕ}
    (ht : 1 ≤ t) (htr : t ≤ r) : setPow S r ⊆ setPow S t := by
  induction r, htr using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ k hk ih =>
    refine Set.Subset.trans ?_ ih; have hk1 : 1 ≤ k := ht.trans hk
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [setPow_two, setPow_one]; exact hS
    · have hk' : 1 ≤ k - 1 := by omega
      have hsub : k = k - 1 + 1 := by omega
      rw [setPow_succ S hk1, hsub, setPow_succ S hk', mul_assoc]; exact Set.mul_subset_mul_left hS

/-- Antitonicity of global positive semigroup powers: `1 ≤ t ≤ r → setPow univ r ⊆ setPow univ t`.
-/
theorem setPow_univ_anti {t r : ℕ} (ht : 1 ≤ t) (htr : t ≤ r) :
    setPow (Set.univ : Set A) r ⊆ setPow (Set.univ : Set A) t :=
  setPow_anti_of_mul_subset (Set.subset_univ _) ht htr

end SemigroupPowers

section MonoidAndOrderPowers

/-- In a monoid `A`, `elemPow a m = a ^ m` for every `1 ≤ m`. -/
theorem elemPow_eq_pow {A : Type*} [Monoid A] (a : A) {m : ℕ} (hm : 1 ≤ m) :
    elemPow a m = a ^ m := by
  induction m, hm using Nat.le_induction with
  | base => exact (pow_one a).symm | succ k hk ih => rw [elemPow_succ a hk, ih, pow_succ]

/-- In a monoid `A`, `setPow S m = S ^ m` for every `1 ≤ m`. -/
theorem setPow_eq_pow {A : Type*} [Monoid A] (S : Set A) {m : ℕ} (hm : 1 ≤ m) :
    setPow S m = S ^ m := by
  induction m, hm using Nat.le_induction with
  | base => exact (pow_one S).symm | succ k hk ih => rw [setPow_succ S hk, ih, pow_succ]

@[simp] theorem setPow_univ_eq_univ {A : Type*} [Monoid A] {m : ℕ} (hm : 1 ≤ m) :
    setPow (Set.univ : Set A) m = Set.univ := by
  rw [setPow_eq_pow Set.univ hm, Set.univ_pow (by omega)]

/-- Monotonicity of `PaperLib.OrderedSemigroup.elemPow` in a preordered semigroup. -/
theorem elemPow_le_elemPow {A : Type*} [Semigroup A] [Preorder A] [MulLeftMono A] [MulRightMono A]
    {a b : A} (hab : a ≤ b) : ∀ m : ℕ, elemPow a m ≤ elemPow b m
  | 0 => hab | 1 => hab | n + 2 => mul_le_mul' (elemPow_le_elemPow hab (n + 1)) hab

/-- Left-monotonicity of multiplication on `Multiplicative α` transferred from `AddLeftMono α`. -/
scoped instance instMulLeftMonoMultiplicative {α : Type*} [Add α] [LE α] [AddLeftMono α] :
    MulLeftMono (Multiplicative α) where
  elim a b c (h : b ≤ c) :=
    show (a * b).toAdd ≤ (a * c).toAdd from add_le_add_right (show b.toAdd ≤ c.toAdd from h) a.toAdd

/-- Right-monotonicity of multiplication on `Multiplicative α` transferred from `AddRightMono α`. -/
scoped instance instMulRightMonoMultiplicative {α : Type*} [Add α] [LE α] [AddRightMono α] :
    MulRightMono (Multiplicative α) where
  elim a b c (h : b ≤ c) :=
    show (b * a).toAdd ≤ (c * a).toAdd from add_le_add_left (show b.toAdd ≤ c.toAdd from h) a.toAdd

/-- Concrete strict global power drop on `Multiplicative ℕ+`: `setPow univ 2 ⊂ setPow univ 1`. -/
theorem setPow_univ_two_strictSubset_one_multiplicative_pnat :
    setPow (Set.univ : Set (Multiplicative ℕ+)) 2 ⊂
      setPow (Set.univ : Set (Multiplicative ℕ+)) 1 := by
  refine lt_of_le_of_ne (setPow_univ_anti le_rfl (by decide)) fun h ↦ ?_
  have hmem : Multiplicative.ofAdd (1 : ℕ+) ∈ setPow (Set.univ : Set (Multiplicative ℕ+)) 2 := by
    rw [h]; exact Set.mem_univ _
  obtain ⟨x, -, y, -, hxy⟩ := Set.mem_mul.mp hmem
  have hval : ((x.toAdd + y.toAdd : ℕ+) : ℕ) = 1 :=
    congrArg (fun z : Multiplicative ℕ+ ↦ (z.toAdd : ℕ)) hxy
  have hx : 1 ≤ (x.toAdd : ℕ) := x.toAdd.property; have hy : 1 ≤ (y.toAdd : ℕ) := y.toAdd.property
  simp only [PNat.add_coe] at hval; omega

/-- Existence of a commutative linearly ordered semigroup in `Type u` where
`setPow univ 2 ⊂ setPow univ 1`. -/
theorem exists_setPow_univ_two_strictSubset_one.{u} :
    ∃ (A : Type u) (_ : CommSemigroup A) (_ : LinearOrder A)
      (_ : MulLeftMono A) (_ : MulRightMono A),
      setPow (Set.univ : Set A) 2 ⊂ setPow (Set.univ : Set A) 1 := by
  let mulInst : CommSemigroup (ULift.{u} (Multiplicative ℕ+)) :=
    { mul := fun x y ↦ ⟨x.down * y.down⟩
      mul_assoc := fun x y z ↦ congrArg ULift.up (mul_assoc x.down y.down z.down)
      mul_comm := fun x y ↦ congrArg ULift.up (mul_comm x.down y.down) }
  let ordInst : LinearOrder (ULift.{u} (Multiplicative ℕ+)) :=
    LinearOrder.lift' ULift.down fun _ _ h ↦ ULift.ext h
  let mlInst : MulLeftMono (ULift.{u} (Multiplicative ℕ+)) :=
    ⟨fun a _ _ h ↦ add_le_add_right (show (_ : ℕ+) ≤ _ from h) a.down.toAdd⟩
  let mrInst : MulRightMono (ULift.{u} (Multiplicative ℕ+)) :=
    ⟨fun a _ _ h ↦ add_le_add_left (show (_ : ℕ+) ≤ _ from h) a.down.toAdd⟩
  refine ⟨ULift.{u} (Multiplicative ℕ+), mulInst, ordInst, mlInst, mrInst,
    lt_of_le_of_ne (setPow_univ_anti le_rfl (by decide)) fun h ↦ ?_⟩
  have hmem : ULift.up (Multiplicative.ofAdd (1 : ℕ+)) ∈
      setPow (Set.univ : Set (ULift.{u} (Multiplicative ℕ+))) 2 := by
    rw [h]; exact Set.mem_univ _
  obtain ⟨x, -, y, -, hxy⟩ := Set.mem_mul.mp hmem
  have hval : ((x.down.toAdd + y.down.toAdd : ℕ+) : ℕ) = 1 :=
    congrArg (fun z : ULift.{u} (Multiplicative ℕ+) ↦ (z.down.toAdd : ℕ)) hxy
  have hx : 1 ≤ (x.down.toAdd : ℕ) := x.down.toAdd.property
  have hy : 1 ≤ (y.down.toAdd : ℕ) := y.down.toAdd.property
  simp only [PNat.add_coe] at hval; omega

end MonoidAndOrderPowers

/-! ### 2. Kehayopulu Downward-Closure Product Calculus & `LowerMulSet A` -/

section DownClosureExtras

/-- On a preordered type, `downClosure S` coincides with `(lowerClosure S : Set A)`. -/
theorem downClosure_eq_lowerClosure {A : Type*} [Preorder A] (S : Set A) :
    downClosure S = (lowerClosure S : Set A) := rfl

/-- Downward closure of a binary intersection lies in the intersection of downward closures. -/
theorem downClosure_inter_subset_inter {A : Type*} [LE A] (S T : Set A) :
    downClosure (S ∩ T) ⊆ downClosure S ∩ downClosure T :=
  Set.subset_inter (downClosure_mono Set.inter_subset_left)
    (downClosure_mono Set.inter_subset_right)

/-- Downward closure of an indexed intersection lies in the intersection of downward closures. -/
theorem downClosure_iInter_subset {A : Type*} [LE A] {ι : Sort*} (S : ι → Set A) :
    downClosure (⋂ i, S i) ⊆ ⋂ i, downClosure (S i) :=
  Set.subset_iInter fun i ↦ downClosure_mono (Set.iInter_subset S i)

end DownClosureExtras

section LowerMulBasic

variable {A : Type*} [Semigroup A] [Preorder A]

/-- Downward-closed subset product `lowerMul S T = downClosure (S * T)`. -/
@[expose] def lowerMul (S T : Set A) : Set A := downClosure (S * T)

/-- Definitional formula for `PaperLib.OrderedSemigroup.lowerMul`. -/
theorem lowerMul_def (S T : Set A) : lowerMul S T = downClosure (S * T) := rfl

@[simp, grind =] theorem mem_lowerMul {S T : Set A} {x : A} :
    x ∈ lowerMul S T ↔ ∃ y ∈ S * T, x ≤ y := Iff.rfl

/-- Inclusion monotonicity of `PaperLib.OrderedSemigroup.lowerMul` in both arguments. -/
theorem lowerMul_mono {S₁ S₂ T₁ T₂ : Set A} (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) :
    lowerMul S₁ T₁ ⊆ lowerMul S₂ T₂ := downClosure_mono (Set.mul_subset_mul hS hT)

/-- Any subset `U ⊆ S * T` is contained in `lowerMul S T`. -/
theorem subset_lowerMul_of_mul_subset {U S T : Set A} (h : U ⊆ S * T) : U ⊆ lowerMul S T :=
  h.trans (subset_downClosure _)

/-- If `U` is a lower set and `S * T ⊆ U`, then `lowerMul S T ⊆ U`. -/
theorem lowerMul_subset_of_mul_subset {S T U : Set A} (hU : IsLowerSet U) (h : S * T ⊆ U) :
    lowerMul S T ⊆ U := (downClosure_subset_iff hU).mpr h

end LowerMulBasic

section KehayopuluCalculus

variable {A : Type*} [Semigroup A] [Preorder A] [MulLeftMono A] [MulRightMono A]

/-- Kehayopulu's product inclusion `downClosure S * downClosure T ⊆ downClosure (S * T)`. -/
theorem downClosure_mul_downClosure_subset (S T : Set A) :
    downClosure S * downClosure T ⊆ downClosure (S * T) := by
  rintro _ ⟨x, ⟨s, hs, hxs⟩, y, ⟨t, ht, hyt⟩, rfl⟩
  exact ⟨s * t, Set.mul_mem_mul hs ht, mul_le_mul' hxs hyt⟩

/-- Kehayopulu's left absorption: `downClosure (downClosure S * T) = downClosure (S * T)`. -/
theorem downClosure_downClosure_mul (S T : Set A) :
    downClosure (downClosure S * T) = downClosure (S * T) :=
  Set.Subset.antisymm
    ((downClosure_subset_iff (isLowerSet_downClosure _)).mpr
      ((Set.mul_subset_mul_left (subset_downClosure T)).trans
        (downClosure_mul_downClosure_subset S T)))
    (downClosure_mono (Set.mul_subset_mul_right (subset_downClosure S)))

/-- Kehayopulu's right absorption: `downClosure (S * downClosure T) = downClosure (S * T)`. -/
theorem downClosure_mul_downClosure (S T : Set A) :
    downClosure (S * downClosure T) = downClosure (S * T) :=
  Set.Subset.antisymm
    ((downClosure_subset_iff (isLowerSet_downClosure _)).mpr
      ((Set.mul_subset_mul_right (subset_downClosure S)).trans
        (downClosure_mul_downClosure_subset S T)))
    (downClosure_mono (Set.mul_subset_mul_left (subset_downClosure T)))

/-- Kehayopulu's two-sided absorption:
`downClosure (downClosure S * downClosure T) = downClosure (S * T)`. -/
theorem downClosure_downClosure_mul_downClosure (S T : Set A) :
    downClosure (downClosure S * downClosure T) = downClosure (S * T) := by
  rw [downClosure_downClosure_mul, downClosure_mul_downClosure]

/-- Kehayopulu's power identity for `1 ≤ m`:
`downClosure (setPow (downClosure S) m) = downClosure (setPow S m)`. -/
theorem downClosure_setPow (S : Set A) {m : ℕ} (hm : 1 ≤ m) :
    downClosure (setPow (downClosure S) m) = downClosure (setPow S m) := by
  induction m, hm using Nat.le_induction with
  | base => rw [setPow_one, setPow_one, downClosure_idem]
  | succ k hk ih =>
    calc downClosure (setPow (downClosure S) (k + 1))
        = downClosure (setPow (downClosure S) k * downClosure S) := by rw [setPow_succ _ hk]
      _ = downClosure (setPow (downClosure S) k * S) := downClosure_mul_downClosure _ S
      _ = downClosure (downClosure (setPow (downClosure S) k) * S) :=
          (downClosure_downClosure_mul _ S).symm
      _ = downClosure (downClosure (setPow S k) * S) := by rw [ih]
      _ = downClosure (setPow S k * S) := downClosure_downClosure_mul _ S
      _ = downClosure (setPow S (k + 1)) := by rw [setPow_succ S hk]

/-- Associativity of `PaperLib.OrderedSemigroup.lowerMul`. -/
theorem lowerMul_assoc (S T W : Set A) :
    lowerMul (lowerMul S T) W = lowerMul S (lowerMul T W) := by
  simp only [lowerMul_def, downClosure_downClosure_mul, downClosure_mul_downClosure, mul_assoc]

end KehayopuluCalculus

/-- Wrapper equipping `Set A` with Kehayopulu's downward-closed multiplication
`S * T = downClosure (S * T)` and inclusion order `⊆`. -/
@[ext] structure LowerMulSet (A : Type*) where
  /-- Underlying subset of `A`. -/
  carrier : Set A

namespace LowerMulSet

section Basic

variable {A : Type*}

instance : SetLike (LowerMulSet A) A :=
  ⟨LowerMulSet.carrier, fun S T h ↦ by cases S; cases T; congr⟩

@[simp] theorem mem_mk (S : Set A) (x : A) : x ∈ (⟨S⟩ : LowerMulSet A) ↔ x ∈ S := Iff.rfl

@[simp] theorem coe_mk (S : Set A) : ((⟨S⟩ : LowerMulSet A) : Set A) = S := rfl

instance : PartialOrder (LowerMulSet A) := .ofSetLike (LowerMulSet A)

/-- Partial order on `LowerMulSet A` coincides with subset inclusion on underlying sets. -/
@[grind =] theorem le_iff_subset {S T : LowerMulSet A} :
    S ≤ T ↔ (S : Set A) ⊆ (T : Set A) := Iff.rfl

end Basic

section OrderedSemigroup

variable {A : Type*} [Semigroup A] [Preorder A] [MulLeftMono A] [MulRightMono A]

instance : Semigroup (LowerMulSet A) where
  mul S T := ⟨lowerMul (S : Set A) (T : Set A)⟩
  mul_assoc S T W := LowerMulSet.ext (lowerMul_assoc (S : Set A) (T : Set A) (W : Set A))

@[simp, grind =] theorem coe_mul (S T : LowerMulSet A) :
    ((S * T : LowerMulSet A) : Set A) = downClosure ((S : Set A) * (T : Set A)) := rfl

instance : MulLeftMono (LowerMulSet A) where elim _ _ _ hT := lowerMul_mono Set.Subset.rfl hT

instance : MulRightMono (LowerMulSet A) where elim _ _ _ hS := lowerMul_mono hS Set.Subset.rfl

/-- For `2 ≤ m`, `((elemPow S m : LowerMulSet A) : Set A) = downClosure (setPow S m)`. -/
theorem coe_elemPow_of_two_le (S : LowerMulSet A) {m : ℕ} (hm : 2 ≤ m) :
    ((elemPow S m : LowerMulSet A) : Set A) = downClosure (setPow (S : Set A) m) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [elemPow_succ S (by omega), coe_mul, ih, downClosure_downClosure_mul,
      ← setPow_succ (S : Set A) (by omega)]

/-- For `1 ≤ m`, `((elemPow S m : LowerMulSet A) : Set A) ⊆ downClosure (setPow S m)`. -/
theorem coe_elemPow_subset (S : LowerMulSet A) {m : ℕ} (hm : 1 ≤ m) :
    ((elemPow S m : LowerMulSet A) : Set A) ⊆ downClosure (setPow (S : Set A) m) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [elemPow_one, setPow_one]; exact subset_downClosure _
  · exact (coe_elemPow_of_two_le S hm2).subset

/-- For lower `S` and `1 ≤ m`,
`((elemPow S m : LowerMulSet A) : Set A) = downClosure (setPow S m)`. -/
theorem coe_elemPow {S : LowerMulSet A} (hS : IsLowerSet (S : Set A)) {m : ℕ} (hm : 1 ≤ m) :
    ((elemPow S m : LowerMulSet A) : Set A) = downClosure (setPow (S : Set A) m) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [elemPow_one, setPow_one]; exact (IsLowerSet.downClosure_eq hS).symm
  · exact coe_elemPow_of_two_le S hm2

/-- Every `X ∈ setPow U m` (`1 ≤ m`) satisfies
`(X : Set A) ⊆ downClosure (setPow (⋃ S ∈ U, (S : Set A)) m)`. -/
theorem setPow_coe_subset (U : Set (LowerMulSet A)) {m : ℕ} (hm : 1 ≤ m) :
    ∀ X ∈ setPow U m, (X : Set A) ⊆ downClosure (setPow (⋃ S ∈ U, (S : Set A)) m) := by
  set W : Set A := ⋃ S ∈ U, (S : Set A)
  induction m, hm using Nat.le_induction with
  | base =>
    intro X hX; rw [setPow_one] at hX ⊢
    exact (Set.subset_biUnion_of_mem (u := fun S : LowerMulSet A ↦ (S : Set A)) hX).trans
      (subset_downClosure W)
  | succ k hk ih =>
    intro X hX; rw [setPow_succ U hk] at hX; obtain ⟨Y, hY, Z, hZ, rfl⟩ := Set.mem_mul.mp hX
    have hYZ : (Y : Set A) * (Z : Set A) ⊆ downClosure (setPow W k) * W :=
      Set.mul_subset_mul (ih Y hY)
        (Set.subset_biUnion_of_mem (u := fun S : LowerMulSet A ↦ (S : Set A)) hZ)
    calc ((Y * Z : LowerMulSet A) : Set A) = downClosure ((Y : Set A) * (Z : Set A)) := coe_mul Y Z
      _ ⊆ downClosure (downClosure (setPow W k) * W) := downClosure_mono hYZ
      _ = downClosure (setPow W (k + 1)) := by rw [downClosure_downClosure_mul, setPow_succ W hk]

/-- For `S : Subsemigroup (LowerMulSet A)`, `1 ≤ m`, and `x ∈ setPow (Set.univ : Set ↥S) m`,
`((x : LowerMulSet A) : Set A) ⊆ downClosure (setPow univ m)`. -/
theorem subsemigroup_setPow_univ_coe_subset (S : Subsemigroup (LowerMulSet A)) {m : ℕ}
    (hm : 1 ≤ m) {x : ↥S} (hx : x ∈ setPow (Set.univ : Set ↥S) m) :
    ((x : LowerMulSet A) : Set A) ⊆ downClosure (setPow (Set.univ : Set A) m) := by
  have hx_mem : ∀ k : ℕ, 1 ≤ k → ∀ y ∈ setPow (Set.univ : Set ↥S) k,
      (y : LowerMulSet A) ∈ setPow (Set.univ : Set (LowerMulSet A)) k := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => intro y _; rw [setPow_one]; exact Set.mem_univ _
    | succ n hn ih =>
      intro y hy; rw [setPow_succ _ hn] at hy ⊢; obtain ⟨u, hu, v, _, rfl⟩ := Set.mem_mul.mp hy
      exact Set.mul_mem_mul (ih u hu) (Set.mem_univ (v : LowerMulSet A))
  exact (setPow_coe_subset Set.univ hm (x : LowerMulSet A) (hx_mem m hm x hx)).trans
    (downClosure_mono (setPow_mono (Set.subset_univ _) m))

end OrderedSemigroup

end LowerMulSet

end PaperLib.OrderedSemigroup
