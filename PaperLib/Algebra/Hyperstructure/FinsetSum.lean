module

public import PaperLib.Algebra.Hyperstructure.Hyperideal
public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Multiset.MapFold

/-!
# Finite-Set Hypersums, Unital Krasner Homomorphisms, and Double Distributivity

This module develops three foundational layers on top of the Krasner hyperring hierarchy in
`PaperLib.Algebra.Hyperstructure.KrasnerHyperring`:

1. **Order-independent finite hypersums (`AddCanonicalHypergroup.haddMultiset` and
   `AddCanonicalHypergroup.haddFinset`)**: left-commutativity of `haddLeft` on any
   `AddCanonicalHypergroup` yields multiset and `Finset` hypersums with scalar-zero invariance,
   reversibility (`0 ∈ haddLeft x A ↔ -x ∈ A`), bilateral distributivity over multiplication, and
   setwise pushforward along `HypergroupInclHom` and `HypergroupHom`.
2. **Unital Krasner inclusion homomorphisms (`Hyperstructure.HyperringHom`)**: bundled morphisms of
   unital Krasner hyperrings preserving `0`, `1`, multiplication, and hyperaddition by set
   inclusion (`f '' (x + y) ⊆ f x + f y`), equipped with `MonoidWithZeroHomClass`, trivial-kernel
   and inverse/power preservation over `KrasnerHyperfield`s, and functorial lifts of `RingHom` and
   `KrasnerEquiv`.
3. **Doubly distributive hyperrings (`CommKrasnerHyperring.IsDoublyDistributive`)**: the universal
   one-sided containment `(x + y) * (z + w) ⊆ (x * z + x * w) + (y * z + y * w)` together with
   Bowler and Su's setwise equality predicate `IsDoublyDistributive`, discrete-ring instances, and
   transport along `KrasnerEquiv`.

## Main declarations

- `Polygroup.haddSet_singleton_zero_left`, `Polygroup.haddSet_singleton_zero_right`,
  `Polygroup.zero_mem_haddLeft_iff`, `Polygroup.zero_mem_haddRight_iff`: singleton-zero absorption
  and reversibility on element-set hypersums.
- `AddCanonicalHypergroup.haddLeft_comm`, `AddCanonicalHypergroup.instLeftCommutativeHaddLeft`,
  `AddCanonicalHypergroup.haddMultiset`, `AddCanonicalHypergroup.haddFinset`: order-independent
  multiset and finite-set hypersums with zero-pruning, union, and bijection APIs.
- `NonUnitalKrasnerHyperring.image_mul_left_haddMultiset`,
  `NonUnitalKrasnerHyperring.image_mul_right_haddMultiset`,
  `NonUnitalKrasnerHyperring.image_mul_left_haddFinset`,
  `NonUnitalKrasnerHyperring.image_mul_right_haddFinset`: bilateral distributivity over finite
  hypersums.
- `HypergroupInclHom.image_haddMultiset_subset`, `HypergroupInclHom.image_haddFinset_subset`,
  `HypergroupHom.image_haddMultiset`, `HypergroupHom.image_haddFinset`: morphism pushforward of
  finite hypersums.
- `Hyperstructure.HyperringHom`, `Hyperstructure.HyperringHom.instFunLike`,
  `Hyperstructure.HyperringHom.instMonoidWithZeroHomClass`,
  `Hyperstructure.HyperringHom.map_eq_zero_iff`, `RingHom.toHyperringHom`,
  `KrasnerEquiv.toHyperringHom`: unital Krasner hyperring and hyperfield homomorphisms.
- `CommKrasnerHyperring.image2_mul_hadd_subset`, `CommKrasnerHyperring.IsDoublyDistributive`,
  `DiscreteHyper.isDoublyDistributive`, `KrasnerEquiv.isDoublyDistributive_iff`: double
  distributivity in commutative Krasner hyperrings.

## References

* James Maxwell, *Generalising Kapranov's Theorem For Tropical Geometry Over Hyperfields*,
  arXiv:2108.01524 (2021) (source licensed under CC BY 4.0).
-/

public section

/-! ### Section 1: Element-Set Reversibility and Finite-Set Hypersums -/

namespace Polygroup
variable {H : Type*} [Polygroup H]

/-- Setwise left hyperaddition by `{0}` acts as the identity on every subset of a polygroup. -/
theorem haddSet_singleton_zero_left (A : Set H) : haddSet ({0} : Set H) A = A := by
  rw [haddSet_singleton_left, haddLeft_zero]

/-- Setwise right hyperaddition by `{0}` acts as the identity on every subset of a polygroup. -/
theorem haddSet_singleton_zero_right (A : Set H) : haddSet A ({0} : Set H) = A := by
  rw [haddSet_singleton_right, haddRight_zero]

/-- Zero lies in `haddLeft x A` if and only if `-x ∈ A`. -/
@[grind =] theorem zero_mem_haddLeft_iff {x : H} {A : Set H} :
    (0 : H) ∈ haddLeft x A ↔ -x ∈ A := by
  simp [mem_haddLeft_iff, Polygroup.zero_mem_hadd_iff]

/-- Zero lies in `haddRight A y` if and only if `-y ∈ A`. -/
@[grind =] theorem zero_mem_haddRight_iff {A : Set H} {y : H} :
    (0 : H) ∈ haddRight A y ↔ -y ∈ A := by
  rw [mem_haddRight_iff]
  constructor
  · rintro ⟨a, ha, h0⟩
    rw [Polygroup.zero_mem_hadd_iff_left] at h0
    rwa [h0] at ha
  · intro hy
    exact ⟨-y, hy, Polygroup.zero_mem_neg_hadd y⟩

/-- Left element-set hyperaddition preserves nonemptiness in a polygroup. -/
theorem nonempty_haddLeft (x : H) {A : Set H} (hA : A.Nonempty) : (haddLeft x A).Nonempty := by
  rcases hA with ⟨a, ha⟩
  rcases AddMartyHypergroup.hadd_nonempty x a with ⟨z, hz⟩
  exact ⟨z, mem_haddLeft_iff.mpr ⟨a, ha, hz⟩⟩

/-- Setwise hyperaddition preserves nonemptiness in a polygroup. -/
theorem nonempty_haddSet {A B : Set H} (hA : A.Nonempty) (hB : B.Nonempty) :
    (haddSet A B).Nonempty := by
  rcases hA with ⟨a, ha⟩
  rcases hB with ⟨b, hb⟩
  rcases AddMartyHypergroup.hadd_nonempty a b with ⟨z, hz⟩
  exact ⟨z, mem_haddSet_iff.mpr ⟨a, ha, b, hb, hz⟩⟩

end Polygroup

namespace AddCanonicalHypergroup
variable {H : Type*} [AddCanonicalHypergroup H]

/-- Left element-set hyperadditions commute in any additive canonical hypergroup. -/
theorem haddLeft_comm (x y : H) (A : Set H) :
    haddLeft x (haddLeft y A) = haddLeft y (haddLeft x A) := by
  rw [← haddSet_singleton_left, ← haddSet_singleton_left, ← AddMartyHypergroup.haddSet_assoc,
    AddCanonicalHypergroup.haddSet_comm {x} {y}, AddMartyHypergroup.haddSet_assoc,
    haddSet_singleton_left, haddSet_singleton_left]

/-- Left-commutativity instance for `haddLeft` enabling order-independent multiset folds. -/
instance instLeftCommutativeHaddLeft : LeftCommutative (haddLeft (H := H)) :=
  ⟨haddLeft_comm⟩

/-- Order-independent hypersum of a finite multiset of elements in an `AddCanonicalHypergroup`. -/
def haddMultiset (m : Multiset H) : Set H :=
  m.foldr haddLeft {0}

/-- Unfolding identity for `haddMultiset`. -/
lemma haddMultiset_def (m : Multiset H) : haddMultiset m = m.foldr haddLeft {0} := by rfl

/-- Hypersum of the empty multiset is `{0}`. -/
@[simp, grind =] theorem haddMultiset_zero : haddMultiset (0 : Multiset H) = {0} := by rfl

/-- Hypersum of a `cons` multiset unfolds via `haddLeft`. -/
@[simp, grind =] theorem haddMultiset_cons (x : H) (m : Multiset H) :
    haddMultiset (x ::ₘ m) = haddLeft x (haddMultiset m) := by
  simp [haddMultiset_def]

/-- Hypersum of a singleton multiset `{x}` is `{x}`. -/
@[simp, grind =] theorem haddMultiset_singleton (x : H) :
    haddMultiset ({x} : Multiset H) = {x} := by
  rw [← Multiset.cons_zero, haddMultiset_cons, haddMultiset_zero, haddLeft_singleton,
    Polygroup.hadd_zero]

/-- On a coerced list, `haddMultiset` coincides with `haddList`. -/
theorem haddMultiset_coe_list (l : List H) : haddMultiset (l : Multiset H) = haddList l := by
  induction l with
  | nil => simp [haddList_nil]
  | cons x xs ih => rw [← Multiset.cons_coe, haddMultiset_cons, ih, Polygroup.haddList_cons]

/-- Every multiset hypersum in an `AddCanonicalHypergroup` is nonempty. -/
theorem haddMultiset_nonempty (m : Multiset H) : (haddMultiset m).Nonempty := by
  induction m using Multiset.induction_on with
  | empty => exact Set.singleton_nonempty 0
  | cons x s ih =>
    rw [haddMultiset_cons]
    exact Polygroup.nonempty_haddLeft x ih

/-- Hypersum of a sum of multisets equals the setwise hypersum of their hypersums. -/
theorem haddMultiset_add (m₁ m₂ : Multiset H) :
    haddMultiset (m₁ + m₂) = haddSet (haddMultiset m₁) (haddMultiset m₂) := by
  induction m₁ using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.cons_add, haddMultiset_cons, haddMultiset_cons, ih, ← haddSet_singleton_left,
      ← haddSet_singleton_left, AddMartyHypergroup.haddSet_assoc]

/-- Negation commutes setwise with `haddMultiset`. -/
theorem image_neg_haddMultiset (m : Multiset H) :
    (- ·) '' haddMultiset m = haddMultiset (m.map (- ·)) := by
  induction m using Multiset.induction_on with
  | empty => simp [Polygroup.neg_zero]
  | cons x s ih =>
    rw [Multiset.map_cons, haddMultiset_cons, haddMultiset_cons, ← haddSet_singleton_left,
      ← haddSet_singleton_left, AddCanonicalHypergroup.image_neg_haddSet, Set.image_singleton, ih]

/-- Order-independent hypersum of a `Finset`-indexed family in an `AddCanonicalHypergroup`. -/
def haddFinset {ι : Type*} (s : Finset ι) (g : ι → H) : Set H :=
  haddMultiset (s.val.map g)

/-- Unfolding identity for `haddFinset`. -/
lemma haddFinset_def {ι : Type*} (s : Finset ι) (g : ι → H) :
    haddFinset s g = haddMultiset (s.val.map g) := by rfl

/-- Hypersum over the empty `Finset` is `{0}`. -/
@[simp, grind =] theorem haddFinset_empty {ι : Type*} (g : ι → H) :
    haddFinset (∅ : Finset ι) g = {0} := by rfl

/-- Hypersum over a singleton `Finset` `{i}` is `{g i}`. -/
@[simp, grind =] theorem haddFinset_singleton {ι : Type*} (i : ι) (g : ι → H) :
    haddFinset ({i} : Finset ι) g = {g i} := by
  simp [haddFinset_def]

/-- Inserting a fresh index into `haddFinset` applies `haddLeft`. -/
theorem haddFinset_insert {ι : Type*} [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s)
    (g : ι → H) : haddFinset (insert i s) g = haddLeft (g i) (haddFinset s g) := by
  simp [haddFinset_def, Finset.insert_val_of_notMem hi]

/-- Every `Finset` hypersum in an `AddCanonicalHypergroup` is nonempty. -/
theorem haddFinset_nonempty {ι : Type*} (s : Finset ι) (g : ι → H) :
    (haddFinset s g).Nonempty :=
  haddMultiset_nonempty _

/-- Pointwise congruence for `haddFinset`. -/
theorem haddFinset_congr {ι : Type*} {s₁ s₂ : Finset ι} {g₁ g₂ : ι → H} (hs : s₁ = s₂)
    (hg : ∀ i ∈ s₂, g₁ i = g₂ i) : haddFinset s₁ g₁ = haddFinset s₂ g₂ := by
  subst hs
  simp only [haddFinset_def]
  congr 1
  exact Multiset.map_congr rfl hg

/-- Hypersum of the constant zero family over any `Finset` is `{0}`. -/
@[simp] theorem haddFinset_zero_const {ι : Type*} (s : Finset ι) :
    haddFinset s (fun _ ↦ (0 : H)) = {0} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [haddFinset_insert hi, ih, Polygroup.haddLeft_zero]

/-- Disjoint union splits `haddFinset` into a setwise hypersum `haddSet`. -/
theorem haddFinset_union_disjoint {ι : Type*} [DecidableEq ι] {s₁ s₂ : Finset ι}
    (hd : Disjoint s₁ s₂) (g : ι → H) :
    haddFinset (s₁ ∪ s₂) g = haddSet (haddFinset s₁ g) (haddFinset s₂ g) := by
  induction s₁ using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rcases Finset.disjoint_insert_left.mp hd with ⟨his₂, hdt⟩
    have hiun : i ∉ t ∪ s₂ := Finset.notMem_union.mpr ⟨hi, his₂⟩
    rw [Finset.insert_union, haddFinset_insert hiun, haddFinset_insert hi, ih hdt,
      ← haddSet_singleton_left, ← haddSet_singleton_left, AddMartyHypergroup.haddSet_assoc]

/-- Extending a `Finset` by zero-valued terms leaves `haddFinset` unchanged. -/
theorem haddFinset_subset_of_eq_zero {ι : Type*} {s t : Finset ι} {g : ι → H} (hst : s ⊆ t)
    (hz : ∀ i ∈ t, i ∉ s → g i = 0) : haddFinset s g = haddFinset t g := by
  classical
  have hdisj : Disjoint s (t \ s) := disjoint_sdiff_self_right
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, haddFinset_union_disjoint hdisj]
  have hzero : haddFinset (t \ s) g = {0} := by
    rw [haddFinset_congr rfl (g₂ := fun _ ↦ (0 : H))]
    · exact haddFinset_zero_const _
    · intro i hi
      rcases Finset.mem_sdiff.mp hi with ⟨hit, hins⟩
      exact hz i hit hins
  rw [hzero, Polygroup.haddSet_singleton_zero_right]

/-- Filtering out zero terms preserves `haddFinset`. -/
theorem haddFinset_filter_ne_zero {ι : Type*} (s : Finset ι) (g : ι → H)
    [DecidablePred (fun i ↦ g i ≠ 0)] :
    haddFinset (s.filter fun i ↦ g i ≠ 0) g = haddFinset s g := by
  refine haddFinset_subset_of_eq_zero (Finset.filter_subset _ s) ?_
  intro i hi hnot
  by_contra hne
  exact hnot (Finset.mem_filter.mpr ⟨hi, hne⟩)

/-- Reindexing `haddFinset` along a `Function.Embedding`. -/
theorem haddFinset_map {ι ι' : Type*} (s : Finset ι) (e : ι ↪ ι') (g : ι' → H) :
    haddFinset (s.map e) g = haddFinset s (g ∘ e) := by
  simp [haddFinset_def, Finset.map_val, Multiset.map_map]

/-- Reindexing `haddFinset` along an equivalence `ι ≃ ι'`. -/
theorem haddFinset_equiv {ι ι' : Type*} (e : ι ≃ ι') (s : Finset ι) (t : Finset ι')
    (hst : ∀ i, i ∈ s ↔ e i ∈ t) (g : ι → H) (g' : ι' → H) (hg : ∀ i ∈ s, g i = g' (e i)) :
    haddFinset s g = haddFinset t g' := by
  have ht : t = s.map e.toEmbedding := by
    ext j
    obtain ⟨i, rfl⟩ := e.surjective j
    simp [← hst i]
  subst ht
  rw [haddFinset_map]
  exact haddFinset_congr rfl hg

/-- Negation commutes setwise with `haddFinset`. -/
theorem image_neg_haddFinset {ι : Type*} (s : Finset ι) (g : ι → H) :
    (- ·) '' haddFinset s g = haddFinset s (fun i ↦ -g i) := by
  rw [haddFinset_def, haddFinset_def, image_neg_haddMultiset, Multiset.map_map]
  rfl

/-- On `DiscreteHyper G` over an `AddCommGroup`, `haddFinset` evaluates to the singleton sum. -/
theorem haddFinset_discreteHyper {ι G : Type*} [AddCommGroup G] (s : Finset ι) (g : ι → G) :
    haddFinset s (fun i ↦ DiscreteHyper.mk (g i)) = {DiscreteHyper.mk (∑ i ∈ s, g i)} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [DiscreteHyper.mk_zero]
  | insert i t hi ih =>
    rw [haddFinset_insert hi, Finset.sum_insert hi, ih, haddLeft_singleton, DiscreteHyper.hadd_mk]

end AddCanonicalHypergroup

/-! ### Section 2: Distributivity and Homomorphism Pushforward of Finite Hypersums -/

namespace NonUnitalKrasnerHyperring
variable {R : Type*} [NonUnitalKrasnerHyperring R]

/-- Left multiplication distributes over `haddMultiset`. -/
theorem image_mul_left_haddMultiset (x : R) (m : Multiset R) :
    (x * ·) '' AddCanonicalHypergroup.haddMultiset m =
      AddCanonicalHypergroup.haddMultiset (m.map (x * ·)) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.map_cons, AddCanonicalHypergroup.haddMultiset_cons,
      AddCanonicalHypergroup.haddMultiset_cons, image_mul_left_haddLeft, ih]

/-- Right multiplication distributes over `haddMultiset`. -/
theorem image_mul_right_haddMultiset (m : Multiset R) (z : R) :
    (· * z) '' AddCanonicalHypergroup.haddMultiset m =
      AddCanonicalHypergroup.haddMultiset (m.map (· * z)) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.map_cons, AddCanonicalHypergroup.haddMultiset_cons,
      AddCanonicalHypergroup.haddMultiset_cons, ← haddSet_singleton_left,
      ← haddSet_singleton_left, image_mul_right_haddSet, Set.image_singleton, ih]

/-- Left multiplication distributes over `haddFinset`. -/
theorem image_mul_left_haddFinset {ι : Type*} (x : R) (s : Finset ι) (g : ι → R) :
    (x * ·) '' AddCanonicalHypergroup.haddFinset s g =
      AddCanonicalHypergroup.haddFinset s (fun i ↦ x * g i) := by
  rw [AddCanonicalHypergroup.haddFinset_def, AddCanonicalHypergroup.haddFinset_def,
    image_mul_left_haddMultiset, Multiset.map_map]
  rfl

/-- Right multiplication distributes over `haddFinset`. -/
theorem image_mul_right_haddFinset {ι : Type*} (s : Finset ι) (g : ι → R) (z : R) :
    (· * z) '' AddCanonicalHypergroup.haddFinset s g =
      AddCanonicalHypergroup.haddFinset s (fun i ↦ g i * z) := by
  rw [AddCanonicalHypergroup.haddFinset_def, AddCanonicalHypergroup.haddFinset_def,
    image_mul_right_haddMultiset, Multiset.map_map]
  rfl

end NonUnitalKrasnerHyperring

namespace HypergroupInclHom
variable {H H' : Type*} [AddCanonicalHypergroup H] [AddCanonicalHypergroup H']

/-- Inclusion homomorphisms send multiset hypersums into the mapped multiset hypersum. -/
theorem image_haddMultiset_subset (f : HypergroupInclHom H H') (m : Multiset H) :
    f '' AddCanonicalHypergroup.haddMultiset m ⊆
      AddCanonicalHypergroup.haddMultiset (m.map f) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, AddCanonicalHypergroup.haddMultiset_cons,
      AddCanonicalHypergroup.haddMultiset_cons, ← haddSet_singleton_left, ← haddSet_singleton_left]
    refine (f.image_haddSet_subset {x} _).trans ?_
    rw [Set.image_singleton]
    exact haddSet_mono Set.Subset.rfl ih

/-- Inclusion homomorphisms send `Finset` hypersums into the mapped `Finset` hypersum. -/
theorem image_haddFinset_subset {ι : Type*} (f : HypergroupInclHom H H') (s : Finset ι)
    (g : ι → H) :
    f '' AddCanonicalHypergroup.haddFinset s g ⊆
      AddCanonicalHypergroup.haddFinset s (fun i ↦ f (g i)) := by
  rw [AddCanonicalHypergroup.haddFinset_def, AddCanonicalHypergroup.haddFinset_def]
  simpa [Multiset.map_map] using f.image_haddMultiset_subset (s.val.map g)

end HypergroupInclHom

namespace HypergroupHom
variable {H H' : Type*} [AddCanonicalHypergroup H] [AddCanonicalHypergroup H']

/-- Good homomorphisms commute setwise with `haddMultiset`. -/
theorem image_haddMultiset (f : HypergroupHom H H') (m : Multiset H) :
    f '' AddCanonicalHypergroup.haddMultiset m =
      AddCanonicalHypergroup.haddMultiset (m.map f) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, AddCanonicalHypergroup.haddMultiset_cons,
      AddCanonicalHypergroup.haddMultiset_cons, ← haddSet_singleton_left, ← haddSet_singleton_left,
      f.image_haddSet, Set.image_singleton, ih]

/-- Good homomorphisms commute setwise with `haddFinset`. -/
theorem image_haddFinset {ι : Type*} (f : HypergroupHom H H') (s : Finset ι) (g : ι → H) :
    f '' AddCanonicalHypergroup.haddFinset s g =
      AddCanonicalHypergroup.haddFinset s (fun i ↦ f (g i)) := by
  rw [AddCanonicalHypergroup.haddFinset_def, AddCanonicalHypergroup.haddFinset_def,
    f.image_haddMultiset, Multiset.map_map]
  rfl

end HypergroupHom

/-! ### Section 3: Unital Krasner Inclusion Homomorphisms (`Hyperstructure.HyperringHom`) -/

namespace Hyperstructure

/-- Bundled unital homomorphism of Krasner hyperrings (and hyperfields): preserves `0`, `1`, and
multiplication, and satisfies `f '' (x + y) ⊆ f x + f y` on hyperaddition. -/
@[ext] structure HyperringHom (R S : Type*) [HyperAdd R] [Zero R] [One R] [Mul R]
    [HyperAdd S] [Zero S] [One S] [Mul S] extends KrasnerInclHom R S where
  /-- Preservation of the multiplicative identity `f 1 = 1`. -/
  map_one' : toFun 1 = 1

namespace HyperringHom

/-- Identity unital Krasner hyperring homomorphism. -/
protected def id (R : Type*) [HyperAdd R] [Zero R] [One R] [Mul R] : HyperringHom R R :=
  ⟨KrasnerInclHom.id R, rfl⟩

section Basic
variable {R S T : Type*} [HyperAdd R] [Zero R] [One R] [Mul R]
  [HyperAdd S] [Zero S] [One S] [Mul S] [HyperAdd T] [Zero T] [One T] [Mul T]

/-- `FunLike` coercion for `Hyperstructure.HyperringHom`. -/
instance instFunLike : FunLike (HyperringHom R S) R S where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with
    | mk f _ =>
      cases g with
      | mk g _ =>
        congr
        exact DFunLike.coe_injective h

/-- Coercion of `toKrasnerInclHom` agrees with the underlying map. -/
@[simp] theorem coe_toKrasnerInclHom (f : HyperringHom R S) : ⇑f.toKrasnerInclHom = f := by rfl

/-- Coercion of `toHypergroupInclHom` agrees with the underlying map. -/
theorem coe_toHypergroupInclHom (f : HyperringHom R S) :
    ⇑f.toHypergroupInclHom = f := by rfl

/-- Evaluation of the identity unital hyperring homomorphism. -/
@[simp, grind =] theorem id_apply (x : R) : HyperringHom.id R x = x := by rfl

/-- A unital Krasner hyperring homomorphism preserves `0`. -/
@[simp, grind =] theorem map_zero (f : HyperringHom R S) : f 0 = 0 := f.map_zero'

/-- A unital Krasner hyperring homomorphism preserves `1`. -/
@[simp, grind =] theorem map_one (f : HyperringHom R S) : f 1 = 1 := f.map_one'

/-- A unital Krasner hyperring homomorphism preserves multiplication. -/
@[simp, grind =] theorem map_mul (f : HyperringHom R S) (x y : R) : f (x * y) = f x * f y :=
  f.map_mul' x y

/-- Setwise inclusion compatibility `f '' (x + y) ⊆ f x + f y`. -/
theorem image_hadd_subset (f : HyperringHom R S) (x y : R) :
    f '' HyperAdd.hadd x y ⊆ HyperAdd.hadd (f x) (f y) :=
  f.toKrasnerInclHom.image_hadd_subset x y

/-- Elementwise inclusion compatibility `z ∈ x + y → f z ∈ f x + f y`. -/
theorem mem_hadd_map (f : HyperringHom R S) {x y z : R} (hz : z ∈ HyperAdd.hadd x y) :
    f z ∈ HyperAdd.hadd (f x) (f y) :=
  f.toKrasnerInclHom.mem_hadd_map hz

/-- Setwise inclusion compatibility on `haddSet`. -/
theorem image_haddSet_subset (f : HyperringHom R S) (A B : Set R) :
    f '' haddSet A B ⊆ haddSet (f '' A) (f '' B) :=
  f.toHypergroupInclHom.image_haddSet_subset A B

/-- Composition of unital Krasner hyperring homomorphisms. -/
protected def comp (g : HyperringHom S T) (f : HyperringHom R S) : HyperringHom R T where
  toKrasnerInclHom := g.toKrasnerInclHom.comp f.toKrasnerInclHom
  map_one' := by change g (f 1) = 1; simp

/-- Evaluation of a composite unital Krasner hyperring homomorphism. -/
@[simp, grind =] theorem comp_apply (g : HyperringHom S T) (f : HyperringHom R S) (x : R) :
    g.comp f x = g (f x) := by rfl

end Basic

section MulZeroOne
variable {R S : Type*} [HyperAdd R] [MulZeroOneClass R] [HyperAdd S] [MulZeroOneClass S]

/-- `MonoidWithZeroHomClass` instance for `HyperringHom`, providing `map_pow`, `map_inv₀`,
`map_div₀`, and `map_zpow₀`. -/
instance instMonoidWithZeroHomClass : MonoidWithZeroHomClass (HyperringHom R S) R S where
  map_mul f := f.map_mul
  map_one f := f.map_one
  map_zero f := f.map_zero

/-- Underlying `MonoidWithZeroHom` of a `HyperringHom`. -/
def toMonoidWithZeroHom (f : HyperringHom R S) : R →*₀ S where
  toFun := f
  map_one' := f.map_one
  map_zero' := f.map_zero
  map_mul' := f.map_mul

/-- Evaluation of `toMonoidWithZeroHom` agrees with `f`. -/
@[simp] theorem toMonoidWithZeroHom_apply (f : HyperringHom R S) (x : R) :
    f.toMonoidWithZeroHom x = f x := by rfl

end MulZeroOne

section Polygroup
variable {R S : Type*} [Polygroup R] [One R] [Mul R] [Polygroup S] [One S] [Mul S]

/-- Every unital Krasner hyperring homomorphism between polygroups preserves negation. -/
@[simp, grind =] theorem map_neg (f : HyperringHom R S) (x : R) : f (-x) = -f x :=
  f.toKrasnerInclHom.map_neg x

end Polygroup

section AddCanonicalHypergroup
variable {R S : Type*} [AddCanonicalHypergroup R] [One R] [Mul R]
  [AddCanonicalHypergroup S] [One S] [Mul S]

/-- `HyperringHom` pushes `haddMultiset` forward by set inclusion. -/
theorem image_haddMultiset_subset (f : HyperringHom R S) (m : Multiset R) :
    f '' AddCanonicalHypergroup.haddMultiset m ⊆
      AddCanonicalHypergroup.haddMultiset (m.map f) :=
  f.toHypergroupInclHom.image_haddMultiset_subset m

/-- `HyperringHom` pushes `haddFinset` forward by set inclusion. -/
theorem image_haddFinset_subset {ι : Type*} (f : HyperringHom R S) (s : Finset ι) (g : ι → R) :
    f '' AddCanonicalHypergroup.haddFinset s g ⊆
      AddCanonicalHypergroup.haddFinset s (fun i ↦ f (g i)) :=
  f.toHypergroupInclHom.image_haddFinset_subset s g

end AddCanonicalHypergroup

section Hyperfield
variable {K L : Type*} [KrasnerHyperfield K] [KrasnerHyperfield L]

/-- Every hyperfield homomorphism has trivial kernel: `f x = 0 ↔ x = 0`. -/
@[grind =] theorem map_eq_zero_iff (f : HyperringHom K L) {x : K} : f x = 0 ↔ x = 0 := by
  constructor
  · intro hfx
    by_contra hx
    have h1 : (1 : L) = f 1 := f.map_one.symm
    rw [← mul_inv_cancel₀ hx, f.map_mul, hfx, zero_mul] at h1
    exact one_ne_zero h1
  · rintro rfl
    exact f.map_zero

/-- Nonzero elements map to nonzero elements under any hyperfield homomorphism. -/
theorem map_ne_zero_iff (f : HyperringHom K L) {x : K} : f x ≠ 0 ↔ x ≠ 0 :=
  f.map_eq_zero_iff.not

/-- Every hyperfield homomorphism preserves multiplicative inverses. -/
@[grind =] theorem map_inv (f : HyperringHom K L) (x : K) : f x⁻¹ = (f x)⁻¹ :=
  map_inv₀ f x

/-- Every hyperfield homomorphism preserves division. -/
@[grind =] theorem map_div (f : HyperringHom K L) (x y : K) : f (x / y) = f x / f y :=
  map_div₀ f x y

/-- Every hyperfield homomorphism preserves integer powers. -/
@[grind =] theorem map_zpow (f : HyperringHom K L) (x : K) (n : ℤ) :
    f (x ^ n) = f x ^ n :=
  map_zpow₀ f x n

end Hyperfield

end HyperringHom
end Hyperstructure

/-- Every unital `RingHom` lifts to a `Hyperstructure.HyperringHom` on `DiscreteHyper`. -/
def RingHom.toHyperringHom {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    Hyperstructure.HyperringHom (DiscreteHyper R) (DiscreteHyper S) where
  toKrasnerInclHom := φ.toKrasnerHom.toInclHom
  map_one' := DiscreteHyper.ext φ.map_one

/-- Unfolding identity for `RingHom.toHyperringHom`. -/
lemma RingHom.toHyperringHom_def {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    φ.toHyperringHom = ⟨φ.toKrasnerHom.toInclHom, DiscreteHyper.ext φ.map_one⟩ := by rfl

/-- Pointwise evaluation of `RingHom.toHyperringHom`. -/
@[simp, grind =] theorem RingHom.toHyperringHom_apply {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (x : DiscreteHyper R) : φ.toHyperringHom x = ⟨φ x.val⟩ := by rfl

/-- Every `KrasnerEquiv` between unital `KrasnerHyperring`s induces a `HyperringHom`. -/
def KrasnerEquiv.toHyperringHom {R S : Type*} [KrasnerHyperring R] [KrasnerHyperring S]
    (e : KrasnerEquiv R S) : Hyperstructure.HyperringHom R S where
  toKrasnerInclHom := e.toInclHom
  map_one' := e.map_one

/-- Pointwise evaluation of `KrasnerEquiv.toHyperringHom`. -/
@[simp, grind =] theorem KrasnerEquiv.toHyperringHom_apply {R S : Type*} [KrasnerHyperring R]
    [KrasnerHyperring S] (e : KrasnerEquiv R S) (x : R) : e.toHyperringHom x = e x := by rfl

/-! ### Section 4: Doubly Distributive Commutative Krasner Hyperrings -/

namespace CommKrasnerHyperring

section Subset
variable {R : Type*} [CommKrasnerHyperring R]

/-- In any commutative Krasner hyperring, the setwise product of two binary hypersums is contained
in the four-term hypersum `(x * z + x * w) + (y * z + y * w)`. -/
theorem image2_mul_hadd_subset (x y z w : R) :
    Set.image2 (· * ·) (HyperAdd.hadd x y) (HyperAdd.hadd z w) ⊆
      haddSet (HyperAdd.hadd (x * z) (x * w)) (HyperAdd.hadd (y * z) (y * w)) := by
  rintro _ ⟨u, hu, v, hv, rfl⟩
  have huv : u * v ∈ HyperAdd.hadd (u * z) (u * w) := by
    rw [← NonUnitalKrasnerHyperring.mul_hadd]
    exact ⟨v, hv, rfl⟩
  have huz : u * z ∈ HyperAdd.hadd (x * z) (y * z) := by
    rw [← NonUnitalKrasnerHyperring.hadd_mul]
    exact ⟨u, hu, rfl⟩
  have huw : u * w ∈ HyperAdd.hadd (x * w) (y * w) := by
    rw [← NonUnitalKrasnerHyperring.hadd_mul]
    exact ⟨u, hu, rfl⟩
  have hmem : u * v ∈ haddSet (HyperAdd.hadd (x * z) (y * z)) (HyperAdd.hadd (x * w) (y * w)) :=
    mem_haddSet_iff.mpr ⟨u * z, huz, u * w, huw, huv⟩
  have hswap : haddSet (HyperAdd.hadd (x * z) (y * z)) (HyperAdd.hadd (x * w) (y * w)) =
      haddSet (HyperAdd.hadd (x * z) (x * w)) (HyperAdd.hadd (y * z) (y * w)) := by
    rw [← haddSet_singleton_singleton (x * z) (y * z),
      ← haddSet_singleton_singleton (x * w) (y * w),
      ← haddSet_singleton_singleton (x * z) (x * w),
      ← haddSet_singleton_singleton (y * z) (y * w),
      AddMartyHypergroup.haddSet_assoc,
      ← AddMartyHypergroup.haddSet_assoc {y * z},
      AddCanonicalHypergroup.haddSet_comm {y * z} {x * w},
      AddMartyHypergroup.haddSet_assoc, ← AddMartyHypergroup.haddSet_assoc]
  exact hswap ▸ hmem

end Subset

/-- A commutative Krasner hyperring is *doubly distributive* (in the sense of Bowler and Su,
*Journal of Algebra* 574 (2021), 669–698) if setwise multiplication distributes with equality over
two binary hypersums: `(x + y) * (z + w) = (x * z + x * w) + (y * z + y * w)`. -/
def IsDoublyDistributive (R : Type*) [CommKrasnerHyperring R] : Prop :=
  ∀ x y z w : R, Set.image2 (· * ·) (HyperAdd.hadd x y) (HyperAdd.hadd z w) =
    haddSet (HyperAdd.hadd (x * z) (x * w)) (HyperAdd.hadd (y * z) (y * w))

/-- Unfolding identity for `CommKrasnerHyperring.IsDoublyDistributive`. -/
lemma isDoublyDistributive_def (R : Type*) [CommKrasnerHyperring R] :
    IsDoublyDistributive R =
      ∀ x y z w : R, Set.image2 (· * ·) (HyperAdd.hadd x y) (HyperAdd.hadd z w) =
        haddSet (HyperAdd.hadd (x * z) (x * w)) (HyperAdd.hadd (y * z) (y * w)) := by rfl

/-- Characterization of `CommKrasnerHyperring.IsDoublyDistributive`. -/
@[simp, grind =] theorem isDoublyDistributive_iff {R : Type*} [CommKrasnerHyperring R] :
    IsDoublyDistributive R ↔
      ∀ x y z w : R, Set.image2 (· * ·) (HyperAdd.hadd x y) (HyperAdd.hadd z w) =
        haddSet (HyperAdd.hadd (x * z) (x * w)) (HyperAdd.hadd (y * z) (y * w)) := by rfl

end CommKrasnerHyperring

/-- Every commutative ring equipped with discrete hyperaddition is doubly distributive. -/
theorem DiscreteHyper.isDoublyDistributive {R : Type*} [CommRing R] :
    CommKrasnerHyperring.IsDoublyDistributive (DiscreteHyper R) := by
  intro ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨w⟩
  rw [DiscreteHyper.hadd_mk, DiscreteHyper.hadd_mk, Set.image2_singleton_left,
    Set.image_singleton, ← DiscreteHyper.mk_mul, ← DiscreteHyper.mk_mul, ← DiscreteHyper.mk_mul,
    ← DiscreteHyper.mk_mul, DiscreteHyper.hadd_mk, DiscreteHyper.hadd_mk,
    haddSet_singleton_singleton, DiscreteHyper.hadd_mk, ← DiscreteHyper.mk_mul]
  congr 2
  simp [mul_add, add_mul, add_assoc, add_left_comm]

private lemma isDoublyDistributive_of_krasnerEquiv {R S : Type*} [CommKrasnerHyperring R]
    [CommKrasnerHyperring S] (f : KrasnerEquiv R S)
    (hR : CommKrasnerHyperring.IsDoublyDistributive R) :
    CommKrasnerHyperring.IsDoublyDistributive S := by
  intro x y z w
  obtain ⟨x, rfl⟩ := EquivLike.surjective f x
  obtain ⟨y, rfl⟩ := EquivLike.surjective f y
  obtain ⟨z, rfl⟩ := EquivLike.surjective f z
  obtain ⟨w, rfl⟩ := EquivLike.surjective f w
  rw [← f.image_hadd, ← f.image_hadd, Set.image2_image_left, Set.image2_image_right]
  have hmul : Set.image2 (fun a b ↦ f a * f b) (HyperAdd.hadd x y) (HyperAdd.hadd z w) =
      f '' Set.image2 (· * ·) (HyperAdd.hadd x y) (HyperAdd.hadd z w) := by
    ext u
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, f.map_mul a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, (f.map_mul a b).symm⟩
  rw [hmul, hR x y z w, ← f.coe_toKrasnerHom, f.toKrasnerHom.image_haddSet, f.coe_toKrasnerHom,
    f.image_hadd, f.image_hadd, f.map_mul, f.map_mul, f.map_mul, f.map_mul]

/-- Double distributivity is invariant under `KrasnerEquiv`. -/
theorem KrasnerEquiv.isDoublyDistributive_iff {R S : Type*} [CommKrasnerHyperring R]
    [CommKrasnerHyperring S] (e : KrasnerEquiv R S) :
    CommKrasnerHyperring.IsDoublyDistributive R ↔
      CommKrasnerHyperring.IsDoublyDistributive S :=
  ⟨isDoublyDistributive_of_krasnerEquiv e, isDoublyDistributive_of_krasnerEquiv e.symm⟩
