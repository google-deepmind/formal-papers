module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The Boolean Semifield, Golan's Theorem, and Zero-Sum-Free Semirings

This module develops reusable infrastructure for zero-sum-free (negative-free) additive monoids
and semirings, the Boolean semifield `BoolSemifield` ($\mathbb{B} = \{0, 1\}$ with $1 + 1 = 1$),
Golan's theorem on semiring homomorphisms to $\mathbb{B}$, the Grothendieck group completion
$\mathbb{Z} \otimes_{\mathbb{N}} M$, Borger's $\mathbb{B}$-tensor vanishing criterion, and
the characterization of universally zero-sum-free semirings.

## Main declarations

* `IsZeroSumFree`: typeclass for additive monoids with `a + b = 0 → a = 0 ∧ b = 0`, together
  with canonical instances (`ℕ`, `ℚ≥0`, `ℝ≥0`, `CanonicallyOrderedAdd`, idempotent monoids,
  `Prod`, `Pi`, `Finsupp`, `DFinsupp`, `AddSubmonoid`, `Submodule`, `ULift`, `Shrink`),
  `Finset.sum_eq_zero_iff_of_isZeroSumFree`, `subsingleton_of_addGroup_of_isZeroSumFree`, and
  positive/negative witnesses.
* `BoolSemifield`: the two-element semifield $\mathbb{B} = \{0, 1\}$ with $1 + 1 = 1$, equipped
  with `Semifield`, `LinearOrder`, `CanonicallyOrderedAdd`, `OrderBot`, `OrderTop`,
  `DistribLattice`, `IsZeroSumFree`, and `IsLocalRing`.
* `BoolSemifield.castRingHom`, `BoolSemifield.one_add_one_iff_forall_add_idem`,
  `BoolSemifield.one_add_one_iff_nonempty_ringHom`, `BoolSemifield.ofZeroSumFreeDomain`:
  identification of additively idempotent semirings with $\mathbb{B}$-algebras and canonical
  Boolean characters of zero-sum-free domains.
* `BoolSemifield.nonempty_ringHom_iff`, `BoolSemifield.nonempty_ringHom_of_isZeroSumFree`,
  `BoolSemifield.exists_algHom_of_nontrivial`: Golan's sharp criterion and existence of
  $\mathbb{B}$-valued homomorphisms for nontrivial zero-sum-free commutative semirings and
  nontrivial commutative $\mathbb{B}$-algebras.
* `TensorProduct.int_tensor_eq_sub`, `TensorProduct.intTensorAddEquivGrothendieck`,
  `TensorProduct.mk_int_one_eq_iff`, `TensorProduct.injective_mk_int_one_iff_isCancelAdd`,
  `TensorProduct.intLift`, `TensorProduct.intLift_injective_of_injective`,
  `TensorProduct.intTensorEquivAddSubgroupClosure`: group completion
  $\mathbb{Z} \otimes_{\mathbb{N}} M$ and embedding into ambient abelian groups.
* `TensorProduct.subsingleton_boolSemifield_tensor_iff`,
  `TensorProduct.subsingleton_int_tensor_iff`, `IsZeroSumFree.of_exists_add_one_eq_self`,
  `CommSemiring.universally_isZeroSumFree_tfae`: Borger's $\mathbb{B}$-tensor vanishing
  criterion and the equivalence of universal zero-sum-freeness,
  $\mathbb{Z} \otimes_{\mathbb{N}} R = 0$, and $\exists r \in R,\, r + 1 = r$.

## References

* Ayush Kumar Tewari, *Fundamental Theorem of Projective Geometry over Semirings*,
  arXiv:2108.01918 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

open scoped NNReal TensorProduct

/-! ### Zero-Sum-Free (Negative-Free) Additive Monoids -/

/-- An additive magma with zero is *zero-sum-free* (or *negative-free*) if `a + b = 0` forces
`a = 0` and `b = 0`. -/
class IsZeroSumFree (M : Type*) [AddZeroClass M] : Prop where
  /-- If a sum is zero, the left summand is zero. -/
  eq_zero_of_add_eq_zero_left : ∀ {a b : M}, a + b = 0 → a = 0
  /-- If a sum is zero, the right summand is zero. -/
  eq_zero_of_add_eq_zero_right : ∀ {a b : M}, a + b = 0 → b = 0

section IsZeroSumFree

/-- Characterization of `IsZeroSumFree M` by vanishing of both summands whenever a binary sum
vanishes. -/
theorem isZeroSumFree_iff (M : Type*) [AddZeroClass M] :
    IsZeroSumFree M ↔ ∀ {a b : M}, a + b = 0 → a = 0 ∧ b = 0 :=
  ⟨fun h _ _ hab ↦ ⟨h.eq_zero_of_add_eq_zero_left hab, h.eq_zero_of_add_eq_zero_right hab⟩,
   fun h ↦ ⟨fun hab ↦ (h hab).1, fun hab ↦ (h hab).2⟩⟩

/-- In an additive commutative monoid, zero-sum-freeness follows from vanishing of the left
summand whenever `a + b = 0`. -/
theorem IsZeroSumFree.of_comm {M : Type*} [AddCommMonoid M]
    (h : ∀ {a b : M}, a + b = 0 → a = 0) : IsZeroSumFree M where
  eq_zero_of_add_eq_zero_left hab := h hab
  eq_zero_of_add_eq_zero_right hab := h (by rwa [add_comm])

/-- If `a + b = 0` in a zero-sum-free additive monoid, then both `a = 0` and `b = 0`. -/
theorem IsZeroSumFree.eq_zero_of_add_eq_zero {M : Type*} [AddZeroClass M] [IsZeroSumFree M]
    {a b : M} (hab : a + b = 0) : a = 0 ∧ b = 0 :=
  ⟨IsZeroSumFree.eq_zero_of_add_eq_zero_left hab, IsZeroSumFree.eq_zero_of_add_eq_zero_right hab⟩

@[simp]
theorem IsZeroSumFree.add_eq_zero_iff {M : Type*} [AddZeroClass M] [IsZeroSumFree M]
    {a b : M} : a + b = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨IsZeroSumFree.eq_zero_of_add_eq_zero, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, add_zero]⟩

@[simp]
theorem Finset.sum_eq_zero_iff_of_isZeroSumFree {ι M : Type*} [AddCommMonoid M]
    [IsZeroSumFree M] (s : Finset ι) (f : ι → M) :
    ∑ i ∈ s, f i = 0 ↔ ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, IsZeroSumFree.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨ha, hs⟩ i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact ha
      · exact hs i his
    · intro h
      exact ⟨h a (Finset.mem_insert_self a s), fun i his ↦ h i (Finset.mem_insert_of_mem his)⟩

/-- Any zero-sum-free additive group is subsingleton. -/
theorem subsingleton_of_addGroup_of_isZeroSumFree (G : Type*) [AddGroup G] [IsZeroSumFree G] :
    Subsingleton G :=
  subsingleton_iff_forall_eq 0 |>.mpr fun g ↦
    IsZeroSumFree.eq_zero_of_add_eq_zero_left (add_neg_cancel g)

/-- An additively idempotent monoid (`∀ a, a + a = a`) is zero-sum-free. -/
theorem IsZeroSumFree.of_add_idem {M : Type*} [AddMonoid M] (h : ∀ a : M, a + a = a) :
    IsZeroSumFree M where
  eq_zero_of_add_eq_zero_left {a b} hab := by
    calc
      a = a + 0 := (add_zero a).symm
      _ = a + (a + b) := by rw [hab]
      _ = (a + a) + b := (add_assoc a a b).symm
      _ = a + b := by rw [h a]
      _ = 0 := hab
  eq_zero_of_add_eq_zero_right {a b} hab := by
    calc
      b = 0 + b := (zero_add b).symm
      _ = (a + b) + b := by rw [hab]
      _ = a + (b + b) := add_assoc a b b
      _ = a + b := by rw [h b]
      _ = 0 := hab

/-- A semiring satisfying `1 + 1 = 1` is zero-sum-free. -/
theorem IsZeroSumFree.of_one_add_one {A : Type*} [Semiring A] (h : (1 : A) + 1 = 1) :
    IsZeroSumFree A :=
  IsZeroSumFree.of_add_idem fun a ↦ by
    calc
      a + a = 1 * a + 1 * a := by rw [one_mul]
      _ = (1 + 1) * a := (add_mul 1 1 a).symm
      _ = a := by rw [h, one_mul]

/-- Zero-sum-freeness pulls back along an injective `AddMonoidHom`. -/
theorem IsZeroSumFree.of_injective {M N : Type*} [AddZeroClass M] [AddZeroClass N]
    [IsZeroSumFree N] (f : M →+ N) (hf : Function.Injective f) : IsZeroSumFree M where
  eq_zero_of_add_eq_zero_left hab := hf <| by
    rw [f.map_zero]
    exact IsZeroSumFree.eq_zero_of_add_eq_zero_left (by rw [← f.map_add, hab, f.map_zero])
  eq_zero_of_add_eq_zero_right hab := hf <| by
    rw [f.map_zero]
    exact IsZeroSumFree.eq_zero_of_add_eq_zero_right (by rw [← f.map_add, hab, f.map_zero])

/-- Zero-sum-freeness transfers across an additive equivalence. -/
theorem AddEquiv.isZeroSumFree {M N : Type*} [AddZeroClass M] [AddZeroClass N]
    (e : M ≃+ N) [IsZeroSumFree M] : IsZeroSumFree N :=
  IsZeroSumFree.of_injective e.symm.toAddMonoidHom e.symm.injective

/-- Two additively equivalent monoids are simultaneously zero-sum-free. -/
theorem AddEquiv.isZeroSumFree_iff {M N : Type*} [AddZeroClass M] [AddZeroClass N]
    (e : M ≃+ N) : IsZeroSumFree M ↔ IsZeroSumFree N :=
  ⟨fun _ ↦ e.isZeroSumFree, fun _ ↦ e.symm.isZeroSumFree⟩

instance (priority := 100) CanonicallyOrderedAdd.toIsZeroSumFree {M : Type*}
    [AddMonoid M] [PartialOrder M] [CanonicallyOrderedAdd M] : IsZeroSumFree M where
  eq_zero_of_add_eq_zero_left {a _} hab :=
    le_antisymm (le_self_add.trans_eq hab) (zero_le : 0 ≤ a)
  eq_zero_of_add_eq_zero_right {_ b} hab :=
    le_antisymm (le_add_self.trans_eq hab) (zero_le : 0 ≤ b)

instance : IsZeroSumFree ℕ := inferInstance

instance : IsZeroSumFree ℚ≥0 := inferInstance

instance : IsZeroSumFree ℝ≥0 := inferInstance

instance {M N : Type*} [AddZeroClass M] [AddZeroClass N]
    [IsZeroSumFree M] [IsZeroSumFree N] : IsZeroSumFree (M × N) where
  eq_zero_of_add_eq_zero_left hab :=
    Prod.ext (IsZeroSumFree.eq_zero_of_add_eq_zero_left (congrArg Prod.fst hab))
      (IsZeroSumFree.eq_zero_of_add_eq_zero_left (congrArg Prod.snd hab))
  eq_zero_of_add_eq_zero_right hab :=
    Prod.ext (IsZeroSumFree.eq_zero_of_add_eq_zero_right (congrArg Prod.fst hab))
      (IsZeroSumFree.eq_zero_of_add_eq_zero_right (congrArg Prod.snd hab))

instance {ι : Type*} {π : ι → Type*} [∀ i, AddZeroClass (π i)]
    [∀ i, IsZeroSumFree (π i)] : IsZeroSumFree (∀ i, π i) where
  eq_zero_of_add_eq_zero_left hab :=
    funext fun i ↦ IsZeroSumFree.eq_zero_of_add_eq_zero_left (congrFun hab i)
  eq_zero_of_add_eq_zero_right hab :=
    funext fun i ↦ IsZeroSumFree.eq_zero_of_add_eq_zero_right (congrFun hab i)

instance {ι M : Type*} [AddZeroClass M] [IsZeroSumFree M] : IsZeroSumFree (ι →₀ M) where
  eq_zero_of_add_eq_zero_left hab :=
    Finsupp.ext fun i ↦ IsZeroSumFree.eq_zero_of_add_eq_zero_left (Finsupp.ext_iff.mp hab i)
  eq_zero_of_add_eq_zero_right hab :=
    Finsupp.ext fun i ↦ IsZeroSumFree.eq_zero_of_add_eq_zero_right (Finsupp.ext_iff.mp hab i)

instance {ι : Type*} {π : ι → Type*} [∀ i, AddZeroClass (π i)]
    [∀ i, IsZeroSumFree (π i)] : IsZeroSumFree (Π₀ i, π i) where
  eq_zero_of_add_eq_zero_left hab :=
    DFinsupp.ext fun i ↦ IsZeroSumFree.eq_zero_of_add_eq_zero_left (DFinsupp.ext_iff.mp hab i)
  eq_zero_of_add_eq_zero_right hab :=
    DFinsupp.ext fun i ↦ IsZeroSumFree.eq_zero_of_add_eq_zero_right (DFinsupp.ext_iff.mp hab i)

instance {M : Type*} [AddZeroClass M] [IsZeroSumFree M] (S : AddSubmonoid M) :
    IsZeroSumFree S :=
  IsZeroSumFree.of_injective S.subtype Subtype.coe_injective

instance {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [IsZeroSumFree M]
    (S : Submodule R M) : IsZeroSumFree S :=
  IsZeroSumFree.of_injective S.subtype.toAddMonoidHom Subtype.coe_injective

instance {M : Type u} [AddZeroClass M] [IsZeroSumFree M] : IsZeroSumFree (ULift.{v} M) where
  eq_zero_of_add_eq_zero_left hab :=
    ULift.ext (IsZeroSumFree.eq_zero_of_add_eq_zero_left (congrArg ULift.down hab))
  eq_zero_of_add_eq_zero_right hab :=
    ULift.ext (IsZeroSumFree.eq_zero_of_add_eq_zero_right (congrArg ULift.down hab))

instance {M : Type u} [AddZeroClass M] [Small.{v} M] [IsZeroSumFree M] :
    IsZeroSumFree (Shrink.{v} M) :=
  (Shrink.addEquiv (α := M)).symm.isZeroSumFree

/-- Nontrivial positive witness: `ℕ` is a nontrivial zero-sum-free additive commutative monoid. -/
theorem nat_isZeroSumFree_nontrivial : Nontrivial ℕ ∧ IsZeroSumFree ℕ :=
  ⟨inferInstance, inferInstance⟩

/-- Nontrivial negative witness: `ℤ` is not zero-sum-free because `1 + (-1) = 0`. -/
theorem int_not_isZeroSumFree : ¬ IsZeroSumFree ℤ := by
  intro h
  have h1 : (1 : ℤ) = 0 := h.eq_zero_of_add_eq_zero_left (add_neg_cancel (1 : ℤ))
  exact one_ne_zero h1

end IsZeroSumFree

/-! ### The Boolean Semifield `BoolSemifield` -/

/-- The Boolean semifield $\mathbb{B} = \{0, 1\}$ with $1 + 1 = 1$, represented by `Bool` with
addition `||` and multiplication `&&`. -/
@[ext]
structure BoolSemifield : Type where
  /-- Underlying Boolean value (`false` for `0`, `true` for `1`). -/
  val : Bool
  deriving DecidableEq

namespace BoolSemifield

instance : Zero BoolSemifield := ⟨⟨false⟩⟩

instance : One BoolSemifield := ⟨⟨true⟩⟩

instance : Add BoolSemifield := ⟨fun x y ↦ ⟨x.val || y.val⟩⟩

instance : Mul BoolSemifield := ⟨fun x y ↦ ⟨x.val && y.val⟩⟩

instance : Inv BoolSemifield := ⟨fun x ↦ x⟩

instance : Div BoolSemifield := ⟨fun x y ↦ x * y⁻¹⟩

@[simp] theorem zero_val : (0 : BoolSemifield).val = false := rfl

@[simp] theorem one_val : (1 : BoolSemifield).val = true := rfl

@[simp] theorem add_val (x y : BoolSemifield) : (x + y).val = (x.val || y.val) := rfl

@[simp] theorem mul_val (x y : BoolSemifield) : (x * y).val = (x.val && y.val) := rfl

@[simp] theorem inv_eq (x : BoolSemifield) : x⁻¹ = x := rfl

instance : Fintype BoolSemifield :=
  ⟨{0, 1}, fun ⟨b⟩ ↦ by cases b <;> decide⟩

instance : Nontrivial BoolSemifield :=
  ⟨⟨0, 1, by decide⟩⟩

@[simp]
theorem card_eq_two : Fintype.card BoolSemifield = 2 := rfl

instance : Semifield BoolSemifield where
  add := (· + ·)
  add_assoc a b c := by cases a with | mk a => cases b with | mk b => cases c with | mk c =>
    cases a <;> cases b <;> cases c <;> rfl
  zero := 0
  zero_add a := by cases a with | mk a => cases a <;> rfl
  add_zero a := by cases a with | mk a => cases a <;> rfl
  nsmul := nsmulRec
  add_comm a b := by cases a with | mk a => cases b with | mk b => cases a <;> cases b <;> rfl
  mul := (· * ·)
  left_distrib a b c := by cases a with | mk a => cases b with | mk b => cases c with | mk c =>
    cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a with | mk a => cases b with | mk b => cases c with | mk c =>
    cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a with | mk a => cases a <;> rfl
  mul_zero a := by cases a with | mk a => cases a <;> rfl
  mul_assoc a b c := by cases a with | mk a => cases b with | mk b => cases c with | mk c =>
    cases a <;> cases b <;> cases c <;> rfl
  one := 1
  one_mul a := by cases a with | mk a => cases a <;> rfl
  mul_one a := by cases a with | mk a => cases a <;> rfl
  npow := npowRec
  mul_comm a b := by cases a with | mk a => cases b with | mk b => cases a <;> cases b <;> rfl
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv := Inv.inv
  div := Div.div
  div_eq_mul_inv _ _ := rfl
  zpow := zpowRec
  mul_inv_cancel a ha := by
    cases a with | mk a =>
    cases a
    · exact absurd rfl ha
    · rfl
  inv_zero := rfl
  nnqsmul := _

instance : LinearOrder BoolSemifield where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl _ := le_rfl
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  le_antisymm _ _ h1 h2 := BoolSemifield.ext (le_antisymm h1 h2)
  le_total x y := le_total x.val y.val
  toDecidableLE := inferInstance
  toDecidableLT := inferInstance
  toDecidableEq := inferInstance
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge

instance : OrderBot BoolSemifield where
  bot := 0
  bot_le x := Bool.false_le x.val

instance : OrderTop BoolSemifield where
  top := 1
  le_top x := Bool.le_true x.val

instance : DistribLattice BoolSemifield := inferInstance

instance : CanonicallyOrderedAdd BoolSemifield where
  exists_add_of_le {a b} h := by
    cases a with | mk a => cases b with | mk b =>
    cases a <;> cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact absurd h (by decide)
    · exact ⟨0, rfl⟩
  le_add_self a b := by cases a with | mk a => cases b with | mk b =>
    cases a <;> cases b <;> decide
  le_self_add a b := by cases a with | mk a => cases b with | mk b =>
    cases a <;> cases b <;> decide

instance : IsZeroSumFree BoolSemifield := inferInstance

instance : IsLocalRing BoolSemifield where
  isUnit_or_isUnit_of_add_one {a b} hab := by
    cases a with | mk a => cases b with | mk b =>
    cases a <;> cases b
    · exact absurd hab (by decide)
    · exact Or.inr isUnit_one
    · exact Or.inl isUnit_one
    · exact Or.inl isUnit_one

@[simp]
theorem add_idem (x : BoolSemifield) : x + x = x := by
  cases x with | mk x => cases x <;> rfl

/-- In `BoolSemifield`, `1 + 1 = 1`. -/
theorem one_add_one : (1 : BoolSemifield) + 1 = 1 :=
  add_idem 1

/-- Every element of `BoolSemifield` is either `0` or `1`. -/
theorem eq_zero_or_eq_one (x : BoolSemifield) : x = 0 ∨ x = 1 := by
  cases x with | mk x => cases x <;> decide

@[simp]
theorem ne_zero_iff_eq_one {x : BoolSemifield} : x ≠ 0 ↔ x = 1 := by
  cases x with | mk x => cases x <;> decide

@[simp]
theorem ne_one_iff_eq_zero {x : BoolSemifield} : x ≠ 1 ↔ x = 0 := by
  cases x with | mk x => cases x <;> decide

/-- An element of `BoolSemifield` is a unit if and only if it is nonzero. -/
theorem isUnit_iff_ne_zero {x : BoolSemifield} : IsUnit x ↔ x ≠ 0 :=
  _root_.isUnit_iff_ne_zero

/-- An element of `BoolSemifield` is a unit if and only if it equals `1`. -/
theorem isUnit_iff_eq_one {x : BoolSemifield} : IsUnit x ↔ x = 1 :=
  isUnit_iff_ne_zero.trans ne_zero_iff_eq_one

/-- The canonical semiring homomorphism `BoolSemifield →+* A` into any semiring satisfying
`1 + 1 = 1`. -/
def castRingHom {A : Type*} [Semiring A] (h : (1 : A) + 1 = 1) : BoolSemifield →+* A where
  toFun b := cond b.val 1 0
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by
    cases x with | mk x => cases y with | mk y =>
    cases x <;> cases y <;> simp [h]
  map_mul' x y := by
    cases x with | mk x => cases y with | mk y =>
    cases x <;> cases y <;> simp

theorem castRingHom_def {A : Type*} [Semiring A] (h : (1 : A) + 1 = 1) (b : BoolSemifield) :
    castRingHom h b = cond b.val 1 0 := rfl

@[simp]
theorem castRingHom_apply {A : Type*} [Semiring A] (h : (1 : A) + 1 = 1) (b : BoolSemifield) :
    castRingHom h b = if b = 0 then 0 else 1 := by
  cases b with | mk b => cases b <;> rfl

instance instSubsingletonRingHom {A : Type*} [Semiring A] : Subsingleton (BoolSemifield →+* A) where
  allEq f g := by
    ext b
    rcases eq_zero_or_eq_one b with rfl | rfl
    · simp
    · simp

/-- A semiring satisfies `1 + 1 = 1` if and only if addition is idempotent on all elements. -/
theorem one_add_one_iff_forall_add_idem {A : Type*} [Semiring A] :
    (1 : A) + 1 = 1 ↔ ∀ a : A, a + a = a := by
  constructor
  · intro h a
    calc
      a + a = 1 * a + 1 * a := by rw [one_mul]
      _ = (1 + 1) * a := (add_mul 1 1 a).symm
      _ = a := by rw [h, one_mul]
  · intro h
    exact h 1

/-- A semiring satisfies `1 + 1 = 1` if and only if it admits a semiring homomorphism from
`BoolSemifield`. -/
theorem one_add_one_iff_nonempty_ringHom {A : Type*} [Semiring A] :
    (1 : A) + 1 = 1 ↔ Nonempty (BoolSemifield →+* A) := by
  constructor
  · intro h
    exact ⟨castRingHom h⟩
  · rintro ⟨f⟩
    rw [← f.map_one, ← f.map_add, one_add_one]

/-- Every `BoolSemifield`-module has idempotent addition `m + m = m`. -/
theorem add_idem_of_module {M : Type*} [AddCommMonoid M] [Module BoolSemifield M] (m : M) :
    m + m = m := by
  calc
    m + m = (1 : BoolSemifield) • m + (1 : BoolSemifield) • m := by rw [one_smul]
    _ = ((1 : BoolSemifield) + 1) • m := (add_smul 1 1 m).symm
    _ = m := by rw [one_add_one, one_smul]

/-- Every `BoolSemifield`-module is zero-sum-free. -/
theorem isZeroSumFree_of_module {M : Type*} [AddCommMonoid M] [Module BoolSemifield M] :
    IsZeroSumFree M :=
  IsZeroSumFree.of_add_idem add_idem_of_module

/-- The canonical Boolean character `R →+* BoolSemifield` sending `0 ↦ 0` and every nonzero
element to `1`, for a nontrivial zero-sum-free semiring without zero divisors. -/
noncomputable def ofZeroSumFreeDomain {R : Type*} [Semiring R] [Nontrivial R]
    [IsZeroSumFree R] [NoZeroDivisors R] : R →+* BoolSemifield := by
  classical
  exact
    { toFun := fun r ↦ if r = 0 then 0 else 1
      map_zero' := by simp
      map_one' := by simp
      map_add' := fun a b ↦ by
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
      map_mul' := fun a b ↦ by
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, mul_eq_zero] }

@[simp]
theorem ofZeroSumFreeDomain_eq_zero_iff {R : Type*} [Semiring R] [Nontrivial R]
    [IsZeroSumFree R] [NoZeroDivisors R] {r : R} :
    ofZeroSumFreeDomain r = 0 ↔ r = 0 := by
  classical
  change (if r = 0 then (0 : BoolSemifield) else 1) = 0 ↔ r = 0
  split_ifs with hr <;> simp [hr]

@[simp]
theorem ofZeroSumFreeDomain_eq_one_iff {R : Type*} [Semiring R] [Nontrivial R]
    [IsZeroSumFree R] [NoZeroDivisors R] {r : R} :
    ofZeroSumFreeDomain r = 1 ↔ r ≠ 0 := by
  rw [← ne_zero_iff_eq_one, ne_eq, ofZeroSumFreeDomain_eq_zero_iff]

@[simp]
theorem ker_ofZeroSumFreeDomain {R : Type*} [Semiring R] [Nontrivial R]
    [IsZeroSumFree R] [NoZeroDivisors R] :
    RingHom.ker (ofZeroSumFreeDomain (R := R)) = ⊥ := by
  ext r
  simp

/-! ### Golan's Theorem -/

/-- A commutative semiring `A` admits a semiring homomorphism `A →+* BoolSemifield` if and only
if `1 + y ≠ 0` for every `y : A`. -/
theorem nonempty_ringHom_iff {A : Type*} [CommSemiring A] :
    Nonempty (A →+* BoolSemifield) ↔ ∀ y : A, (1 : A) + y ≠ 0 := by
  classical
  constructor
  · rintro ⟨f⟩ y hy
    have h1 : (1 : BoolSemifield) + f y = 0 := by
      rw [← f.map_one, ← f.map_add, hy, f.map_zero]
    exact one_ne_zero (IsZeroSumFree.eq_zero_of_add_eq_zero_left h1)
  · intro h1y
    let S : Set (Ideal A) :=
      {I : Ideal A | (1 : A) ∉ I ∧ ∀ ⦃x y : A⦄, x + y ∈ I → x ∈ I}
    let I₀ : Ideal A :=
      { carrier := {x : A | ∃ y : A, x + y = 0}
        zero_mem' := ⟨0, add_zero 0⟩
        add_mem' := by
          rintro x₁ x₂ ⟨y₁, h₁⟩ ⟨y₂, h₂⟩
          exact ⟨y₁ + y₂, by rw [add_add_add_comm, h₁, h₂, add_zero]⟩
        smul_mem' := by
          rintro a x ⟨y, hy⟩
          exact ⟨a * y, by rw [smul_eq_mul, ← mul_add, hy, mul_zero]⟩ }
    have hI₀ : I₀ ∈ S := by
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy⟩
        exact h1y y hy
      · rintro x y ⟨z, hz⟩
        exact ⟨y + z, by rwa [← add_assoc]⟩
    have hzorn : ∃ P ∈ S, ∀ Q ∈ S, P ≤ Q → Q = P := by
      obtain ⟨P, _, hP⟩ := zorn_le_nonempty₀ S (fun c hcS hc_chain y hyc ↦ by
        have hc_ne : c.Nonempty := ⟨y, hyc⟩
        refine ⟨sSup c, ⟨?_, ?_⟩, fun I hI ↦ le_sSup hI⟩
        · intro h1
          obtain ⟨I, hIc, h1I⟩ :=
            (Submodule.mem_sSup_of_directed hc_ne hc_chain.directedOn).mp h1
          exact (hcS hIc).1 h1I
        · intro x z hxz
          obtain ⟨I, hIc, hxzI⟩ :=
            (Submodule.mem_sSup_of_directed hc_ne hc_chain.directedOn).mp hxz
          exact (Submodule.mem_sSup_of_directed hc_ne hc_chain.directedOn).mpr
            ⟨I, hIc, (hcS hIc).2 hxzI⟩) I₀ hI₀
      exact ⟨P, hP.1, fun Q hQS hPQ ↦ le_antisymm (hP.2 hQS hPQ) hPQ⟩
    obtain ⟨P, hPS, hPmax⟩ := hzorn
    have hPprime : ∀ {a b : A}, a ∉ P → b ∉ P → a * b ∉ P := by
      intro a b ha hb hab
      let J : A → Ideal A := fun c ↦
        { carrier := {x : A | ∃ p ∈ P, ∃ r y : A, x + y = p + r * c}
          zero_mem' := ⟨0, P.zero_mem, 0, 0, by simp⟩
          add_mem' := by
            rintro x₁ x₂ ⟨p₁, hp₁, r₁, y₁, h₁⟩ ⟨p₂, hp₂, r₂, y₂, h₂⟩
            refine ⟨p₁ + p₂, P.add_mem hp₁ hp₂, r₁ + r₂, y₁ + y₂, ?_⟩
            rw [add_add_add_comm, h₁, h₂, add_mul]
            ac_rfl
          smul_mem' := by
            rintro s x ⟨p, hp, r, y, hxy⟩
            refine ⟨s • p, P.smul_mem s hp, s * r, s * y, ?_⟩
            rw [smul_eq_mul, smul_eq_mul, ← mul_add, hxy, mul_add, mul_assoc] }
      have hone_mem : ∀ {c : A}, c ∉ P → (1 : A) ∈ J c := by
        intro c hc
        have hPJ : P ≤ J c := fun p hp ↦ ⟨p, hp, 0, 0, by simp⟩
        have hcJ : c ∈ J c := ⟨0, P.zero_mem, 1, 0, by simp⟩
        have hne : J c ≠ P := fun hEq ↦ hc (hEq ▸ hcJ)
        by_contra h1c
        have hJcS : J c ∈ S := by
          refine ⟨h1c, ?_⟩
          rintro x y ⟨p, hp, r, z, hxyz⟩
          exact ⟨p, hp, r, y + z, by rw [← add_assoc, hxyz]⟩
        exact hne (hPmax (J c) hJcS hPJ)
      obtain ⟨p₁, hp₁, r₁, y₁, h₁⟩ := hone_mem ha
      obtain ⟨p₂, hp₂, r₂, y₂, h₂⟩ := hone_mem hb
      have hprod : (1 + y₁) * (1 + y₂) = (p₁ + r₁ * a) * (p₂ + r₂ * b) := by
        rw [h₁, h₂]
      have hmem : 1 + (y₁ + y₂ + y₁ * y₂) ∈ P := by
        have hEq : 1 + (y₁ + y₂ + y₁ * y₂) =
            (p₁ * p₂ + p₁ * (r₂ * b) + (r₁ * a) * p₂) + (r₁ * r₂) * (a * b) := by
          calc
            1 + (y₁ + y₂ + y₁ * y₂) = (1 + y₁) * (1 + y₂) := by
              rw [mul_add, add_mul, add_mul, one_mul, mul_one]
              ac_rfl
            _ = (p₁ + r₁ * a) * (p₂ + r₂ * b) := hprod
            _ = (p₁ * p₂ + p₁ * (r₂ * b) + (r₁ * a) * p₂) + (r₁ * r₂) * (a * b) := by
              simp only [mul_add, add_mul, mul_assoc]
              ac_rfl
        rw [hEq]
        refine P.add_mem (P.add_mem (P.add_mem ?_ ?_) ?_) ?_
        · exact P.mul_mem_right p₂ hp₁
        · exact P.mul_mem_right (r₂ * b) hp₁
        · exact P.mul_mem_left (r₁ * a) hp₂
        · exact P.mul_mem_left (r₁ * r₂) hab
      exact hPS.1 (hPS.2 hmem)
    refine ⟨{
      toFun := fun a ↦ if a ∈ P then 0 else 1
      map_zero' := by simp [P.zero_mem]
      map_one' := by simp [hPS.1]
      map_add' := fun a b ↦ by
        by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
        · simp [ha, hb, P.add_mem ha hb]
        · have hab : a + b ∉ P := fun h ↦ hb (hPS.2 (by rwa [add_comm]))
          simp [ha, hb, hab]
        · have hab : a + b ∉ P := fun h ↦ ha (hPS.2 h)
          simp [ha, hb, hab]
        · have hab : a + b ∉ P := fun h ↦ ha (hPS.2 h)
          simp [ha, hb, hab]
      map_mul' := fun a b ↦ by
        by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
        · simp [ha, hb, P.mul_mem_right b ha]
        · simp [ha, hb, P.mul_mem_right b ha]
        · simp [ha, hb, P.mul_mem_left a hb]
        · simp [ha, hb, hPprime ha hb]
    }⟩

/-- Golan's theorem for zero-sum-free commutative semirings: any nontrivial zero-sum-free
commutative semiring admits a semiring homomorphism to `BoolSemifield`. -/
theorem nonempty_ringHom_of_isZeroSumFree {A : Type*} [CommSemiring A] [Nontrivial A]
    [IsZeroSumFree A] : Nonempty (A →+* BoolSemifield) :=
  nonempty_ringHom_iff.mpr fun _ hy ↦
    one_ne_zero (IsZeroSumFree.eq_zero_of_add_eq_zero_left hy)

/-- Golan's theorem for $\mathbb{B}$-algebras: any nontrivial commutative `BoolSemifield`-algebra
admits a `BoolSemifield`-algebra homomorphism to `BoolSemifield`. -/
theorem exists_algHom_of_nontrivial {A : Type*} [CommSemiring A] [Nontrivial A]
    [Algebra BoolSemifield A] : Nonempty (A →ₐ[BoolSemifield] BoolSemifield) := by
  have _ : IsZeroSumFree A := isZeroSumFree_of_module
  obtain ⟨f⟩ := nonempty_ringHom_of_isZeroSumFree (A := A)
  have hcomp : f.comp (algebraMap BoolSemifield A) = RingHom.id BoolSemifield :=
    Subsingleton.elim _ _
  exact ⟨{ f with commutes' := fun b ↦ congrArg (fun g : BoolSemifield →+* _ ↦ g b) hcomp }⟩

end BoolSemifield

/-! ### Group Completion $\mathbb{Z} \otimes_{\mathbb{N}} M$ and Tensor Vanishing -/

namespace TensorProduct

/-- Every element of $\mathbb{Z} \otimes_{\mathbb{N}} M$ is a difference
$1 \otimes m_1 + (-1) \otimes m_2$ of pure tensors. -/
theorem int_tensor_eq_sub {M : Type*} [AddCommMonoid M] (x : ℤ ⊗[ℕ] M) :
    ∃ m₁ m₂ : M, x = (1 : ℤ) ⊗ₜ[ℕ] m₁ + (-1 : ℤ) ⊗ₜ[ℕ] m₂ := by
  induction x using TensorProduct.inductionOn with
  | tmul z m =>
    cases z with
    | ofNat n =>
      refine ⟨n • m, 0, ?_⟩
      simp only [Int.ofNat_eq_natCast, tmul_zero, add_zero]
      rw [← smul_tmul, nsmul_eq_mul, mul_one]
    | negSucc n =>
      refine ⟨0, (n + 1) • m, ?_⟩
      simp only [tmul_zero, zero_add]
      rw [← smul_tmul, nsmul_eq_mul, mul_neg, mul_one, Int.negSucc_eq]
      norm_cast
  | add x y hx hy =>
    obtain ⟨a₁, b₁, rfl⟩ := hx
    obtain ⟨a₂, b₂, rfl⟩ := hy
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    simp only [tmul_add]
    abel

/-- Given an additive monoid homomorphism `f : M →+ G` into an abelian group `G`, the induced
`ℤ`-linear map `ℤ ⊗[ℕ] M →ₗ[ℤ] G` sending `z ⊗ₜ m` to `z • f m`. -/
def intLift {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (f : M →+ G) :
    (ℤ ⊗[ℕ] M) →ₗ[ℤ] G :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun z ↦
        { toFun := fun m ↦ z • f m
          map_add' := fun x y ↦ by rw [f.map_add, smul_add]
          map_smul' := fun n x ↦ by
            simp only [RingHom.id_apply, f.map_nsmul]
            rw [smul_comm] }
      map_add' := fun z₁ z₂ ↦ by
        ext x
        simp [add_smul]
      map_smul' := fun c z ↦ by
        ext x
        simp [mul_smul] }

@[simp]
theorem intLift_tmul {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (f : M →+ G)
    (z : ℤ) (m : M) : intLift f (z ⊗ₜ[ℕ] m) = z • f m := rfl

/-- The canonical additive equivalence between $\mathbb{Z} \otimes_{\mathbb{N}} M$ and the
Grothendieck group `Algebra.GrothendieckAddGroup M`. -/
noncomputable def intTensorAddEquivGrothendieck (M : Type*) [AddCommMonoid M] :
    (ℤ ⊗[ℕ] M) ≃+ Algebra.GrothendieckAddGroup M :=
  let toHom : (ℤ ⊗[ℕ] M) →+ Algebra.GrothendieckAddGroup M :=
    (intLift (Algebra.GrothendieckAddGroup.of : M →+ Algebra.GrothendieckAddGroup M)).toAddMonoidHom
  let invHom : Algebra.GrothendieckAddGroup M →+ (ℤ ⊗[ℕ] M) :=
    Algebra.GrothendieckAddGroup.lift
      { toFun := fun m ↦ (1 : ℤ) ⊗ₜ[ℕ] m
        map_zero' := by simp
        map_add' := fun x y ↦ tmul_add (1 : ℤ) x y }
  have hinv_of : ∀ m : M, invHom (Algebra.GrothendieckAddGroup.of m) = (1 : ℤ) ⊗ₜ[ℕ] m :=
    fun m ↦ by
      rw [← AddMonoidHom.comp_apply, ← Algebra.GrothendieckAddGroup.lift_symm_apply]
      exact DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply _) m
  { toFun := toHom
    invFun := invHom
    left_inv := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul z m =>
        change invHom (z • Algebra.GrothendieckAddGroup.of m) = z ⊗ₜ[ℕ] m
        rw [map_zsmul, hinv_of, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    right_inv := fun x ↦ by
      induction x using AddLocalization.ind with
      | H p =>
        have hmk : AddLocalization.mk p.1 p.2 =
            Algebra.GrothendieckAddGroup.of p.1 - Algebra.GrothendieckAddGroup.of p.2.val := by
          rw [AddLocalization.mk_eq_addMonoidOf_mk']
          exact ((AddLocalization.addMonoidOf ⊤).mk'_eq_iff_eq_add).mpr (sub_add_cancel _ _).symm
        rw [hmk, map_sub, hinv_of, hinv_of, map_sub]
        simp [toHom]
    map_add' := toHom.map_add }

@[simp]
theorem intTensorAddEquivGrothendieck_apply_tmul (M : Type*) [AddCommMonoid M] (z : ℤ) (m : M) :
    intTensorAddEquivGrothendieck M (z ⊗ₜ[ℕ] m) = z • Algebra.GrothendieckAddGroup.of m := by
  simp [intTensorAddEquivGrothendieck]

/-- The inverse of `intTensorAddEquivGrothendieck M` sends `Algebra.GrothendieckAddGroup.of m`
to `(1 : ℤ) ⊗ₜ[ℕ] m`. -/
theorem intTensorAddEquivGrothendieck_symm_of (M : Type*) [AddCommMonoid M] (m : M) :
    (intTensorAddEquivGrothendieck M).symm (Algebra.GrothendieckAddGroup.of m) =
      (1 : ℤ) ⊗ₜ[ℕ] m := by
  let invFun : M →+ (ℤ ⊗[ℕ] M) :=
    { toFun := fun m ↦ (1 : ℤ) ⊗ₜ[ℕ] m
      map_zero' := by simp
      map_add' := fun x y ↦ tmul_add (1 : ℤ) x y }
  change Algebra.GrothendieckAddGroup.lift invFun (Algebra.GrothendieckAddGroup.of m) = invFun m
  rw [← AddMonoidHom.comp_apply, ← Algebra.GrothendieckAddGroup.lift_symm_apply,
    Equiv.symm_apply_apply]

/-- Simp-normal-form companion to `intTensorAddEquivGrothendieck_symm_of`. -/
@[simp]
theorem intTensorAddEquivGrothendieck_symm_addMonoidOf (M : Type*) [AddCommMonoid M] (m : M) :
    (intTensorAddEquivGrothendieck M).symm ((AddLocalization.addMonoidOf ⊤) m) =
      (1 : ℤ) ⊗ₜ[ℕ] m :=
  intTensorAddEquivGrothendieck_symm_of M m

/-- Two elements `m₁, m₂ : M` become equal in $\mathbb{Z} \otimes_{\mathbb{N}} M$ if and only
if there exists `c : M` with `m₁ + c = m₂ + c`. -/
theorem mk_int_one_eq_iff {M : Type*} [AddCommMonoid M] {m₁ m₂ : M} :
    (1 : ℤ) ⊗ₜ[ℕ] m₁ = (1 : ℤ) ⊗ₜ[ℕ] m₂ ↔ ∃ c : M, m₁ + c = m₂ + c := by
  constructor
  · intro h
    have hEq := congrArg (intTensorAddEquivGrothendieck M) h
    simp only [intTensorAddEquivGrothendieck_apply_tmul, one_smul] at hEq
    obtain ⟨⟨c, _⟩, hc⟩ := (AddLocalization.addMonoidOf ⊤).eq_iff_exists.mp hEq
    exact ⟨c, by simpa [add_comm] using hc⟩
  · rintro ⟨c, hc⟩
    have hsum : (1 : ℤ) ⊗ₜ[ℕ] m₁ + (1 : ℤ) ⊗ₜ[ℕ] c =
        (1 : ℤ) ⊗ₜ[ℕ] m₂ + (1 : ℤ) ⊗ₜ[ℕ] c := by
      rw [← tmul_add, ← tmul_add, hc]
    exact add_right_cancel hsum

/-- The canonical map `m ↦ (1 : ℤ) ⊗ₜ[ℕ] m` is injective if and only if `M` is additively
cancellative. -/
theorem injective_mk_int_one_iff_isCancelAdd (M : Type*) [AddCommMonoid M] :
    Function.Injective (fun m : M ↦ (1 : ℤ) ⊗ₜ[ℕ] m) ↔ IsCancelAdd M := by
  constructor
  · intro hinj
    refine {
      add_left_cancel := fun a _ _ hab ↦ hinj <| mk_int_one_eq_iff.mpr
        ⟨a, by simpa [add_comm] using hab⟩
      add_right_cancel := fun a _ _ hab ↦ hinj <| mk_int_one_eq_iff.mpr ⟨a, hab⟩ }
  · intro _ m₁ m₂ hEq
    obtain ⟨c, hc⟩ := mk_int_one_eq_iff.mp hEq
    exact add_right_cancel hc

/-- If `f : M →+ G` is an injective additive monoid homomorphism into an abelian group `G`, then
the induced map `intLift f : ℤ ⊗[ℕ] M →ₗ[ℤ] G` is injective. -/
theorem intLift_injective_of_injective {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    {f : M →+ G} (hf : Function.Injective f) : Function.Injective (intLift f) := by
  change Function.Injective (intLift f).toAddMonoidHom
  rw [← AddMonoidHom.ker_eq_bot_iff]
  ext x
  simp only [AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe, AddSubgroup.mem_bot]
  constructor
  · intro hx
    obtain ⟨m₁, m₂, rfl⟩ := int_tensor_eq_sub x
    have hdiff : f m₁ - f m₂ = 0 := by
      simpa [sub_eq_add_neg] using hx
    have hm : m₁ = m₂ := hf (sub_eq_zero.mp hdiff)
    subst hm
    rw [← add_tmul]
    simp
  · rintro rfl
    simp

/-- The range of `intLift f : ℤ ⊗[ℕ] M →ₗ[ℤ] G` is the additive subgroup generated by
`Set.range f`. -/
theorem intLift_range_eq_closure {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    (f : M →+ G) :
    AddMonoidHom.range (intLift f).toAddMonoidHom = AddSubgroup.closure (Set.range f) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨m₁, m₂, rfl⟩ := int_tensor_eq_sub x
    simp only [LinearMap.toAddMonoidHom_coe, map_add, intLift_tmul, one_smul, neg_smul]
    exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨m₁, rfl⟩)
      (AddSubgroup.neg_mem _ (AddSubgroup.subset_closure ⟨m₂, rfl⟩))
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨(1 : ℤ) ⊗ₜ[ℕ] m, by simp⟩

/-- For an injective `f : M →+ G`, $\mathbb{Z} \otimes_{\mathbb{N}} M$ is additively isomorphic
to the additive subgroup of `G` generated by `Set.range f`. -/
noncomputable def intTensorEquivAddSubgroupClosure {M G : Type*} [AddCommMonoid M]
    [AddCommGroup G] (f : M →+ G) (hf : Function.Injective f) :
    (ℤ ⊗[ℕ] M) ≃+ AddSubgroup.closure (Set.range f) :=
  AddEquiv.ofBijective
    ((intLift f).toAddMonoidHom.codRestrict (AddSubgroup.closure (Set.range f))
      fun x ↦ (intLift_range_eq_closure f).le ⟨x, rfl⟩)
    ⟨fun _ _ h ↦ intLift_injective_of_injective hf (congrArg Subtype.val h),
     fun y ↦ by
       obtain ⟨x, hx⟩ := (intLift_range_eq_closure f).ge y.property
       exact ⟨x, Subtype.ext hx⟩⟩

/-- An additive commutative monoid `M` satisfies $\mathbb{Z} \otimes_{\mathbb{N}} M = 0$ if and
only if every `m : M` is absorbed by some `c : M` (`m + c = c`). -/
theorem subsingleton_int_tensor_iff (M : Type*) [AddCommMonoid M] :
    Subsingleton (ℤ ⊗[ℕ] M) ↔ ∀ m : M, ∃ c : M, m + c = c := by
  constructor
  · intro _ m
    have hEq : (1 : ℤ) ⊗ₜ[ℕ] m = (1 : ℤ) ⊗ₜ[ℕ] (0 : M) := Subsingleton.elim _ _
    obtain ⟨c, hc⟩ := mk_int_one_eq_iff.mp hEq
    exact ⟨c, by simpa using hc⟩
  · intro h
    refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
    obtain ⟨m₁, m₂, rfl⟩ := int_tensor_eq_sub x
    have hzero : ∀ m : M, (1 : ℤ) ⊗ₜ[ℕ] m = 0 := by
      intro m
      obtain ⟨c, hc⟩ := h m
      have hsum : (1 : ℤ) ⊗ₜ[ℕ] m + (1 : ℤ) ⊗ₜ[ℕ] c = 0 + (1 : ℤ) ⊗ₜ[ℕ] c := by
        rw [← tmul_add, hc, zero_add]
      exact add_right_cancel hsum
    have hm₁ := hzero m₁
    have hm₂ := hzero m₂
    have hneg : (-1 : ℤ) ⊗ₜ[ℕ] m₂ = 0 := by
      calc
        (-1 : ℤ) ⊗ₜ[ℕ] m₂ = -((1 : ℤ) ⊗ₜ[ℕ] m₂) := by rw [← neg_tmul]
        _ = -0 := by rw [hm₂]
        _ = 0 := neg_zero
    rw [hm₁, hneg, add_zero]

/-- Borger's $\mathbb{B}$-tensor vanishing criterion: $\mathbb{B} \otimes_{\mathbb{N}} M = 0$
if and only if every element of `M` has an additive inverse (`∀ m, ∃ n, m + n = 0`). -/
theorem subsingleton_boolSemifield_tensor_iff (M : Type*) [AddCommMonoid M] :
    Subsingleton (BoolSemifield ⊗[ℕ] M) ↔ ∀ m : M, ∃ n : M, m + n = 0 := by
  classical
  constructor
  · intro _ m₀
    by_contra hm₀
    let f : M →+ BoolSemifield :=
      { toFun := fun m ↦ if ∃ n : M, m + n = 0 then 0 else 1
        map_zero' := by simp
        map_add' := fun x y ↦ by
          by_cases hx : ∃ n : M, x + n = 0 <;> by_cases hy : ∃ n : M, y + n = 0
          · have hxy : ∃ n : M, (x + y) + n = 0 :=
              let ⟨n₁, h₁⟩ := hx
              let ⟨n₂, h₂⟩ := hy
              ⟨n₁ + n₂, by rw [add_add_add_comm, h₁, h₂, add_zero]⟩
            simp [hx, hy, hxy]
          · have hxy : ¬ ∃ n : M, (x + y) + n = 0 := by
              rintro ⟨w, hw⟩
              exact hy ⟨x + w, by rwa [add_comm x y, add_assoc] at hw⟩
            simp [hx, hy, hxy]
          · have hxy : ¬ ∃ n : M, (x + y) + n = 0 := by
              rintro ⟨w, hw⟩
              exact hx ⟨y + w, by rwa [← add_assoc]⟩
            simp [hx, hy, hxy]
          · have hxy : ¬ ∃ n : M, (x + y) + n = 0 := by
              rintro ⟨w, hw⟩
              exact hx ⟨y + w, by rwa [← add_assoc]⟩
            simp [hx, hy, hxy] }
    let g : (BoolSemifield ⊗[ℕ] M) →ₗ[ℕ] BoolSemifield :=
      TensorProduct.lift
        { toFun := fun b ↦
            { toFun := fun m ↦ b * f m
              map_add' := fun x y ↦ by rw [f.map_add, mul_add]
              map_smul' := fun n x ↦ by
                simp only [RingHom.id_apply, f.map_nsmul, nsmul_eq_mul]
                ring }
          map_add' := fun b₁ b₂ ↦ by
            ext m
            simp [add_mul]
          map_smul' := fun n b ↦ by
            ext m
            simp [nsmul_eq_mul, mul_assoc] }
    have hg1 : g ((1 : BoolSemifield) ⊗ₜ[ℕ] m₀) = 1 := by
      change (1 : BoolSemifield) * f m₀ = 1
      rw [one_mul]
      simp [f, hm₀]
    have hzero : (1 : BoolSemifield) ⊗ₜ[ℕ] m₀ = 0 := Subsingleton.elim _ _
    have hg0 : g ((1 : BoolSemifield) ⊗ₜ[ℕ] m₀) = 0 := by
      rw [hzero, map_zero]
    exact one_ne_zero (hg1.symm.trans hg0)
  · intro h
    refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul b m =>
      rcases BoolSemifield.eq_zero_or_eq_one b with rfl | rfl
      · exact zero_tmul BoolSemifield m
      · obtain ⟨n, hn⟩ := h m
        calc
          (1 : BoolSemifield) ⊗ₜ[ℕ] m
            = (1 : BoolSemifield) ⊗ₜ[ℕ] m + (1 : BoolSemifield) ⊗ₜ[ℕ] (m + n) := by
              rw [hn, tmul_zero, add_zero]
          _ = ((1 : BoolSemifield) ⊗ₜ[ℕ] m + (1 : BoolSemifield) ⊗ₜ[ℕ] m) +
              (1 : BoolSemifield) ⊗ₜ[ℕ] n := by
              rw [tmul_add, add_assoc]
          _ = ((1 : BoolSemifield) + 1) ⊗ₜ[ℕ] m + (1 : BoolSemifield) ⊗ₜ[ℕ] n := by
              rw [add_tmul]
          _ = (1 : BoolSemifield) ⊗ₜ[ℕ] m + (1 : BoolSemifield) ⊗ₜ[ℕ] n := by
              rw [BoolSemifield.one_add_one]
          _ = (1 : BoolSemifield) ⊗ₜ[ℕ] (m + n) := (tmul_add (1 : BoolSemifield) m n).symm
          _ = 0 := by rw [hn, tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]

end TensorProduct

/-! ### Universally Zero-Sum-Free Semirings -/

/-- If a semiring `R` contains an element `r` satisfying `r + 1 = r`, then every `R`-module is
zero-sum-free. -/
theorem IsZeroSumFree.of_exists_add_one_eq_self {R : Type*} [Semiring R]
    (h : ∃ r : R, r + 1 = r) (M : Type*) [AddCommMonoid M] [Module R M] :
    IsZeroSumFree M := by
  obtain ⟨r, hr⟩ := h
  refine IsZeroSumFree.of_comm fun {x y} hxy ↦ ?_
  calc
    x = x + r • (x + y) := by rw [hxy, smul_zero, add_zero]
    _ = (1 : R) • x + r • x + r • y := by rw [smul_add, one_smul, add_assoc]
    _ = (1 + r) • x + r • y := by rw [← add_smul]
    _ = r • x + r • y := by rw [add_comm 1 r, hr]
    _ = r • (x + y) := (smul_add r x y).symm
    _ = 0 := by rw [hxy, smul_zero]

/-- If $\mathbb{Z} \otimes_{\mathbb{N}} R = 0$ for a commutative semiring `R`, then every
`R`-module is zero-sum-free. -/
theorem IsZeroSumFree.module_of_subsingleton_int_tensor {R : Type*} [CommSemiring R]
    (h : Subsingleton (ℤ ⊗[ℕ] R)) (M : Type*) [AddCommMonoid M] [Module R M] :
    IsZeroSumFree M := by
  have h1 : (1 : ℤ) ⊗ₜ[ℕ] (1 : R) = (1 : ℤ) ⊗ₜ[ℕ] (0 : R) := Subsingleton.elim _ _
  obtain ⟨r, hr⟩ := TensorProduct.mk_int_one_eq_iff.mp h1
  exact IsZeroSumFree.of_exists_add_one_eq_self ⟨r, by simpa [add_comm] using hr⟩ M

/-- Characterization of universally zero-sum-free commutative semirings:
1. Every `R`-algebra in the same universe is zero-sum-free.
2. $\mathbb{Z} \otimes_{\mathbb{N}} R = 0$.
3. There exists `r : R` with `r + 1 = r`. -/
theorem CommSemiring.universally_isZeroSumFree_tfae (R : Type u) [CommSemiring R] :
    List.TFAE
      [ ∀ (A : Type u) [CommSemiring A] [Algebra R A], IsZeroSumFree A,
        Subsingleton (ℤ ⊗[ℕ] R),
        ∃ r : R, r + 1 = r ] := by
  tfae_have 1 → 2 := fun h ↦ by
    let instAlg : Algebra R (ℤ ⊗[ℕ] R) :=
      (Algebra.TensorProduct.includeRight : R →ₐ[ℕ] ℤ ⊗[ℕ] R).toRingHom.toAlgebra
    exact @subsingleton_of_addGroup_of_isZeroSumFree (ℤ ⊗[ℕ] R) _ (h (ℤ ⊗[ℕ] R))
  tfae_have 2 → 3 := fun _ ↦ by
    have h1 : (1 : ℤ) ⊗ₜ[ℕ] (1 : R) = (1 : ℤ) ⊗ₜ[ℕ] (0 : R) := Subsingleton.elim _ _
    obtain ⟨r, hr⟩ := TensorProduct.mk_int_one_eq_iff.mp h1
    exact ⟨r, by simpa [add_comm] using hr⟩
  tfae_have 3 → 1 := fun h A _ _ ↦
    IsZeroSumFree.of_exists_add_one_eq_self h A
  tfae_finish

/-- Positive witness: `BoolSemifield` is universally zero-sum-free, so
$\mathbb{Z} \otimes_{\mathbb{N}} \mathbb{B} = 0$. -/
theorem BoolSemifield.subsingleton_int_tensor : Subsingleton (ℤ ⊗[ℕ] BoolSemifield) :=
  (((CommSemiring.universally_isZeroSumFree_tfae BoolSemifield).out 3 2 :)).mp ⟨1, one_add_one⟩

/-- Positive witness for Borger's criterion: $\mathbb{B} \otimes_{\mathbb{N}} \mathbb{Z} = 0$. -/
theorem BoolSemifield.subsingleton_tensor_int : Subsingleton (BoolSemifield ⊗[ℕ] ℤ) :=
  (TensorProduct.subsingleton_boolSemifield_tensor_iff ℤ).mpr fun n ↦ ⟨-n, add_neg_cancel n⟩

/-- Negative witness for Borger's criterion: $\mathbb{B} \otimes_{\mathbb{N}} \mathbb{N}$ is not
subsingleton. -/
theorem BoolSemifield.not_subsingleton_tensor_nat : ¬ Subsingleton (BoolSemifield ⊗[ℕ] ℕ) := by
  rw [TensorProduct.subsingleton_boolSemifield_tensor_iff]
  push Not
  exact ⟨1, fun n hn ↦ one_ne_zero (IsZeroSumFree.eq_zero_of_add_eq_zero_left hn)⟩
