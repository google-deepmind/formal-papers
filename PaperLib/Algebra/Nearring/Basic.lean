module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Ring.Int.Defs

/-!
# Right Nearrings, Left-Constant Nearrings, and One-Sided Subgroups

Foundational algebraic theory of (right) nearrings, direct products of nearrings, left-constant
nearrings on additive groups, triple pointwise subset products in magmas and semigroups, and
additive subgroup subsets together with left and right $N$-subgroups:

1. Right nearrings `(N, +, *)` (`Nearring`), canonical nearring instances on non-unital associative
   rings (`NonUnitalRing.toNearring`), binary direct products (`Prod.instNearring`), and indexed
   direct products (`Pi.instNearring`), together with the unconditional right-distributive laws for
   zero, negation, subtraction, and natural/integer scalar multiples (`Nearring.zero_mul`,
   `Nearring.neg_mul`, `Nearring.sub_mul`, `Nearring.nsmul_mul`, `Nearring.zsmul_mul`).
2. The left-constant carrier `Nearring.LeftConst G` equipping any additive monoid or group `G`
   with coordinatewise operations, left-constant multiplication `a * b = a`, equivalences
   `Nearring.LeftConst.equiv` and `Nearring.LeftConst.addEquiv`, and right nearring structure.
3. Triple pointwise subset products `A * B * C` in `Set`, monotonicity, and universal absorption
   inclusions (`Set.mem_mul_mul_iff`, `Set.mul_mul_mem_mul_mul`, `Set.mul_mul_subset_mul_mul`,
   `Set.mul_univ_mul_subset_mul_univ`, `Set.mul_univ_mul_subset_univ_mul`).
4. Subset predicates for additive subgroups of additive groups (`Nearring.IsAddSubgroupSet`),
   left $N$-subgroups (`Nearring.IsLeftNSubgroup`), and right $N$-subgroups
   (`Nearring.IsRightNSubgroup`), order-isomorphic to `AddSubgroup N`
   (`Nearring.addSubgroupSetOrderIso`), with intersection closure and proper nontrivial witnesses.

## Main declarations
- `Nearring`: class of right nearrings extending `AddGroup`, `Semigroup`, and `RightDistribClass`.
- `NonUnitalRing.toNearring`, `Prod.instNearring`, `Pi.instNearring`: canonical right nearring
  instances on non-unital associative rings and binary/indexed direct products.
- `Nearring.add_mul`, `Nearring.zero_mul`, `Nearring.neg_mul`, `Nearring.sub_mul`,
  `Nearring.nsmul_mul`, `Nearring.zsmul_mul`: right-distributive algebraic and scalar identities.
- `Nearring.LeftConst`, `Nearring.LeftConst.equiv`, `Nearring.LeftConst.addEquiv`,
  `Nearring.LeftConst.instAddMonoid`, `Nearring.LeftConst.instAddCommMonoid`,
  `Nearring.LeftConst.instAddGroup`, `Nearring.LeftConst.instAddCommGroup`,
  `Nearring.LeftConst.instNearring`: left-constant carrier and right nearring structure.
- `Set.mem_mul_mul_iff`, `Set.mul_mul_mem_mul_mul`, `Set.mul_mul_subset_mul_mul`,
  `Set.mul_univ_mul_subset_mul_univ`, `Set.mul_univ_mul_subset_univ_mul`: membership, monotonicity,
  and universal absorption for triple pointwise subset products.
- `Nearring.IsAddSubgroupSet`, `Nearring.IsAddSubgroupSet.toAddSubgroup`,
  `Nearring.toAddSubgroup_carrier`, `Nearring.addSubgroupSetOrderIso`,
  `Nearring.isAddSubgroupSet_iff_exists_addSubgroup`: additive subgroup subsets of an additive group
  and their order isomorphism with `AddSubgroup N`.
- `Nearring.IsLeftNSubgroup`, `Nearring.IsRightNSubgroup`: left and right $N$-subgroups of a right
  nearring.
- `Nearring.leftConstFstZeroSet`, `Nearring.prodFstZeroSet`,
  `Nearring.exists_nontrivial_isAddSubgroupSet`, `Nearring.exists_nontrivial_isLeftNSubgroup`,
  `Nearring.exists_nontrivial_isRightNSubgroup`: proper, nonzero witnesses on nontrivial
  non-distributive right nearrings.
-/

@[expose] public section

section NearringFoundations

/-- A (right) nearring is a type `N` equipped with a (not necessarily commutative) additive
group structure and an associative multiplication satisfying the right distributive law
`(a + b) * c = a * c + b * c` for all `a, b, c : N`. -/
class Nearring (N : Type*) extends AddGroup N, Semigroup N, RightDistribClass N

namespace NonUnitalRing

/-- Every non-unital associative ring is canonically a right nearring by forgetting additive
commutativity and left distributivity. -/
instance toNearring {R : Type*} [NonUnitalRing R] : Nearring R where
  right_distrib := RightDistribClass.right_distrib

end NonUnitalRing

namespace Prod

/-- The binary direct product `M × N` of two right nearrings is canonically a right nearring under
componentwise addition and multiplication. -/
instance instNearring {M N : Type*} [Nearring M] [Nearring N] : Nearring (M × N) where
  right_distrib a b c := Prod.ext (right_distrib a.1 b.1 c.1) (right_distrib a.2 b.2 c.2)

end Prod

namespace Pi

/-- The indexed direct product `∀ i, N i` of a family of right nearrings is canonically a right
nearring under coordinatewise addition and multiplication. -/
instance instNearring {ι : Type*} {N : ι → Type*} [∀ i, Nearring (N i)] :
    Nearring (∀ i, N i) where
  right_distrib a b c := funext fun i ↦ right_distrib (a i) (b i) (c i)

end Pi

namespace Nearring

section AlgebraicLaws

variable {N : Type*} [Nearring N]

/-- Right distributivity `(a + b) * c = a * c + b * c` in a right nearring. -/
theorem add_mul (a b c : N) : (a + b) * c = a * c + b * c :=
  right_distrib a b c

/-- Left multiplication by `0` annihilates every element of a right nearring: `0 * a = 0`. -/
@[simp, grind =]
theorem zero_mul (a : N) : (0 : N) * a = 0 :=
  add_left_cancel (a := (0 : N) * a) <| by rw [← Nearring.add_mul, add_zero, add_zero]

/-- Negation commutes with multiplication on the left in a right nearring: `(-a) * b = -(a * b)`. -/
@[simp, grind =]
theorem neg_mul (a b : N) : (-a) * b = -(a * b) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← Nearring.add_mul, neg_add_cancel, Nearring.zero_mul]

/-- Subtraction distributes over multiplication from the right in a right nearring:
`(a - b) * c = a * c - b * c`. -/
theorem sub_mul (a b c : N) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, Nearring.add_mul, Nearring.neg_mul, ← sub_eq_add_neg]

/-- Natural-number scalar multiples commute with right multiplication in a right nearring:
`(n • a) * b = n • (a * b)`. -/
@[simp, grind =]
theorem nsmul_mul (n : ℕ) (a b : N) : (n • a) * b = n • (a * b) := by
  induction n with
  | zero => rw [zero_nsmul, Nearring.zero_mul, zero_nsmul]
  | succ n ih => rw [succ_nsmul, Nearring.add_mul, ih, succ_nsmul]

/-- Integer scalar multiples commute with right multiplication in a right nearring:
`(k • a) * b = k • (a * b)`. -/
@[simp, grind =]
theorem zsmul_mul (k : ℤ) (a b : N) : (k • a) * b = k • (a * b) := by
  cases k with
  | ofNat n => simp only [Int.ofNat_eq_natCast, natCast_zsmul, Nearring.nsmul_mul]
  | negSucc n => simp only [negSucc_zsmul, Nearring.neg_mul, Nearring.nsmul_mul]

end AlgebraicLaws

/-- Type wrapper equipping a carrier `G` with coordinatewise additive operations and the
left-constant multiplication `a * b = a`, producing a right nearring whenever `G` is an additive
group. -/
structure LeftConst (G : Type*) where
  /-- The underlying element of `G`. -/
  val : G

namespace LeftConst

variable {G : Type*}

/-- Two elements of `LeftConst G` are equal if their underlying values in `G` are equal. -/
@[ext]
theorem ext {a b : LeftConst G} (h : a.val = b.val) : a = b := by
  cases a; cases b; simpa using h

/-- Underlying bijection between `LeftConst G` and `G`. -/
def equiv (G : Type*) : LeftConst G ≃ G where
  toFun := LeftConst.val
  invFun := LeftConst.mk
  left_inv a := by cases a; rfl
  right_inv _ := rfl

/-- Explicit formula for `LeftConst.equiv G`. -/
theorem equiv_def (G : Type*) :
    equiv G = ⟨LeftConst.val, LeftConst.mk, fun a ↦ by cases a; rfl, fun _ ↦ rfl⟩ :=
  rfl

/-- Applying `LeftConst.equiv G` extracts the underlying value in `G`. -/
@[simp, grind =]
theorem equiv_apply (a : LeftConst G) : equiv G a = a.val :=
  rfl

/-- Applying `(LeftConst.equiv G).symm` wraps an element of `G` into `LeftConst G`. -/
@[simp, grind =]
theorem equiv_symm_apply (g : G) : (equiv G).symm g = ⟨g⟩ :=
  rfl

/-- `LeftConst G` is nontrivial whenever `G` is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (LeftConst G) :=
  (equiv G).symm.injective.nontrivial

/-- Coordinatewise zero element on `LeftConst G`. -/
instance instZero [Zero G] : Zero (LeftConst G) where
  zero := ⟨0⟩

/-- Coordinatewise addition on `LeftConst G`. -/
instance instAdd [Add G] : Add (LeftConst G) where
  add a b := ⟨a.val + b.val⟩

/-- Coordinatewise negation on `LeftConst G`. -/
instance instNeg [Neg G] : Neg (LeftConst G) where
  neg a := ⟨-a.val⟩

/-- Coordinatewise subtraction on `LeftConst G`. -/
instance instSub [Sub G] : Sub (LeftConst G) where
  sub a b := ⟨a.val - b.val⟩

/-- Left-constant multiplication `a * b = a` on `LeftConst G`. -/
instance instMul : Mul (LeftConst G) where
  mul a _ := a

/-- The underlying value of `0 : LeftConst G` is `0 : G`. -/
@[simp, grind =]
theorem zero_val [Zero G] : (0 : LeftConst G).val = 0 :=
  rfl

/-- The underlying value of `a + b` in `LeftConst G` is `a.val + b.val`. -/
@[simp, grind =]
theorem add_val [Add G] (a b : LeftConst G) : (a + b).val = a.val + b.val :=
  rfl

/-- The underlying value of `-a` in `LeftConst G` is `-a.val`. -/
@[simp, grind =]
theorem neg_val [Neg G] (a : LeftConst G) : (-a).val = -a.val :=
  rfl

/-- The underlying value of `a - b` in `LeftConst G` is `a.val - b.val`. -/
@[simp, grind =]
theorem sub_val [Sub G] (a b : LeftConst G) : (a - b).val = a.val - b.val :=
  rfl

/-- Left-constant multiplication on `LeftConst G` satisfies `a * b = a`. -/
@[simp, grind =]
theorem mul_apply (a b : LeftConst G) : a * b = a :=
  rfl

/-- The underlying value of `a * b` in `LeftConst G` is `a.val`. -/
@[grind =]
theorem mul_val (a b : LeftConst G) : (a * b).val = a.val :=
  rfl

/-- Canonical additive equivalence between `LeftConst G` and `G`. -/
def addEquiv (G : Type*) [Add G] : LeftConst G ≃+ G where
  toEquiv := equiv G
  map_add' _ _ := rfl

/-- Explicit formula for `LeftConst.addEquiv G`. -/
theorem addEquiv_def (G : Type*) [Add G] :
    addEquiv G = { toEquiv := equiv G, map_add' := fun _ _ ↦ rfl } :=
  rfl

/-- Applying `LeftConst.addEquiv G` extracts the underlying value in `G`. -/
@[simp, grind =]
theorem addEquiv_apply [Add G] (a : LeftConst G) : addEquiv G a = a.val :=
  rfl

/-- Applying `(LeftConst.addEquiv G).symm` wraps an element of `G` into `LeftConst G`. -/
@[simp, grind =]
theorem addEquiv_symm_apply [Add G] (g : G) : (addEquiv G).symm g = ⟨g⟩ :=
  rfl

/-- Induced additive monoid structure on `LeftConst G` from `AddMonoid G`. -/
instance instAddMonoid [AddMonoid G] : AddMonoid (LeftConst G) where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := ext (zero_nsmul a.val)
  nsmul_succ n a := ext (succ_nsmul a.val n)

/-- Induced commutative additive monoid structure on `LeftConst G` from `AddCommMonoid G`. -/
instance instAddCommMonoid [AddCommMonoid G] : AddCommMonoid (LeftConst G) where
  toAddMonoid := instAddMonoid
  add_comm a b := ext (add_comm a.val b.val)

/-- The underlying value of `n • a` (`n : ℕ`) in `LeftConst G` is `n • a.val`. -/
@[simp, grind =]
theorem nsmul_val [AddMonoid G] (n : ℕ) (a : LeftConst G) : (n • a).val = n • a.val := rfl

/-- Induced additive group structure on `LeftConst G` from `AddGroup G`. -/
instance instAddGroup [AddGroup G] : AddGroup (LeftConst G) where
  toAddMonoid := instAddMonoid
  neg_add_cancel a := ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)
  zsmul k a := ⟨k • a.val⟩
  zsmul_zero' a := ext (zero_zsmul a.val)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.val)

/-- The underlying value of `k • a` (`k : ℤ`) in `LeftConst G` is `k • a.val`. -/
@[simp, grind =]
theorem zsmul_val [AddGroup G] (k : ℤ) (a : LeftConst G) : (k • a).val = k • a.val := rfl

/-- Induced commutative additive group structure on `LeftConst G` from `AddCommGroup G`. -/
instance instAddCommGroup [AddCommGroup G] : AddCommGroup (LeftConst G) where
  toAddGroup := instAddGroup
  add_comm a b := ext (add_comm a.val b.val)

/-- Right nearring structure on `LeftConst G` under coordinatewise addition and left-constant
multiplication `a * b = a`. -/
instance instNearring [AddGroup G] : Nearring (LeftConst G) where
  mul_assoc _ _ _ := rfl
  right_distrib _ _ _ := rfl

end LeftConst

end Nearring

end NearringFoundations

section SubsetOperations

open scoped Pointwise

namespace Set

/-- Membership in a left-associated triple pointwise product `A * B * C` of subsets of a magma. -/
theorem mem_mul_mul_iff {N : Type*} [Mul N] {A B C : Set N} {x : N} :
    x ∈ A * B * C ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a * b * c = x := by
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b, hb, c, hc, rfl⟩
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    exact Set.mul_mem_mul (Set.mul_mem_mul ha hb) hc

/-- If `a ∈ A`, `b ∈ B`, and `c ∈ C` in a magma `N`, then `a * b * c ∈ A * B * C`. -/
theorem mul_mul_mem_mul_mul {N : Type*} [Mul N] {A B C : Set N} {a b c : N}
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    a * b * c ∈ A * B * C :=
  Set.mul_mem_mul (Set.mul_mem_mul ha hb) hc

/-- Monotonicity of triple pointwise subset multiplication `A * B * C` in all three factors. -/
theorem mul_mul_subset_mul_mul {N : Type*} [Mul N] {A₁ A₂ B₁ B₂ C₁ C₂ : Set N}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hC : C₁ ⊆ C₂) :
    A₁ * B₁ * C₁ ⊆ A₂ * B₂ * C₂ :=
  Set.mul_subset_mul (Set.mul_subset_mul hA hB) hC

/-- Right universal absorption for a triple subset product in a semigroup:
`A * Set.univ * B ⊆ A * Set.univ`. -/
theorem mul_univ_mul_subset_mul_univ {N : Type*} [Semigroup N] {A B : Set N} :
    A * Set.univ * B ⊆ A * Set.univ := by
  rw [mul_assoc]
  exact Set.mul_subset_mul_left (Set.subset_univ _)

/-- Left universal absorption for a triple subset product in a magma:
`A * Set.univ * B ⊆ Set.univ * B`. -/
theorem mul_univ_mul_subset_univ_mul {N : Type*} [Mul N] {A B : Set N} :
    A * Set.univ * B ⊆ Set.univ * B :=
  Set.mul_subset_mul_right (Set.subset_univ _)

end Set

end SubsetOperations

section AddSubgroupsAndNSubgroups

open scoped Pointwise

namespace Nearring

section GeneralAddGroup

variable {N : Type*} [AddGroup N]

/-- A subset `S` of an additive group `N` is an additive subgroup subset if `0 ∈ S` and `S` is
closed under addition and negation. -/
def IsAddSubgroupSet (S : Set N) : Prop :=
  0 ∈ S ∧ (∀ ⦃a b : N⦄, a ∈ S → b ∈ S → a + b ∈ S) ∧ (∀ ⦃a : N⦄, a ∈ S → -a ∈ S)

/-- Definitional formula for `Nearring.IsAddSubgroupSet`. -/
theorem isAddSubgroupSet_def (S : Set N) :
    IsAddSubgroupSet S =
      (0 ∈ S ∧ (∀ ⦃a b : N⦄, a ∈ S → b ∈ S → a + b ∈ S) ∧ (∀ ⦃a : N⦄, a ∈ S → -a ∈ S)) := rfl

/-- Characterization of `Nearring.IsAddSubgroupSet S` by closure under `0`, addition, and
negation. -/
@[simp, grind =]
theorem isAddSubgroupSet_iff {S : Set N} :
    IsAddSubgroupSet S ↔
      0 ∈ S ∧ (∀ ⦃a b : N⦄, a ∈ S → b ∈ S → a + b ∈ S) ∧ (∀ ⦃a : N⦄, a ∈ S → -a ∈ S) := Iff.rfl

/-- Every additive subgroup subset of an additive group contains `0`. -/
theorem IsAddSubgroupSet.zero_mem {S : Set N} (hS : IsAddSubgroupSet S) : (0 : N) ∈ S := hS.1

/-- An additive subgroup subset of an additive group is closed under addition. -/
theorem IsAddSubgroupSet.add_mem {S : Set N} (hS : IsAddSubgroupSet S) {a b : N}
    (ha : a ∈ S) (hb : b ∈ S) : a + b ∈ S := hS.2.1 ha hb

/-- An additive subgroup subset of an additive group is closed under negation. -/
theorem IsAddSubgroupSet.neg_mem {S : Set N} (hS : IsAddSubgroupSet S) {a : N}
    (ha : a ∈ S) : -a ∈ S := hS.2.2 ha

/-- An additive subgroup subset of an additive group is closed under subtraction. -/
theorem IsAddSubgroupSet.sub_mem {S : Set N} (hS : IsAddSubgroupSet S) {a b : N}
    (ha : a ∈ S) (hb : b ∈ S) : a - b ∈ S := by
  rw [sub_eq_add_neg]
  exact hS.add_mem ha (hS.neg_mem hb)

/-- Every additive subgroup subset of an additive group is nonempty. -/
theorem IsAddSubgroupSet.nonempty {S : Set N} (hS : IsAddSubgroupSet S) : S.Nonempty :=
  ⟨0, hS.zero_mem⟩

/-- An additive subgroup subset `S ⊆ N` of an additive group `N` bundled as an `AddSubgroup N`. -/
def IsAddSubgroupSet.toAddSubgroup {S : Set N} (hS : IsAddSubgroupSet S) : AddSubgroup N where
  carrier := S
  zero_mem' := hS.zero_mem
  add_mem' ha hb := hS.add_mem ha hb
  neg_mem' ha := hS.neg_mem ha

/-- Explicit definition of `Nearring.IsAddSubgroupSet.toAddSubgroup`. -/
theorem IsAddSubgroupSet.toAddSubgroup_def {S : Set N} (hS : IsAddSubgroupSet S) :
    hS.toAddSubgroup =
      { carrier := S
        zero_mem' := hS.zero_mem
        add_mem' := fun ha hb ↦ hS.add_mem ha hb
        neg_mem' := fun ha ↦ hS.neg_mem ha } := rfl

/-- Membership in `hS.toAddSubgroup` coincides with membership in `S`. -/
@[simp, grind =]
theorem IsAddSubgroupSet.mem_toAddSubgroup_iff {S : Set N} (hS : IsAddSubgroupSet S) {x : N} :
    x ∈ hS.toAddSubgroup ↔ x ∈ S := Iff.rfl

/-- The underlying carrier set of `hS.toAddSubgroup` is `S`. -/
@[simp, grind =]
theorem IsAddSubgroupSet.coe_toAddSubgroup {S : Set N} (hS : IsAddSubgroupSet S) :
    (hS.toAddSubgroup : Set N) = S := rfl

/-- The underlying carrier of any `AddSubgroup N` satisfies `Nearring.IsAddSubgroupSet`. -/
theorem isAddSubgroupSet_carrier (H : AddSubgroup N) : IsAddSubgroupSet (H : Set N) :=
  ⟨H.zero_mem, fun _ _ ha hb ↦ H.add_mem ha hb, fun _ ha ↦ H.neg_mem ha⟩

/-- Bundling the carrier of `H : AddSubgroup N` via `toAddSubgroup` recovers `H`. -/
@[simp, grind =]
theorem toAddSubgroup_carrier (H : AddSubgroup N) :
    (isAddSubgroupSet_carrier H).toAddSubgroup = H := rfl

/-- A subset `S ⊆ N` of an additive group `N` satisfies `Nearring.IsAddSubgroupSet` if and only if
it is the underlying carrier of some `H : AddSubgroup N`. -/
theorem isAddSubgroupSet_iff_exists_addSubgroup {S : Set N} :
    IsAddSubgroupSet S ↔ ∃ H : AddSubgroup N, (H : Set N) = S :=
  ⟨fun hS ↦ ⟨hS.toAddSubgroup, hS.coe_toAddSubgroup⟩,
    fun ⟨H, hH⟩ ↦ hH ▸ isAddSubgroupSet_carrier H⟩

/-- For every element `d : N` of an additive group `N`, the cyclic additive subgroup
`AddSubgroup.zmultiples d` satisfies `Nearring.IsAddSubgroupSet`. -/
theorem isAddSubgroupSet_zmultiples (d : N) :
    IsAddSubgroupSet (AddSubgroup.zmultiples d : Set N) :=
  isAddSubgroupSet_carrier (AddSubgroup.zmultiples d)

/-- The zero singleton `{0}` of an additive group satisfies `Nearring.IsAddSubgroupSet`. -/
theorem isAddSubgroupSet_singleton_zero : IsAddSubgroupSet ({0} : Set N) := by simp

/-- The whole carrier `Set.univ` of an additive group satisfies `Nearring.IsAddSubgroupSet`. -/
theorem isAddSubgroupSet_univ : IsAddSubgroupSet (Set.univ : Set N) :=
  isAddSubgroupSet_carrier (⊤ : AddSubgroup N)

/-- The binary intersection of two additive subgroup subsets of an additive group is an additive
subgroup subset. -/
theorem IsAddSubgroupSet.inter {S₁ S₂ : Set N}
    (h₁ : IsAddSubgroupSet S₁) (h₂ : IsAddSubgroupSet S₂) :
    IsAddSubgroupSet (S₁ ∩ S₂) :=
  ⟨⟨h₁.zero_mem, h₂.zero_mem⟩,
    fun _ _ ha hb ↦ ⟨h₁.add_mem ha.1 hb.1, h₂.add_mem ha.2 hb.2⟩,
    fun _ ha ↦ ⟨h₁.neg_mem ha.1, h₂.neg_mem ha.2⟩⟩

/-- Any set-family intersection `⋂₀ ℬ` of additive subgroup subsets of an additive group is an
additive subgroup subset. -/
theorem isAddSubgroupSet_sInter {ℬ : Set (Set N)}
    (hℬ : ∀ S ∈ ℬ, IsAddSubgroupSet S) :
    IsAddSubgroupSet (⋂₀ ℬ) :=
  ⟨fun S hS ↦ (hℬ S hS).zero_mem,
    fun _ _ ha hb S hS ↦ (hℬ S hS).add_mem (ha S hS) (hb S hS),
    fun _ ha S hS ↦ (hℬ S hS).neg_mem (ha S hS)⟩

/-- Any indexed intersection `⋂ i, S i` of additive subgroup subsets of an additive group is an
additive subgroup subset. -/
theorem isAddSubgroupSet_iInter {ι : Sort*} {S : ι → Set N}
    (hS : ∀ i, IsAddSubgroupSet (S i)) :
    IsAddSubgroupSet (⋂ i, S i) :=
  Set.sInter_range S ▸ isAddSubgroupSet_sInter (Set.forall_mem_range.mpr hS)

/-- Any bounded indexed intersection `⋂ i ∈ I, S i` of additive subgroup subsets of an additive
group is an additive subgroup subset. -/
theorem isAddSubgroupSet_biInter {ι : Type*} {I : Set ι} {S : ι → Set N}
    (hS : ∀ i ∈ I, IsAddSubgroupSet (S i)) :
    IsAddSubgroupSet (⋂ i ∈ I, S i) :=
  isAddSubgroupSet_iInter fun i ↦ isAddSubgroupSet_iInter (hS i)

/-- The empty subset of an additive group is never an additive subgroup subset. -/
theorem not_isAddSubgroupSet_empty : ¬ IsAddSubgroupSet (∅ : Set N) :=
  fun h ↦ h.zero_mem

end GeneralAddGroup

/-- Inclusion-preserving bijection between additive subgroup subsets of an additive group `N` and
bundled subgroups `AddSubgroup N`. -/
def addSubgroupSetOrderIso (N : Type*) [AddGroup N] :
    {S : Set N // IsAddSubgroupSet S} ≃o AddSubgroup N where
  toFun S := S.property.toAddSubgroup
  invFun H := ⟨(H : Set N), isAddSubgroupSet_carrier H⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Explicit formula for `Nearring.addSubgroupSetOrderIso`. -/
theorem addSubgroupSetOrderIso_def (N : Type*) [AddGroup N] :
    addSubgroupSetOrderIso N =
      { toFun := fun S ↦ S.property.toAddSubgroup
        invFun := fun H ↦ ⟨(H : Set N), isAddSubgroupSet_carrier H⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl } := rfl

/-- Applying `addSubgroupSetOrderIso N` sends `S` to `S.2.toAddSubgroup`. -/
@[simp, grind =]
theorem addSubgroupSetOrderIso_apply {N : Type*} [AddGroup N]
    (S : {S : Set N // IsAddSubgroupSet S}) :
    addSubgroupSetOrderIso N S = S.property.toAddSubgroup := rfl

/-- Applying `(addSubgroupSetOrderIso N).symm` wraps `H` as an additive subgroup subset. -/
@[simp, grind =]
theorem addSubgroupSetOrderIso_symm_apply {N : Type*} [AddGroup N] (H : AddSubgroup N) :
    (addSubgroupSetOrderIso N).symm H = ⟨(H : Set N), isAddSubgroupSet_carrier H⟩ := rfl

/-- The underlying set of `(addSubgroupSetOrderIso N).symm H` is `(H : Set N)`. -/
@[grind =]
theorem coe_addSubgroupSetOrderIso_symm_apply {N : Type*} [AddGroup N] (H : AddSubgroup N) :
    ((addSubgroupSetOrderIso N).symm H : Set N) = (H : Set N) := rfl

section GeneralNearring

variable {N : Type*} [Nearring N]

/-- A subset `S` of a right nearring `N` is a left `N`-subgroup if `S` is an additive subgroup
subset of `N` and `Set.univ * S ⊆ S`. -/
def IsLeftNSubgroup (S : Set N) : Prop :=
  IsAddSubgroupSet S ∧ Set.univ * S ⊆ S

/-- Definitional formula for `Nearring.IsLeftNSubgroup`. -/
theorem isLeftNSubgroup_def (S : Set N) :
    IsLeftNSubgroup S = (IsAddSubgroupSet S ∧ Set.univ * S ⊆ S) :=
  rfl

/-- Characterization of `Nearring.IsLeftNSubgroup S` via additive subgroup closure and
`Set.univ * S ⊆ S`. -/
@[simp, grind =]
theorem isLeftNSubgroup_iff {S : Set N} :
    IsLeftNSubgroup S ↔ IsAddSubgroupSet S ∧ Set.univ * S ⊆ S :=
  Iff.rfl

/-- Every left `N`-subgroup of a right nearring `N` is an additive subgroup subset. -/
theorem IsLeftNSubgroup.isAddSubgroupSet {S : Set N} (hS : IsLeftNSubgroup S) :
    IsAddSubgroupSet S :=
  hS.1

/-- Every left `N`-subgroup `S` of a right nearring `N` satisfies `Set.univ * S ⊆ S`. -/
theorem IsLeftNSubgroup.univ_mul_subset {S : Set N} (hS : IsLeftNSubgroup S) :
    Set.univ * S ⊆ S :=
  hS.2

/-- Every left `N`-subgroup of a right nearring `N` contains `0`. -/
theorem IsLeftNSubgroup.zero_mem {S : Set N} (hS : IsLeftNSubgroup S) : (0 : N) ∈ S :=
  hS.1.zero_mem

/-- Every left `N`-subgroup of a right nearring `N` is closed under addition. -/
theorem IsLeftNSubgroup.add_mem {S : Set N} (hS : IsLeftNSubgroup S) {a b : N}
    (ha : a ∈ S) (hb : b ∈ S) : a + b ∈ S :=
  hS.1.add_mem ha hb

/-- Every left `N`-subgroup of a right nearring `N` is closed under negation. -/
theorem IsLeftNSubgroup.neg_mem {S : Set N} (hS : IsLeftNSubgroup S) {a : N}
    (ha : a ∈ S) : -a ∈ S :=
  hS.1.neg_mem ha

/-- Every left `N`-subgroup of a right nearring `N` is closed under subtraction. -/
theorem IsLeftNSubgroup.sub_mem {S : Set N} (hS : IsLeftNSubgroup S) {a b : N}
    (ha : a ∈ S) (hb : b ∈ S) : a - b ∈ S :=
  hS.1.sub_mem ha hb

/-- A left `N`-subgroup of `N` is closed under left multiplication by arbitrary elements of `N`. -/
theorem IsLeftNSubgroup.mul_mem_of_mem_right {S : Set N} (hS : IsLeftNSubgroup S)
    (n : N) {s : N} (hs : s ∈ S) : n * s ∈ S :=
  hS.2 (Set.mul_mem_mul (Set.mem_univ n) hs)

/-- Elementwise characterization of left `N`-subgroups of a right nearring `N`. -/
theorem isLeftNSubgroup_iff_forall {S : Set N} :
    IsLeftNSubgroup S ↔ IsAddSubgroupSet S ∧ ∀ (n : N), ∀ s ∈ S, n * s ∈ S := by
  refine ⟨fun h ↦ ⟨h.1, fun n s hs ↦ h.mul_mem_of_mem_right n hs⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
  rintro _ ⟨n, _, s, hs, rfl⟩
  exact h2 n s hs

/-- The whole nearring `Set.univ` is a left `N`-subgroup. -/
theorem isLeftNSubgroup_univ : IsLeftNSubgroup (Set.univ : Set N) :=
  ⟨isAddSubgroupSet_univ, Set.subset_univ _⟩

/-- The binary intersection of two left `N`-subgroups of a right nearring `N` is a left
`N`-subgroup. -/
theorem IsLeftNSubgroup.inter {S₁ S₂ : Set N}
    (h₁ : IsLeftNSubgroup S₁) (h₂ : IsLeftNSubgroup S₂) :
    IsLeftNSubgroup (S₁ ∩ S₂) := by
  rw [isLeftNSubgroup_iff_forall]
  exact ⟨h₁.1.inter h₂.1, fun n s hs ↦
    ⟨h₁.mul_mem_of_mem_right n hs.1, h₂.mul_mem_of_mem_right n hs.2⟩⟩

/-- Any set-family intersection `⋂₀ ℬ` of left `N`-subgroups of `N` is a left `N`-subgroup. -/
theorem isLeftNSubgroup_sInter {ℬ : Set (Set N)}
    (hℬ : ∀ S ∈ ℬ, IsLeftNSubgroup S) :
    IsLeftNSubgroup (⋂₀ ℬ) := by
  rw [isLeftNSubgroup_iff_forall]
  refine ⟨isAddSubgroupSet_sInter fun S hS ↦ (hℬ S hS).1, ?_⟩
  intro n s hs S hS
  exact (hℬ S hS).mul_mem_of_mem_right n (hs S hS)

/-- Any indexed intersection `⋂ i, S i` of left `N`-subgroups of `N` is a left `N`-subgroup. -/
theorem isLeftNSubgroup_iInter {ι : Sort*} {S : ι → Set N}
    (hS : ∀ i, IsLeftNSubgroup (S i)) :
    IsLeftNSubgroup (⋂ i, S i) :=
  Set.sInter_range S ▸ isLeftNSubgroup_sInter (Set.forall_mem_range.mpr hS)

/-- Any bounded indexed intersection `⋂ i ∈ I, S i` of left `N`-subgroups of `N` is a left
`N`-subgroup. -/
theorem isLeftNSubgroup_biInter {ι : Type*} {I : Set ι} {S : ι → Set N}
    (hS : ∀ i ∈ I, IsLeftNSubgroup (S i)) :
    IsLeftNSubgroup (⋂ i ∈ I, S i) :=
  isLeftNSubgroup_iInter fun i ↦ isLeftNSubgroup_iInter (hS i)

/-- The empty subset of a right nearring is never a left `N`-subgroup. -/
theorem not_isLeftNSubgroup_empty : ¬ IsLeftNSubgroup (∅ : Set N) :=
  fun h ↦ not_isAddSubgroupSet_empty h.1

/-- A subset `S` of a right nearring `N` is a right `N`-subgroup if `S` is an additive subgroup
subset of `N` and `S * Set.univ ⊆ S`. -/
def IsRightNSubgroup (S : Set N) : Prop :=
  IsAddSubgroupSet S ∧ S * Set.univ ⊆ S

/-- Definitional formula for `Nearring.IsRightNSubgroup`. -/
theorem isRightNSubgroup_def (S : Set N) :
    IsRightNSubgroup S = (IsAddSubgroupSet S ∧ S * Set.univ ⊆ S) :=
  rfl

/-- Characterization of `Nearring.IsRightNSubgroup S` via additive subgroup closure and
`S * Set.univ ⊆ S`. -/
@[simp, grind =]
theorem isRightNSubgroup_iff {S : Set N} :
    IsRightNSubgroup S ↔ IsAddSubgroupSet S ∧ S * Set.univ ⊆ S :=
  Iff.rfl

/-- Every right `N`-subgroup of a right nearring `N` is an additive subgroup subset. -/
theorem IsRightNSubgroup.isAddSubgroupSet {S : Set N} (hS : IsRightNSubgroup S) :
    IsAddSubgroupSet S :=
  hS.1

/-- Every right `N`-subgroup `S` of a right nearring `N` satisfies `S * Set.univ ⊆ S`. -/
theorem IsRightNSubgroup.mul_univ_subset {S : Set N} (hS : IsRightNSubgroup S) :
    S * Set.univ ⊆ S :=
  hS.2

/-- Every right `N`-subgroup of a right nearring `N` contains `0`. -/
theorem IsRightNSubgroup.zero_mem {S : Set N} (hS : IsRightNSubgroup S) : (0 : N) ∈ S :=
  hS.1.zero_mem

/-- Every right `N`-subgroup of a right nearring `N` is closed under addition. -/
theorem IsRightNSubgroup.add_mem {S : Set N} (hS : IsRightNSubgroup S) {a b : N}
    (ha : a ∈ S) (hb : b ∈ S) : a + b ∈ S :=
  hS.1.add_mem ha hb

/-- Every right `N`-subgroup of a right nearring `N` is closed under negation. -/
theorem IsRightNSubgroup.neg_mem {S : Set N} (hS : IsRightNSubgroup S) {a : N}
    (ha : a ∈ S) : -a ∈ S :=
  hS.1.neg_mem ha

/-- Every right `N`-subgroup of a right nearring `N` is closed under subtraction. -/
theorem IsRightNSubgroup.sub_mem {S : Set N} (hS : IsRightNSubgroup S) {a b : N}
    (ha : a ∈ S) (hb : b ∈ S) : a - b ∈ S :=
  hS.1.sub_mem ha hb

/-- A right `N`-subgroup of `N` is closed under right multiplication by arbitrary elements of
`N`. -/
theorem IsRightNSubgroup.mul_mem_of_mem_left {S : Set N} (hS : IsRightNSubgroup S)
    {s : N} (hs : s ∈ S) (n : N) : s * n ∈ S :=
  hS.2 (Set.mul_mem_mul hs (Set.mem_univ n))

/-- Elementwise characterization of right `N`-subgroups of a right nearring `N`. -/
theorem isRightNSubgroup_iff_forall {S : Set N} :
    IsRightNSubgroup S ↔ IsAddSubgroupSet S ∧ ∀ s ∈ S, ∀ (n : N), s * n ∈ S := by
  refine ⟨fun h ↦ ⟨h.1, fun s hs n ↦ h.mul_mem_of_mem_left hs n⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
  rintro _ ⟨s, hs, n, _, rfl⟩
  exact h2 s hs n

/-- In every right nearring `N`, the zero singleton `{0}` is a right `N`-subgroup. -/
theorem isRightNSubgroup_singleton_zero : IsRightNSubgroup ({0} : Set N) := by
  rw [isRightNSubgroup_iff_forall]
  refine ⟨isAddSubgroupSet_singleton_zero, ?_⟩
  rintro s rfl n
  exact Nearring.zero_mul n

/-- The whole nearring `Set.univ` is a right `N`-subgroup. -/
theorem isRightNSubgroup_univ : IsRightNSubgroup (Set.univ : Set N) :=
  ⟨isAddSubgroupSet_univ, Set.subset_univ _⟩

/-- The binary intersection of two right `N`-subgroups of a right nearring `N` is a right
`N`-subgroup. -/
theorem IsRightNSubgroup.inter {S₁ S₂ : Set N}
    (h₁ : IsRightNSubgroup S₁) (h₂ : IsRightNSubgroup S₂) :
    IsRightNSubgroup (S₁ ∩ S₂) := by
  rw [isRightNSubgroup_iff_forall]
  exact ⟨h₁.1.inter h₂.1, fun s hs n ↦
    ⟨h₁.mul_mem_of_mem_left hs.1 n, h₂.mul_mem_of_mem_left hs.2 n⟩⟩

/-- Any set-family intersection `⋂₀ ℬ` of right `N`-subgroups of `N` is a right `N`-subgroup. -/
theorem isRightNSubgroup_sInter {ℬ : Set (Set N)}
    (hℬ : ∀ S ∈ ℬ, IsRightNSubgroup S) :
    IsRightNSubgroup (⋂₀ ℬ) := by
  rw [isRightNSubgroup_iff_forall]
  refine ⟨isAddSubgroupSet_sInter fun S hS ↦ (hℬ S hS).1, ?_⟩
  intro s hs n S hS
  exact (hℬ S hS).mul_mem_of_mem_left (hs S hS) n

/-- Any indexed intersection `⋂ i, S i` of right `N`-subgroups of `N` is a right `N`-subgroup. -/
theorem isRightNSubgroup_iInter {ι : Sort*} {S : ι → Set N}
    (hS : ∀ i, IsRightNSubgroup (S i)) :
    IsRightNSubgroup (⋂ i, S i) :=
  Set.sInter_range S ▸ isRightNSubgroup_sInter (Set.forall_mem_range.mpr hS)

/-- Any bounded indexed intersection `⋂ i ∈ I, S i` of right `N`-subgroups of `N` is a right
`N`-subgroup. -/
theorem isRightNSubgroup_biInter {ι : Type*} {I : Set ι} {S : ι → Set N}
    (hS : ∀ i ∈ I, IsRightNSubgroup (S i)) :
    IsRightNSubgroup (⋂ i ∈ I, S i) :=
  isRightNSubgroup_iInter fun i ↦ isRightNSubgroup_iInter (hS i)

/-- The empty subset of a right nearring is never a right `N`-subgroup. -/
theorem not_isRightNSubgroup_empty : ¬ IsRightNSubgroup (∅ : Set N) :=
  fun h ↦ not_isAddSubgroupSet_empty h.1

end GeneralNearring

section ConcreteNSubgroupWitnesses

/-- The nonempty subset `{0, 1} ⊆ ℤ` contains `0` but is not an additive subgroup subset because
`1 + 1 = 2 ∉ {0, 1}`. -/
theorem not_isAddSubgroupSet_pair_zero_one_int : ¬ IsAddSubgroupSet ({0, 1} : Set ℤ) := fun h ↦ by
  simpa using h.add_mem (Or.inr rfl) (Or.inr rfl)

/-- The nonempty subset `{0, 1} ⊆ ℤ` contains `0` but is not a left `ℤ`-subgroup. -/
theorem not_isLeftNSubgroup_pair_zero_one_int : ¬ IsLeftNSubgroup ({0, 1} : Set ℤ) :=
  fun h ↦ not_isAddSubgroupSet_pair_zero_one_int h.isAddSubgroupSet

/-- The nonempty subset `{0, 1} ⊆ ℤ` contains `0` but is not a right `ℤ`-subgroup. -/
theorem not_isRightNSubgroup_pair_zero_one_int : ¬ IsRightNSubgroup ({0, 1} : Set ℤ) :=
  fun h ↦ not_isAddSubgroupSet_pair_zero_one_int h.isAddSubgroupSet

/-- In any left-constant nearring `LeftConst G`, every left `N`-subgroup equals `Set.univ` because
`a = a * 0` belongs to `S` for every `a : LeftConst G`. -/
theorem eq_univ_of_isLeftNSubgroup_leftConst {G : Type*} [AddGroup G] {S : Set (LeftConst G)}
    (hS : IsLeftNSubgroup S) : S = Set.univ := by
  refine Set.eq_univ_of_forall fun a ↦ ?_
  simpa using hS.mul_mem_of_mem_right a hS.zero_mem

/-- In the left-constant nearring `LeftConst G` over any nontrivial additive group `G`, the zero
singleton `{0}` is not a left `N`-subgroup. -/
theorem not_isLeftNSubgroup_singleton_zero_leftConst {G : Type*} [AddGroup G] [Nontrivial G] :
    ¬ IsLeftNSubgroup ({0} : Set (LeftConst G)) := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  have hmem : (⟨g⟩ : LeftConst G) ∈ ({0} : Set (LeftConst G)) :=
    eq_univ_of_isLeftNSubgroup_leftConst h ▸ Set.mem_univ _
  exact hg (congr_arg LeftConst.val (Set.mem_singleton_iff.mp hmem))

/-- For every integer `d : ℤ`, the cyclic subgroup `AddSubgroup.zmultiples d` is a left
`ℤ`-subgroup of `ℤ`. -/
theorem isLeftNSubgroup_zmultiples_int (d : ℤ) :
    IsLeftNSubgroup (AddSubgroup.zmultiples d : Set ℤ) := by
  rw [isLeftNSubgroup_iff_forall]
  refine ⟨isAddSubgroupSet_zmultiples d, fun n s hs ↦ ?_⟩
  rcases AddSubgroup.mem_zmultiples_iff.mp hs with ⟨k, rfl⟩
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨n * k, ?_⟩
  rw [Int.zsmul_eq_mul, Int.zsmul_eq_mul, mul_assoc]

/-- For every integer `d : ℤ`, the cyclic subgroup `AddSubgroup.zmultiples d` is a right
`ℤ`-subgroup of `ℤ`. -/
theorem isRightNSubgroup_zmultiples_int (d : ℤ) :
    IsRightNSubgroup (AddSubgroup.zmultiples d : Set ℤ) := by
  rw [isRightNSubgroup_iff_forall]
  refine ⟨isAddSubgroupSet_zmultiples d, fun s hs n ↦ ?_⟩
  rcases AddSubgroup.mem_zmultiples_iff.mp hs with ⟨k, rfl⟩
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k * n, ?_⟩
  rw [Int.zsmul_eq_mul, Int.zsmul_eq_mul, mul_right_comm]

/-- The even-integer subgroup `AddSubgroup.zmultiples (2 : ℤ)` omits `1`. -/
theorem one_notMem_zmultiples_two_int :
    (1 : ℤ) ∉ (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) := by
  intro h
  rcases AddSubgroup.mem_zmultiples_iff.mp h with ⟨k, hk⟩
  rw [Int.zsmul_eq_mul] at hk
  omega

/-- The even-integer subgroup `AddSubgroup.zmultiples (2 : ℤ)` is strictly nonzero (`≠ {0}`). -/
theorem zmultiples_two_int_ne_singleton_zero :
    (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) ≠ {0} := fun h ↦ by
  have h2 : (2 : ℤ) ∈ ({0} : Set ℤ) := h ▸ AddSubgroup.mem_zmultiples (2 : ℤ)
  exact absurd (Set.mem_singleton_iff.mp h2) (by decide)

/-- The even-integer subgroup `AddSubgroup.zmultiples (2 : ℤ)` is proper (`≠ Set.univ`). -/
theorem zmultiples_two_int_ne_univ :
    (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) ≠ Set.univ :=
  fun h ↦ one_notMem_zmultiples_two_int (h.symm ▸ Set.mem_univ 1)

/-- The left-constant nearring `LeftConst ℤ` does not satisfy `LeftDistribClass`. -/
theorem not_leftDistribClass_leftConst_int :
    ¬ LeftDistribClass (LeftConst ℤ) := fun h ↦ by
  simpa using congr_arg LeftConst.val (h.left_distrib ⟨1⟩ ⟨1⟩ ⟨1⟩)

/-- The subset `{p | p.val.1 = 0}` of the non-distributive left-constant nearring
`LeftConst (ℤ × ℤ)`. -/
def leftConstFstZeroSet : Set (LeftConst (ℤ × ℤ)) :=
  {p : LeftConst (ℤ × ℤ) | p.val.1 = 0}

/-- Definitional formula for `Nearring.leftConstFstZeroSet`. -/
theorem leftConstFstZeroSet_def :
    leftConstFstZeroSet = {p : LeftConst (ℤ × ℤ) | p.val.1 = 0} :=
  rfl

/-- Membership in `leftConstFstZeroSet` holds iff the first coordinate of `p.val` vanishes. -/
@[simp, grind =]
theorem mem_leftConstFstZeroSet_iff {p : LeftConst (ℤ × ℤ)} :
    p ∈ leftConstFstZeroSet ↔ p.val.1 = 0 :=
  Iff.rfl

/-- The left-constant nearring `LeftConst (ℤ × ℤ)` does not satisfy `LeftDistribClass`. -/
theorem not_leftDistribClass_leftConst_int_prod :
    ¬ LeftDistribClass (LeftConst (ℤ × ℤ)) := fun h ↦ by
  simpa using congr_arg (fun x ↦ x.val.1) (h.left_distrib ⟨(1, 0)⟩ ⟨(1, 0)⟩ ⟨(1, 0)⟩)

/-- The subset `leftConstFstZeroSet` is an additive subgroup subset of `LeftConst (ℤ × ℤ)`. -/
theorem isAddSubgroupSet_leftConstFstZeroSet :
    IsAddSubgroupSet leftConstFstZeroSet :=
  ⟨rfl, by simp +contextual, by simp +contextual⟩

/-- The subset `leftConstFstZeroSet` is a right `N`-subgroup of `LeftConst (ℤ × ℤ)`. -/
theorem isRightNSubgroup_leftConstFstZeroSet :
    IsRightNSubgroup leftConstFstZeroSet :=
  isRightNSubgroup_iff_forall.mpr ⟨isAddSubgroupSet_leftConstFstZeroSet, fun _ hs _ ↦ hs⟩

/-- The subset `leftConstFstZeroSet` is strictly nonzero (`≠ {0}`). -/
theorem leftConstFstZeroSet_ne_singleton_zero :
    leftConstFstZeroSet ≠ {0} := fun h ↦ by
  have hmem : (⟨(0, 1)⟩ : LeftConst (ℤ × ℤ)) ∈ ({0} : Set (LeftConst (ℤ × ℤ))) := h ▸ rfl
  simpa using congr_arg (fun x ↦ x.val.2) (Set.mem_singleton_iff.mp hmem)

/-- The subset `leftConstFstZeroSet` is proper (`≠ Set.univ`). -/
theorem leftConstFstZeroSet_ne_univ :
    leftConstFstZeroSet ≠ Set.univ := fun h ↦ by
  simpa using Set.eq_univ_iff_forall.mp h ⟨(1, 0)⟩

/-- The proper right `N`-subgroup `leftConstFstZeroSet` is not a left `N`-subgroup of
`LeftConst (ℤ × ℤ)`. -/
theorem not_isLeftNSubgroup_leftConstFstZeroSet :
    ¬ IsLeftNSubgroup leftConstFstZeroSet :=
  fun h ↦ leftConstFstZeroSet_ne_univ (eq_univ_of_isLeftNSubgroup_leftConst h)

/-- The subset `{p | p.1 = 0}` of the non-distributive product nearring `ℤ × LeftConst ℤ`. -/
def prodFstZeroSet : Set (ℤ × LeftConst ℤ) :=
  {p : ℤ × LeftConst ℤ | p.1 = 0}

/-- Definitional formula for `Nearring.prodFstZeroSet`. -/
theorem prodFstZeroSet_def :
    prodFstZeroSet = {p : ℤ × LeftConst ℤ | p.1 = 0} :=
  rfl

/-- Membership in `prodFstZeroSet` holds iff the first coordinate vanishes. -/
@[simp, grind =]
theorem mem_prodFstZeroSet_iff {p : ℤ × LeftConst ℤ} :
    p ∈ prodFstZeroSet ↔ p.1 = 0 :=
  Iff.rfl

/-- The direct product nearring `ℤ × LeftConst ℤ` does not satisfy `LeftDistribClass`. -/
theorem not_leftDistribClass_int_prod_leftConst :
    ¬ LeftDistribClass (ℤ × LeftConst ℤ) := fun h ↦ by
  simpa using congr_arg (fun x ↦ x.2.val) (h.left_distrib (0, ⟨1⟩) (0, ⟨1⟩) (0, ⟨1⟩))

/-- The subset `prodFstZeroSet` is an additive subgroup subset of `ℤ × LeftConst ℤ`. -/
theorem isAddSubgroupSet_prodFstZeroSet :
    IsAddSubgroupSet prodFstZeroSet :=
  ⟨rfl, by simp +contextual, by simp +contextual⟩

/-- The subset `prodFstZeroSet` is a left `N`-subgroup of `ℤ × LeftConst ℤ`. -/
theorem isLeftNSubgroup_prodFstZeroSet :
    IsLeftNSubgroup prodFstZeroSet :=
  isLeftNSubgroup_iff_forall.mpr ⟨isAddSubgroupSet_prodFstZeroSet, by simp +contextual⟩

/-- The subset `prodFstZeroSet` is a right `N`-subgroup of `ℤ × LeftConst ℤ`. -/
theorem isRightNSubgroup_prodFstZeroSet :
    IsRightNSubgroup prodFstZeroSet :=
  isRightNSubgroup_iff_forall.mpr ⟨isAddSubgroupSet_prodFstZeroSet, by simp +contextual⟩

/-- The subset `prodFstZeroSet` is strictly nonzero (`≠ {0}`). -/
theorem prodFstZeroSet_ne_singleton_zero :
    prodFstZeroSet ≠ {0} := fun h ↦ by
  have hmem : ((0, ⟨1⟩) : ℤ × LeftConst ℤ) ∈ ({0} : Set (ℤ × LeftConst ℤ)) := h ▸ rfl
  simpa using congr_arg (fun x : ℤ × LeftConst ℤ ↦ x.2.val) (Set.mem_singleton_iff.mp hmem)

/-- The subset `prodFstZeroSet` is proper (`≠ Set.univ`). -/
theorem prodFstZeroSet_ne_univ :
    prodFstZeroSet ≠ Set.univ := fun h ↦ by
  simpa using Set.eq_univ_iff_forall.mp h (1, ⟨0⟩)

/-- There exists a nontrivial, non-distributive right nearring admitting a proper, nonzero
additive subgroup subset. -/
theorem exists_nontrivial_isAddSubgroupSet :
    ∃ (N : Type) (_ : Nearring N) (_ : Nontrivial N) (S : Set N),
      ¬ LeftDistribClass N ∧ S ≠ {0} ∧ S ≠ Set.univ ∧ IsAddSubgroupSet S :=
  ⟨ℤ × LeftConst ℤ, inferInstance, inferInstance, prodFstZeroSet,
    not_leftDistribClass_int_prod_leftConst, prodFstZeroSet_ne_singleton_zero,
    prodFstZeroSet_ne_univ, isAddSubgroupSet_prodFstZeroSet⟩

/-- There exists a nontrivial, non-distributive right nearring admitting a proper, nonzero
left `N`-subgroup. -/
theorem exists_nontrivial_isLeftNSubgroup :
    ∃ (N : Type) (_ : Nearring N) (_ : Nontrivial N) (S : Set N),
      ¬ LeftDistribClass N ∧ S ≠ {0} ∧ S ≠ Set.univ ∧ IsLeftNSubgroup S :=
  ⟨ℤ × LeftConst ℤ, inferInstance, inferInstance, prodFstZeroSet,
    not_leftDistribClass_int_prod_leftConst, prodFstZeroSet_ne_singleton_zero,
    prodFstZeroSet_ne_univ, isLeftNSubgroup_prodFstZeroSet⟩

/-- There exists a nontrivial, non-distributive right nearring admitting a proper, nonzero
right `N`-subgroup. -/
theorem exists_nontrivial_isRightNSubgroup :
    ∃ (N : Type) (_ : Nearring N) (_ : Nontrivial N) (S : Set N),
      ¬ LeftDistribClass N ∧ S ≠ {0} ∧ S ≠ Set.univ ∧ IsRightNSubgroup S :=
  ⟨LeftConst (ℤ × ℤ), inferInstance, inferInstance, leftConstFstZeroSet,
    not_leftDistribClass_leftConst_int_prod, leftConstFstZeroSet_ne_singleton_zero,
    leftConstFstZeroSet_ne_univ, isRightNSubgroup_leftConstFstZeroSet⟩

end ConcreteNSubgroupWitnesses

end Nearring

end AddSubgroupsAndNSubgroups
