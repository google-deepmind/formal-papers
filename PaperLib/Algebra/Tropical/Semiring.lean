module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Algebra.Order.Ring.Synonym
public import Mathlib.Algebra.Tropical.Basic
public import TauCeti.Algebra.Cluster.CoefficientSemifield.Hom

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Idempotent Commutative Semirings and Tropical Semifield Duality

This module develops the order-theoretic and algebraic foundations of absorptive idempotent
commutative semirings (`IdempotentSemiring`) and tropical semifield duality across `MinTropical`,
`MaxTropical`, and `TauCeti.CoefficientSemifield`:

1. **Absorptive Idempotent Commutative Semirings**:
   `IdempotentSemiring O` axiomatizes commutative semirings equipped with a partial order in the
   absorptive `min`-convention (`a + a = a`, `a ≤ b ↔ a + b = a`, `a ≤ 0`, and monotonicity of
   multiplication), together with greatest-lower-bound order laws, tropical powers
   `IdempotentSemiring.tpow`, finite tropical sums `IdempotentSemiring.tsum`, and canonical
   instances on `MinTropical (WithTop Γ)`, `(MaxTropical (WithBot Γ))ᵒᵈ`, and `α → O`.
2. **Extended Tropical Semirings, Semifields, and Negation Duality**:
   Commutative semiring and zero-divisor-free instances on `MinTropical (WithTop R)` and
   `MaxTropical (WithBot R)` for general ordered additive commutative monoids, commutative
   semifield structures on `MinTropical (WithTop G)` and `MaxTropical (WithBot G)` for ordered
   additive commutative groups, the canonical order-preserving bridges from `WithTop Γ` to
   `MinTropical (WithTop Γ)` and from `(WithBot Γ)ᵒᵈ` to `(MaxTropical (WithBot Γ))ᵒᵈ`, and the
   involutive negation semiring isomorphism
   `MaxTropical.negRingEquivMinTropical : MaxTropical (WithBot G) ≃+* MinTropical (WithTop G)`.
3. **Subtraction-Free Tropical Coefficient Semifields**:
   Canonical `TauCeti.CoefficientSemifield` instances on `MinTropical G` and `MaxTropical G`, the
   negation coefficient-semifield homomorphisms `MaxTropical.negCoefficientSemifieldHom` and
   `MinTropical.negCoefficientSemifieldHom`, and nontrivial positive and negative homomorphism
   witnesses over `ℤ`.

## Main declarations

* `IdempotentSemiring`, `IdempotentSemiring.tpow`, `IdempotentSemiring.tsum`,
  `IdempotentSemiring.le_add_iff`, `IdempotentSemiring.le_tsum_iff`,
  `IdempotentSemiring.tsum_eq_zero_iff`
* `MinTropical.instCommSemiringWithTop`, `MinTropical.instIdempotentSemiringWithTop`,
  `MinTropical.withTopOrderIso`, `MinTropical.instSemifieldWithTop`,
  `MinTropical.instCoefficientSemifield`
* `MaxTropical.instCommSemiringWithBot`, `MaxTropical.instNoZeroDivisorsWithBot`,
  `MaxTropical.mul_eq_zero_iff`, `MaxTropical.instIdempotentSemiringOrderDualWithBot`,
  `MaxTropical.withBotDualOrderIso`, `MaxTropical.instSemifieldWithBot`,
  `MaxTropical.instCoefficientSemifield`
* `MaxTropical.negRingEquivMinTropical`, `MaxTropical.negCoefficientSemifieldHom`,
  `MinTropical.negCoefficientSemifieldHom`, `MaxTropical.negCoefficientSemifieldEquiv`
* `MaxTropical.doubleCoefficientSemifieldHom`, `MaxTropical.exists_mulHom_not_map_add_int`,
  `MinTropical.exists_idempotentSemiring_withTop_int_witness`

## References

* Darij Grinberg, *The Pelletier-Ressayre hidden symmetry for Littlewood-Richardson
  coefficients*, arXiv:2008.06128 (2020) (source licensed under CC0 1.0).
-/

@[expose] public section

section IdempotentSemiringDefs

/-- A partially ordered idempotent commutative semiring `(O, +, *, 0, 1, ≤)` in the absorptive
`min`-convention: addition is idempotent (`a + a = a`), the partial order satisfies
`a ≤ b ↔ a + b = a` with top element `0` (`a ≤ 0`), and multiplication is monotone (`a ≤ b →
a * c ≤ b * c`). -/
class IdempotentSemiring (O : Type*) extends CommSemiring O, PartialOrder O where
  /-- Idempotence of tropical addition: `a + a = a`. -/
  add_idem : ∀ a : O, a + a = a
  /-- Absorptive `min`-convention characterization of the partial order: `a ≤ b ↔ a + b = a`. -/
  le_iff_add_eq_left : ∀ a b : O, a ≤ b ↔ a + b = a
  /-- The additive identity `0` (`∞`) is the greatest element under `≤`. -/
  top_eq_zero : ∀ a : O, a ≤ 0
  /-- Right-multiplication monotonicity: `a ≤ b` implies `a * c ≤ b * c`. -/
  mul_mono : ∀ ⦃a b c : O⦄, a ≤ b → a * c ≤ b * c

namespace IdempotentSemiring

variable {O : Type*} [IdempotentSemiring O]

/-- Idempotence of tropical addition in an `IdempotentSemiring`: `a + a = a`. -/
@[simp]
theorem add_self (a : O) : a + a = a :=
  add_idem a

/-- Every element of an absorptive `IdempotentSemiring` lies below the additive identity `0`. -/
@[simp]
theorem le_zero (a : O) : a ≤ 0 :=
  top_eq_zero a

variable (O) in
/-- An absorptive idempotent commutative semiring has `0` as its top element. -/
@[instance_reducible]
def toOrderTop : OrderTop O where
  top := 0
  le_top := top_eq_zero

/-- Associativity instance for `+` on an `IdempotentSemiring`. -/
instance instStdAssociativeAdd : Std.Associative ((· + ·) : O → O → O) :=
  ⟨add_assoc⟩

/-- Commutativity instance for `+` on an `IdempotentSemiring`. -/
instance instStdCommutativeAdd : Std.Commutative ((· + ·) : O → O → O) :=
  ⟨add_comm⟩

/-- Idempotence instance for `+` on an `IdempotentSemiring`. -/
instance instStdIdempotentOpAdd : Std.IdempotentOp ((· + ·) : O → O → O) :=
  ⟨add_idem⟩

/-- In an absorptive idempotent semiring, `a + b = a` when `a ≤ b`. -/
theorem add_eq_left {a b : O} (h : a ≤ b) : a + b = a :=
  (le_iff_add_eq_left a b).mp h

/-- In an absorptive idempotent semiring, `a + b = b` when `b ≤ a`. -/
theorem add_eq_right {a b : O} (h : b ≤ a) : a + b = b := by
  rw [add_comm]
  exact add_eq_left h

/-- Characterization `a + b = b ↔ b ≤ a` in an absorptive idempotent semiring. -/
theorem add_eq_right_iff {a b : O} : a + b = b ↔ b ≤ a := by
  rw [add_comm, ← le_iff_add_eq_left]

/-- The tropical sum `a + b` is a lower bound for `a`. -/
theorem add_le_left (a b : O) : a + b ≤ a := by
  rw [le_iff_add_eq_left, add_comm (a + b) a, ← add_assoc, add_idem]

/-- The tropical sum `a + b` is a lower bound for `b`. -/
theorem add_le_right (a b : O) : a + b ≤ b := by
  rw [add_comm]
  exact add_le_left b a

/-- Greatest-lower-bound property: if `c ≤ a` and `c ≤ b`, then `c ≤ a + b`. -/
theorem le_add {a b c : O} (ha : c ≤ a) (hb : c ≤ b) : c ≤ a + b := by
  rw [le_iff_add_eq_left] at ha hb ⊢
  rw [← add_assoc, ha, hb]

/-- Universal lower-bound characterization `c ≤ a + b ↔ c ≤ a ∧ c ≤ b`. -/
@[simp, grind =]
theorem le_add_iff {a b c : O} : c ≤ a + b ↔ c ≤ a ∧ c ≤ b :=
  ⟨fun h ↦ ⟨h.trans (add_le_left a b), h.trans (add_le_right a b)⟩, fun h ↦ le_add h.1 h.2⟩

/-- In an absorptive idempotent semiring, `0 ≤ a` holds if and only if `a = 0`. -/
@[simp]
theorem zero_le_iff {a : O} : 0 ≤ a ↔ a = 0 :=
  ⟨fun h ↦ le_antisymm (le_zero a) h, fun h ↦ h ▸ le_rfl⟩

/-- A binary sum in an absorptive idempotent semiring vanishes if and only if both summands
vanish. -/
@[simp]
theorem add_eq_zero_iff {a b : O} : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← zero_le_iff, le_add_iff, zero_le_iff, zero_le_iff]

/-- Tropical addition is monotone in both arguments. -/
theorem add_mono {a₁ a₂ b₁ b₂ : O} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁ + b₁ ≤ a₂ + b₂ :=
  le_add ((add_le_left a₁ b₁).trans ha) ((add_le_right a₁ b₁).trans hb)

/-- Left-multiplication monotonicity `a ≤ b → c * a ≤ c * b` in an `IdempotentSemiring`. -/
theorem mul_mono_right (c : O) {a b : O} (hab : a ≤ b) : c * a ≤ c * b := by
  rw [mul_comm c a, mul_comm c b]
  exact mul_mono hab

/-- Right-multiplication monotonicity `a ≤ b → a * c ≤ b * c` in an `IdempotentSemiring`. -/
theorem mul_mono_left {a b : O} (hab : a ≤ b) (c : O) : a * c ≤ b * c :=
  mul_mono hab

/-- Simultaneous monotonicity of multiplication `a₁ ≤ a₂ → b₁ ≤ b₂ → a₁ * b₁ ≤ a₂ * b₂` in an
`IdempotentSemiring`. -/
theorem mul_le_mul_of_le {a₁ a₂ b₁ b₂ : O} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁ * b₁ ≤ a₂ * b₂ :=
  (mul_mono_left ha b₁).trans (mul_mono_right a₂ hb)

/-- Addition on the left is monotone in an `IdempotentSemiring`. -/
instance instAddLeftMono : AddLeftMono O :=
  ⟨fun _ _ _ h ↦ add_mono le_rfl h⟩

/-- Addition on the right is monotone in an `IdempotentSemiring`. -/
instance instAddRightMono : AddRightMono O :=
  ⟨fun _ _ _ h ↦ add_mono h le_rfl⟩

/-- Multiplication on the left is monotone in an `IdempotentSemiring`. -/
instance instMulLeftMono : MulLeftMono O :=
  ⟨fun c _ _ h ↦ mul_mono_right c h⟩

/-- Multiplication on the right is monotone in an `IdempotentSemiring`. -/
instance instMulRightMono : MulRightMono O :=
  ⟨fun c _ _ h ↦ mul_mono_left h c⟩

/-- Positive natural scalar multiples collapse by idempotence: `(n + 1) • a = a`. -/
theorem succ_nsmul_eq (a : O) (n : ℕ) : (n + 1) • a = a := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ih, add_idem]

/-! ### Tropical powers `tpow` and finite tropical sums `tsum` -/

/-- The `n`-th tropical power `a ^ n` in an `IdempotentSemiring`. -/
def tpow (a : O) (n : ℕ) : O :=
  a ^ n

/-- Definitional unfolding of `IdempotentSemiring.tpow` as semiring exponentiation. -/
theorem tpow_def (a : O) (n : ℕ) : tpow a n = a ^ n :=
  rfl

/-- The zeroth tropical power `tpow a 0` equals the multiplicative identity `1`. -/
@[simp, grind =]
theorem tpow_zero (a : O) : tpow a 0 = 1 :=
  pow_zero a

/-- The first tropical power `tpow a 1` equals `a` in an `IdempotentSemiring`. -/
theorem tpow_one (a : O) : tpow a 1 = a :=
  pow_one a

/-- Successor recurrence for tropical powers: `tpow a (n + 1) = tpow a n * a`. -/
@[simp, grind =]
theorem tpow_succ (a : O) (n : ℕ) : tpow a (n + 1) = tpow a n * a :=
  pow_succ a n

/-- Tropical powers convert exponent addition into tropical multiplication:
`tpow a (m + n) = tpow a m * tpow a n`. -/
theorem tpow_add (a : O) (m n : ℕ) : tpow a (m + n) = tpow a m * tpow a n :=
  pow_add a m n

/-- Tropical power of a product exponent satisfies `tpow a (m * n) = tpow (tpow a m) n`. -/
theorem tpow_mul (a : O) (m n : ℕ) : tpow a (m * n) = tpow (tpow a m) n :=
  pow_mul a m n

/-- Tropical power distributes over tropical multiplication:
`tpow (a * b) n = tpow a n * tpow b n`. -/
theorem mul_tpow (a b : O) (n : ℕ) : tpow (a * b) n = tpow a n * tpow b n :=
  mul_pow a b n

/-- Monotonicity of tropical powers `tpow` in the base. -/
theorem tpow_mono {a b : O} (h : a ≤ b) (n : ℕ) : tpow a n ≤ tpow b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tpow_succ, tpow_succ]
    exact mul_le_mul_of_le ih h

/-- Finite tropical sum `∑ i ∈ s, f i` over a finite index set `s`. -/
def tsum {ι : Type*} (s : Finset ι) (f : ι → O) : O :=
  ∑ i ∈ s, f i

/-- Definitional unfolding of `IdempotentSemiring.tsum` as a `Finset.sum`. -/
theorem tsum_def {ι : Type*} (s : Finset ι) (f : ι → O) :
    tsum s f = ∑ i ∈ s, f i :=
  rfl

/-- The finite tropical sum over the empty finset is `0`. -/
@[simp, grind =]
theorem tsum_empty {ι : Type*} (f : ι → O) : tsum (∅ : Finset ι) f = 0 :=
  Finset.sum_empty

/-- The finite tropical sum over a singleton `{i}` equals `f i`. -/
@[simp]
theorem tsum_singleton {ι : Type*} (i : ι) (f : ι → O) :
    tsum ({i} : Finset ι) f = f i :=
  Finset.sum_singleton f i

/-- Because addition in an `IdempotentSemiring` is idempotent, inserting `i` into `s` prefixes
`f i` unconditionally without requiring `i ∉ s`. -/
@[simp]
theorem tsum_insert {ι : Type*} [DecidableEq ι] (i : ι) (s : Finset ι) (f : ι → O) :
    tsum (insert i s) f = f i + tsum s f := by
  by_cases hi : i ∈ s
  · rw [Finset.insert_eq_of_mem hi, tsum_def, ← Finset.add_sum_erase s f hi, ← add_assoc, add_idem]
  · exact Finset.sum_insert hi

/-- Universal lower-bound characterization of finite tropical sums:
`r ≤ tsum s f ↔ ∀ i ∈ s, r ≤ f i`. -/
@[simp, grind =]
theorem le_tsum_iff {ι : Type*} {s : Finset ι} {f : ι → O} {r : O} :
    r ≤ tsum s f ↔ ∀ i ∈ s, r ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => rw [tsum_insert, le_add_iff, ih, Finset.forall_mem_insert]

/-- Each summand bounds the finite tropical sum from above: `tsum s f ≤ f i` for `i ∈ s`. -/
theorem tsum_le_of_mem {ι : Type*} {s : Finset ι} {f : ι → O} {i : ι} (hi : i ∈ s) :
    tsum s f ≤ f i :=
  (le_tsum_iff.mp le_rfl) i hi

/-- Enlarging the index finset decreases (refines) the finite tropical sum. -/
theorem tsum_anti_subset {ι : Type*} {s₁ s₂ : Finset ι} (h : s₁ ⊆ s₂) (f : ι → O) :
    tsum s₂ f ≤ tsum s₁ f :=
  le_tsum_iff.mpr fun _ hi ↦ tsum_le_of_mem (h hi)

/-- Pointwise monotonicity of finite tropical sums. -/
theorem tsum_mono {ι : Type*} {s : Finset ι} {f g : ι → O} (h : ∀ i ∈ s, f i ≤ g i) :
    tsum s f ≤ tsum s g :=
  le_tsum_iff.mpr fun i hi ↦ (tsum_le_of_mem hi).trans (h i hi)

/-- Pointwise equality on the index finset `s` implies equality of finite tropical sums. -/
theorem tsum_congr {ι : Type*} {s : Finset ι} {f g : ι → O} (h : ∀ i ∈ s, f i = g i) :
    tsum s f = tsum s g :=
  Finset.sum_congr rfl h

/-- Tropical multiplication distributes over finite tropical sums. -/
theorem mul_tsum {ι : Type*} (a : O) (s : Finset ι) (f : ι → O) :
    a * tsum s f = tsum s (fun i ↦ a * f i) :=
  Finset.mul_sum s f a

/-- Right tropical multiplication distributes over finite tropical sums. -/
theorem tsum_mul {ι : Type*} (s : Finset ι) (f : ι → O) (a : O) :
    tsum s f * a = tsum s (fun i ↦ f i * a) :=
  Finset.sum_mul s f a

/-- A finite tropical sum over `s` equals `0` (`∞`) if and only if every term on `s` equals `0`. -/
@[simp, grind =]
theorem tsum_eq_zero_iff {ι : Type*} {s : Finset ι} {f : ι → O} :
    tsum s f = 0 ↔ ∀ i ∈ s, f i = 0 := by
  simp only [← zero_le_iff, le_tsum_iff]

/-- Finite tropical sum over a union splits as the tropical sum of the two partial sums. -/
theorem tsum_union {ι : Type*} [DecidableEq ι] (s₁ s₂ : Finset ι) (f : ι → O) :
    tsum (s₁ ∪ s₂) f = tsum s₁ f + tsum s₂ f := by
  induction s₁ using Finset.induction_on with
  | empty => simp
  | insert a s₁ _ ih => rw [Finset.insert_union, tsum_insert, tsum_insert, ih, add_assoc]

end IdempotentSemiring

namespace Pi

/-- Pointwise `IdempotentSemiring` instance on function spaces `α → O`. -/
instance instIdempotentSemiring {α O : Type*} [IdempotentSemiring O] :
    IdempotentSemiring (α → O) where
  add_idem f := funext fun x ↦ IdempotentSemiring.add_idem (f x)
  le_iff_add_eq_left f g := by
    simp only [Pi.le_def, IdempotentSemiring.le_iff_add_eq_left, funext_iff, Pi.add_apply]
  top_eq_zero f x := IdempotentSemiring.top_eq_zero (f x)
  mul_mono {_ _ h} hab x := IdempotentSemiring.mul_mono (hab x)

end Pi

namespace IdempotentSemiring

/-- Pointwise evaluation of `IdempotentSemiring.tpow` on function spaces `α → O`. -/
@[simp]
theorem tpow_apply {α O : Type*} [IdempotentSemiring O] (f : α → O) (n : ℕ)
    (x : α) :
    tpow f n x = tpow (f x) n :=
  Pi.pow_apply f n x

/-- Pointwise evaluation of `IdempotentSemiring.tsum` on function spaces `α → O`. -/
@[simp]
theorem tsum_apply {ι α O : Type*} [IdempotentSemiring O] (s : Finset ι)
    (f : ι → α → O) (x : α) :
    tsum s f x = tsum s (fun i ↦ f i x) :=
  Finset.sum_apply x s f

end IdempotentSemiring

end IdempotentSemiringDefs

section ExtendedTropicalSemirings

namespace MinTropical

/-- For any linearly ordered additive commutative monoid `Γ` with monotone addition (without
requiring cancellation), `MinTropical (WithTop Γ)` is a commutative semiring with tropical
addition `min` (identity `0 = trop ⊤`) and tropical multiplication `+` (identity `1 = trop 0`). -/
instance instCommSemiringWithTop {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] : CommSemiring (MinTropical (WithTop Γ)) where
  zero_mul a := untrop_injective (by simp)
  mul_zero a := untrop_injective (by simp)

/-- Canonical absorptive `IdempotentSemiring` instance on `MinTropical (WithTop Γ)` for an ordered
additive commutative monoid `Γ`. -/
instance instIdempotentSemiringWithTop {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] : IdempotentSemiring (MinTropical (WithTop Γ)) where
  add_idem := add_self
  le_iff_add_eq_left _ _ := add_eq_left_iff.symm
  top_eq_zero := le_zero
  mul_mono {_ _ c} h := mul_le_mul_left h c

/-- Canonical order-preserving multiplicative bridge from `WithTop Γ` to
`MinTropical (WithTop Γ)`, intertwining `min` with `+`, `+` with `*`, `⊤` with `0`, and `0` with
`1`. -/
def withTopOrderIso {Γ : Type*} [Preorder Γ] : WithTop Γ ≃o MinTropical (WithTop Γ) :=
  tropOrderIso

/-- Definitional unfolding of `MinTropical.withTopOrderIso` as `tropOrderIso`. -/
theorem withTopOrderIso_def {Γ : Type*} [Preorder Γ] :
    (withTopOrderIso : WithTop Γ ≃o MinTropical (WithTop Γ)) = tropOrderIso :=
  rfl

/-- Forward evaluation of `MinTropical.withTopOrderIso` applies `MinTropical.trop`. -/
@[simp, grind =]
theorem withTopOrderIso_apply {Γ : Type*} [Preorder Γ] (x : WithTop Γ) :
    withTopOrderIso x = trop x :=
  rfl

/-- Inverse evaluation of `MinTropical.withTopOrderIso` applies `MinTropical.untrop`. -/
@[simp, grind =]
theorem withTopOrderIso_symm_apply {Γ : Type*} [Preorder Γ] (x : MinTropical (WithTop Γ)) :
    withTopOrderIso.symm x = untrop x :=
  rfl

/-- `MinTropical.withTopOrderIso` maps `⊤` to the tropical zero `0`. -/
@[simp]
theorem withTopOrderIso_top {Γ : Type*} [Preorder Γ] :
    withTopOrderIso (⊤ : WithTop Γ) = 0 :=
  rfl

/-- `MinTropical.withTopOrderIso` maps `0` to the tropical one `1`. -/
@[simp]
theorem withTopOrderIso_zero {Γ : Type*} [Preorder Γ] [Zero Γ] :
    withTopOrderIso (0 : WithTop Γ) = 1 :=
  rfl

/-- `MinTropical.withTopOrderIso` converts `min` to tropical addition `+`. -/
@[simp]
theorem withTopOrderIso_min {Γ : Type*} [LinearOrder Γ] (x y : WithTop Γ) :
    withTopOrderIso (min x y) = withTopOrderIso x + withTopOrderIso y :=
  rfl

/-- `MinTropical.withTopOrderIso` converts `+` to tropical multiplication `*`. -/
@[simp]
theorem withTopOrderIso_add {Γ : Type*} [Preorder Γ] [Add Γ] (x y : WithTop Γ) :
    withTopOrderIso (x + y) = withTopOrderIso x * withTopOrderIso y :=
  rfl

/-- Commutative semifield structure on `MinTropical (WithTop G)` for a linearly ordered additive
commutative group `G`, with `0⁻¹ = 0` (`trop ⊤`) and `(trop (g : G))⁻¹ = trop (-g)`. -/
instance instSemifieldWithTop {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] : Semifield (MinTropical (WithTop G)) where
  div_eq_mul_inv a b := untrop_injective <| by
    cases ha : untrop a <;> cases hb : untrop b <;>
      simp [ha, hb, ← WithTop.coe_add, ← WithTop.LinearOrderedAddCommGroup.coe_neg, sub_eq_add_neg]
  inv_zero := untrop_injective (by simp)
  mul_inv_cancel x hx := untrop_injective <| by
    have hx' : untrop x ≠ ⊤ := fun h ↦ hx (untrop_injective h)
    exact LinearOrderedAddCommGroupWithTop.add_neg_cancel_of_ne_top hx'
  nnqsmul := _

/-- Semifield inversion on finite elements of `MinTropical (WithTop G)` negates the underlying
group element. -/
@[simp]
theorem inv_trop_coe {G : Type*} [AddCommGroup G]
    (g : G) :
    (trop (g : WithTop G))⁻¹ = trop ((-g : G) : WithTop G) :=
  rfl

/-- Semifield division on finite elements of `MinTropical (WithTop G)` subtracts the underlying
group elements. -/
@[simp]
theorem div_trop_coe {G : Type*} [AddCommGroup G]
    (g h : G) :
    trop (g : WithTop G) / trop (h : WithTop G) = trop ((g - h : G) : WithTop G) :=
  rfl

/-- Canonical subtraction-free `TauCeti.CoefficientSemifield` structure on `MinTropical G` for a
linearly ordered additive commutative group `G` (`*` is group `+` and auxiliary `+` is `min`). -/
instance instCoefficientSemifield {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] : TauCeti.CoefficientSemifield (MinTropical G) where

end MinTropical

namespace MaxTropical

/-- For any linearly ordered additive commutative monoid `R` with monotone addition,
`MaxTropical (WithBot R)` forms a commutative semiring with tropical addition `max` (identity
`0 = trop ⊥`) and tropical multiplication `+` (identity `1 = trop 0`). -/
instance instCommSemiringWithBot {R : Type*} [AddCommMonoid R] [LinearOrder R]
    [AddLeftMono R] [AddRightMono R] : CommSemiring (MaxTropical (WithBot R)) where
  zero_mul _ := untrop_injective (by simp [WithBot.bot_add])
  mul_zero _ := untrop_injective (by simp [WithBot.add_bot])

/-- A tropical product in `MaxTropical (WithBot R)` vanishes if and only if one of its factors
vanishes. -/
theorem mul_eq_zero_iff {R : Type*} [AddCommMonoid R] {a b : MaxTropical (WithBot R)} :
    a * b = 0 ↔ a = 0 ∨ b = 0 := by
  simp [← untrop_inj_iff, WithBot.add_eq_bot]

/-- `MaxTropical (WithBot R)` has no zero divisors over any additive commutative monoid `R`. -/
instance instNoZeroDivisorsWithBot {R : Type*} [AddCommMonoid R] :
    NoZeroDivisors (MaxTropical (WithBot R)) :=
  ⟨mul_eq_zero_iff.mp⟩

/-- Positive natural scalar multiples in `MaxTropical R` collapse by idempotence:
`(n + 1) • x = x`. -/
@[simp]
theorem succ_nsmul {R : Type*} [LinearOrder R] [OrderBot R] (x : MaxTropical R) (n : ℕ) :
    (n + 1) • x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [add_nsmul, ih, one_nsmul, add_self]

/-- Canonical absorptive `IdempotentSemiring` structure on `(MaxTropical (WithBot Γ))ᵒᵈ` (isomorphic
as a partially ordered carrier to `(WithBot Γ)ᵒᵈ`), where addition is `max`, multiplication is `+`,
and the dual order satisfies `a ≤ b ↔ max a b = a`. -/
instance instIdempotentSemiringOrderDualWithBot {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] : IdempotentSemiring (MaxTropical (WithBot Γ))ᵒᵈ where
  add_idem a := OrderDual.rec (fun x ↦ congrArg OrderDual.toDual (add_self x)) a
  le_iff_add_eq_left a b := by
    induction a using OrderDual.rec with
    | toDual x =>
      induction b using OrderDual.rec with
      | toDual y =>
        change y ≤ x ↔ OrderDual.toDual (x + y) = OrderDual.toDual x
        rw [OrderDual.toDual_inj, add_eq_left_iff]
  top_eq_zero a := OrderDual.rec (fun x ↦ le_zero x) a
  mul_mono {a b c} h := by
    induction a using OrderDual.rec with
    | toDual x =>
      induction b using OrderDual.rec with
      | toDual y =>
        induction c using OrderDual.rec with
        | toDual z =>
          change y * z ≤ x * z
          exact add_le_add_left (show untrop y ≤ untrop x from h) (untrop z)

/-- Canonical order isomorphism `(WithBot Γ)ᵒᵈ ≃o (MaxTropical (WithBot Γ))ᵒᵈ` transporting the
dual max-plus order structure on `(WithBot Γ)ᵒᵈ` to `(MaxTropical (WithBot Γ))ᵒᵈ`. -/
def withBotDualOrderIso {Γ : Type*} [Preorder Γ] :
    (WithBot Γ)ᵒᵈ ≃o (MaxTropical (WithBot Γ))ᵒᵈ :=
  tropOrderIso.dual

/-- Forward evaluation of `MaxTropical.withBotDualOrderIso`. -/
@[simp, grind =]
theorem withBotDualOrderIso_apply {Γ : Type*} [Preorder Γ] (x : (WithBot Γ)ᵒᵈ) :
    withBotDualOrderIso x = OrderDual.toDual (trop (OrderDual.ofDual x)) :=
  rfl

/-- Inverse evaluation of `MaxTropical.withBotDualOrderIso`. -/
@[simp, grind =]
theorem withBotDualOrderIso_symm_apply {Γ : Type*} [Preorder Γ]
    (x : (MaxTropical (WithBot Γ))ᵒᵈ) :
    withBotDualOrderIso.symm x = OrderDual.toDual (untrop (OrderDual.ofDual x)) :=
  rfl

/-- Commutative semifield structure on `MaxTropical (WithBot G)` for a linearly ordered additive
commutative group `G`, with `0⁻¹ = 0` (`trop ⊥`) and `(trop (g : G))⁻¹ = trop (-g)`. -/
instance instSemifieldWithBot {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] : Semifield (MaxTropical (WithBot G)) where
  inv x := trop (WithBot.map (fun a : G ↦ -a) (untrop x))
  inv_zero := untrop_injective (by simp)
  mul_inv_cancel x hx := untrop_injective <| by
    cases h : untrop x with
    | bot => exact absurd (untrop_injective h) hx
    | coe a => simp [h, ← WithBot.coe_add]
  nnqsmul := _

/-- Unwrapping semifield inversion in `MaxTropical (WithBot G)` maps `WithBot.map (-·)` over
`untrop x`. -/
@[simp]
theorem untrop_inv_withBot {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (x : MaxTropical (WithBot G)) :
    untrop x⁻¹ = WithBot.map (fun a : G ↦ -a) (untrop x) :=
  rfl

/-- Semifield inversion on finite elements of `MaxTropical (WithBot G)` negates the underlying
group element. -/
@[simp]
theorem inv_trop_coe {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (g : G) :
    (trop (g : WithBot G))⁻¹ = trop ((-g : G) : WithBot G) :=
  rfl

/-- Semifield division on finite elements of `MaxTropical (WithBot G)` subtracts the underlying
group elements. -/
@[simp]
theorem div_trop_coe {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (g h : G) :
    trop (g : WithBot G) / trop (h : WithBot G) = trop ((g - h : G) : WithBot G) := by
  rw [div_eq_mul_inv, inv_trop_coe, ← trop_add, ← WithBot.coe_add, sub_eq_add_neg]

/-! ### Negation semiring equivalence `MaxTropical (WithBot G) ≃+* MinTropical (WithTop G)` -/

/-- Canonical negation semiring isomorphism `MaxTropical (WithBot G) ≃+* MinTropical (WithTop G)`
sending `0 = trop ⊥` to `0 = trop ⊤` and `trop (x : G)` to `trop (-x : WithTop G)`. -/
def negRingEquivMinTropical {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] :
    MaxTropical (WithBot G) ≃+* MinTropical (WithTop G) where
  toFun x :=
    MinTropical.trop (WithBot.recBotCoe ⊤ (fun g : G ↦ ((-g : G) : WithTop G)) (untrop x))
  invFun y :=
    trop (WithTop.recTopCoe ⊥ (fun g : G ↦ ((-g : G) : WithBot G)) (MinTropical.untrop y))
  left_inv x := by
    apply untrop_injective
    cases h : untrop x with
    | bot => simp [h]
    | coe g =>
      simp only [h, untrop_trop, MinTropical.untrop_trop, WithBot.recBotCoe_coe,
        WithTop.recTopCoe_coe, neg_neg]
  right_inv y := by
    apply MinTropical.untrop_injective
    cases h : MinTropical.untrop y with
    | top => simp [h]
    | coe g =>
      simp only [h, MinTropical.untrop_trop, untrop_trop, WithTop.recTopCoe_coe,
        WithBot.recBotCoe_coe, neg_neg]
  map_mul' x y := by
    apply MinTropical.untrop_injective
    cases hx : untrop x with
    | bot => simp [hx]
    | coe g =>
      cases hy : untrop y with
      | bot => simp [hx, hy]
      | coe h =>
        simp only [untrop_mul, hx, hy, ← WithBot.coe_add, WithBot.recBotCoe_coe,
          MinTropical.untrop_mul, MinTropical.untrop_trop, ← WithTop.coe_add, neg_add_rev,
          add_comm]
  map_add' x y := by
    apply MinTropical.untrop_injective
    cases hx : untrop x with
    | bot => simp [hx]
    | coe g =>
      cases hy : untrop y with
      | bot => simp [hx, hy]
      | coe h =>
        simp only [untrop_add, hx, hy, ← WithBot.coe_max, WithBot.recBotCoe_coe,
          MinTropical.untrop_add, MinTropical.untrop_trop, ← WithTop.coe_min, min_neg_neg]

/-- Definitional unfolding of `MaxTropical.negRingEquivMinTropical`. -/
theorem negRingEquivMinTropical_def {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (x : MaxTropical (WithBot G)) :
    negRingEquivMinTropical x =
      MinTropical.trop (WithBot.recBotCoe ⊤ (fun g : G ↦ ((-g : G) : WithTop G)) (untrop x)) :=
  rfl

/-- On finite elements, `MaxTropical.negRingEquivMinTropical` sends `trop g` to
`MinTropical.trop (-g)`. -/
@[simp, grind =]
theorem negRingEquivMinTropical_apply_coe {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (g : G) :
    negRingEquivMinTropical (trop (g : WithBot G)) =
      MinTropical.trop ((-g : G) : WithTop G) :=
  rfl

/-- `negRingEquivMinTropical` sends `trop ⊥` in `MaxTropical (WithBot G)` to
`MinTropical.trop ⊤` in `MinTropical (WithTop G)`. -/
theorem negRingEquivMinTropical_apply_bot {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] :
    negRingEquivMinTropical (trop (⊥ : WithBot G)) = MinTropical.trop (⊤ : WithTop G) :=
  rfl

/-- On finite elements, `MaxTropical.negRingEquivMinTropical.symm` sends `MinTropical.trop g` to
`trop (-g)`. -/
@[simp, grind =]
theorem negRingEquivMinTropical_symm_apply_coe {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (g : G) :
    negRingEquivMinTropical.symm (MinTropical.trop (g : WithTop G)) =
      trop ((-g : G) : WithBot G) :=
  rfl

/-- `negRingEquivMinTropical.symm` sends `MinTropical.trop ⊤` in `MinTropical (WithTop G)` to
`trop ⊥` in `MaxTropical (WithBot G)`. -/
theorem negRingEquivMinTropical_symm_apply_top {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] :
    negRingEquivMinTropical.symm (MinTropical.trop (⊤ : WithTop G)) =
      trop (⊥ : WithBot G) :=
  rfl

/-- `negRingEquivMinTropical` reverses the order: `e y ≤ e x ↔ x ≤ y`. -/
@[simp]
theorem negRingEquivMinTropical_le_iff {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {x y : MaxTropical (WithBot G)} :
    negRingEquivMinTropical y ≤ negRingEquivMinTropical x ↔ x ≤ y := by
  rw [← add_eq_left_iff, ← negRingEquivMinTropical.injective.eq_iff, map_add,
    MinTropical.add_eq_left_iff]

/-- `negRingEquivMinTropical` commutes with semifield inversion. -/
theorem negRingEquivMinTropical_inv {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (x : MaxTropical (WithBot G)) :
    negRingEquivMinTropical x⁻¹ = (negRingEquivMinTropical x)⁻¹ :=
  map_inv₀ negRingEquivMinTropical x

/-! ### Subtraction-free `TauCeti.CoefficientSemifield` structures and negation duality -/

/-- Canonical subtraction-free `TauCeti.CoefficientSemifield` structure on `MaxTropical G` for a
linearly ordered additive commutative group `G` (`*` is group `+` and auxiliary `+` is `max`). -/
instance instCoefficientSemifield {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] : TauCeti.CoefficientSemifield (MaxTropical G) where

/-- Negation `trop g ↦ trop (-g)` as a homomorphism of subtraction-free coefficient semifields from
`MaxTropical G` to `MinTropical G`. -/
def negCoefficientSemifieldHom {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] :
    TauCeti.CoefficientSemifieldHom (MaxTropical G) (MinTropical G) where
  toFun x := MinTropical.trop (-untrop x)
  map_one' := MinTropical.untrop_injective neg_zero
  map_mul' x y := MinTropical.untrop_injective (by simp [neg_add_rev, add_comm])
  map_add' x y := MinTropical.untrop_injective (min_neg_neg (untrop x) (untrop y)).symm

/-- Definitional unfolding of `MaxTropical.negCoefficientSemifieldHom`. -/
theorem negCoefficientSemifieldHom_def {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (x : MaxTropical G) :
    negCoefficientSemifieldHom x = MinTropical.trop (-untrop x) :=
  rfl

/-- Evaluation of `MaxTropical.negCoefficientSemifieldHom` on `trop g`. -/
@[simp, grind =]
theorem negCoefficientSemifieldHom_apply {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (g : G) :
    negCoefficientSemifieldHom (trop g) = MinTropical.trop (-g) :=
  rfl

end MaxTropical

namespace MinTropical

/-- Negation `trop g ↦ trop (-g)` as the inverse homomorphism of subtraction-free coefficient
semifields from `MinTropical G` to `MaxTropical G`. -/
def negCoefficientSemifieldHom {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] :
    TauCeti.CoefficientSemifieldHom (MinTropical G) (MaxTropical G) where
  toFun x := MaxTropical.trop (-untrop x)
  map_one' := MaxTropical.untrop_injective neg_zero
  map_mul' x y := MaxTropical.untrop_injective (by simp [neg_add_rev, add_comm])
  map_add' x y := MaxTropical.untrop_injective (max_neg_neg (untrop x) (untrop y)).symm

/-- Definitional unfolding of `MinTropical.negCoefficientSemifieldHom`. -/
theorem negCoefficientSemifieldHom_def {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (x : MinTropical G) :
    negCoefficientSemifieldHom x = MaxTropical.trop (-untrop x) :=
  rfl

/-- Evaluation of `MinTropical.negCoefficientSemifieldHom` on `trop g`. -/
@[simp, grind =]
theorem negCoefficientSemifieldHom_apply {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (g : G) :
    negCoefficientSemifieldHom (trop g) = MaxTropical.trop (-g) :=
  rfl

end MinTropical

namespace MaxTropical

section CoefficientDuality

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Composing `MinTropical.negCoefficientSemifieldHom` after
`MaxTropical.negCoefficientSemifieldHom` yields the identity homomorphism on `MaxTropical G`. -/
@[simp]
theorem negCoefficientSemifieldHom_comp_symm :
    (MinTropical.negCoefficientSemifieldHom (G := G)).comp negCoefficientSemifieldHom =
      TauCeti.CoefficientSemifieldHom.id (MaxTropical G) := by
  ext x
  rw [TauCeti.CoefficientSemifieldHom.comp_apply, TauCeti.CoefficientSemifieldHom.id_apply]
  exact untrop_injective (neg_neg (untrop x))

/-- Composing `MaxTropical.negCoefficientSemifieldHom` after
`MinTropical.negCoefficientSemifieldHom` yields the identity homomorphism on `MinTropical G`. -/
@[simp]
theorem symm_comp_negCoefficientSemifieldHom :
    (negCoefficientSemifieldHom (G := G)).comp MinTropical.negCoefficientSemifieldHom =
      TauCeti.CoefficientSemifieldHom.id (MinTropical G) := by
  ext x
  rw [TauCeti.CoefficientSemifieldHom.comp_apply, TauCeti.CoefficientSemifieldHom.id_apply]
  exact MinTropical.untrop_injective (neg_neg (MinTropical.untrop x))

/-- Explicit multiplicative equivalence `MaxTropical G ≃* MinTropical G` given by negation,
intertwining both tropical multiplication and auxiliary tropical addition. -/
def negCoefficientSemifieldEquiv : MaxTropical G ≃* MinTropical G where
  toFun := negCoefficientSemifieldHom
  invFun := MinTropical.negCoefficientSemifieldHom
  left_inv x := untrop_injective (neg_neg (untrop x))
  right_inv y := MinTropical.untrop_injective (neg_neg (MinTropical.untrop y))
  map_mul' := map_mul negCoefficientSemifieldHom

/-- Forward evaluation of `MaxTropical.negCoefficientSemifieldEquiv` on `trop g`. -/
@[simp, grind =]
theorem negCoefficientSemifieldEquiv_apply (g : G) :
    negCoefficientSemifieldEquiv (trop g) = MinTropical.trop (-g) :=
  rfl

/-- Inverse evaluation of `MaxTropical.negCoefficientSemifieldEquiv` on `MinTropical.trop g`. -/
@[simp, grind =]
theorem negCoefficientSemifieldEquiv_symm_apply (g : G) :
    negCoefficientSemifieldEquiv.symm (MinTropical.trop g) = trop (-g) :=
  rfl

/-- `MaxTropical.negCoefficientSemifieldEquiv` preserves auxiliary tropical addition. -/
@[simp]
theorem negCoefficientSemifieldEquiv_add (x y : MaxTropical G) :
    negCoefficientSemifieldEquiv (x + y) =
      negCoefficientSemifieldEquiv x + negCoefficientSemifieldEquiv y :=
  map_add negCoefficientSemifieldHom x y

/-- Compatibility of `negRingEquivMinTropical` on finite elements with
`negCoefficientSemifieldEquiv`. -/
theorem negRingEquivMinTropical_trop_coe_eq (x : MaxTropical G) :
    negRingEquivMinTropical (trop ((untrop x : G) : WithBot G)) =
      MinTropical.trop ((MinTropical.untrop (negCoefficientSemifieldEquiv x) : G) : WithTop G) :=
  rfl

end CoefficientDuality

/-! ### Nontrivial concrete witnesses on `MaxTropical ℤ` and `MinTropical (WithTop ℤ)` -/

/-- The doubling endomorphism `trop n ↦ trop (2 • n)` (`x ↦ x ^ 2`) on the subtraction-free
tropical coefficient semifield `MaxTropical ℤ`. -/
def doubleCoefficientSemifieldHom :
    TauCeti.CoefficientSemifieldHom (MaxTropical ℤ) (MaxTropical ℤ) where
  toFun x := x ^ 2
  map_one' := one_pow 2
  map_mul' x y := mul_pow x y 2
  map_add' x y := add_pow x y 2

/-- Evaluation of `MaxTropical.doubleCoefficientSemifieldHom` on `trop n`. -/
@[simp, grind =]
theorem doubleCoefficientSemifieldHom_apply (n : ℤ) :
    doubleCoefficientSemifieldHom (trop n) = trop (2 • n) :=
  rfl

/-- Non-vacuity witness: `doubleCoefficientSemifieldHom` on `MaxTropical ℤ` is distinct from the
identity coefficient-semifield homomorphism. -/
theorem doubleCoefficientSemifieldHom_ne_id :
    doubleCoefficientSemifieldHom ≠ TauCeti.CoefficientSemifieldHom.id (MaxTropical ℤ) := by
  intro h
  have h1 := congrArg (fun f ↦ untrop (f (trop (1 : ℤ)))) h
  rw [TauCeti.CoefficientSemifieldHom.id_apply] at h1
  simp at h1

/-- Non-vacuity witness: `doubleCoefficientSemifieldHom` on `MaxTropical ℤ` is nontrivial (not the
constant `1` map). -/
theorem doubleCoefficientSemifieldHom_ne_one :
    ∃ x : MaxTropical ℤ, doubleCoefficientSemifieldHom x ≠ 1 :=
  ⟨trop 1, fun h ↦ by
    have h' := congrArg untrop h
    simp at h'⟩

/-- Non-tautology witness on the nontrivial group `MaxTropical ℤ`: multiplicative inversion
`trop n ↦ trop (-n)` is a group endomorphism `MaxTropical ℤ →* MaxTropical ℤ` that does **not**
preserve max-tropical addition (`-(max 0 1) = -1 ≠ 0 = max 0 (-1)`). -/
theorem exists_mulHom_not_map_add_int :
    ∃ f : MaxTropical ℤ →* MaxTropical ℤ, ¬ ∀ x y : MaxTropical ℤ, f (x + y) = f x + f y := by
  refine ⟨invMonoidHom, fun h ↦ ?_⟩
  have h01 := congrArg untrop (h (trop 0) (trop 1))
  revert h01
  decide

end MaxTropical

namespace MinTropical

/-- Non-vacuity witness on the nontrivial idempotent semiring `MinTropical (WithTop ℤ)`: tropical
addition selects `min 2 5 = 2` and tropical multiplication computes `2 + 5 = 7`. -/
theorem exists_idempotentSemiring_withTop_int_witness :
    ∃ a b : MinTropical (WithTop ℤ),
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
        a + b = trop ((2 : ℤ) : WithTop ℤ) ∧
        a * b = trop ((7 : ℤ) : WithTop ℤ) := by
  refine ⟨trop ((2 : ℤ) : WithTop ℤ), trop ((5 : ℤ) : WithTop ℤ),
    trop_coe_ne_zero 2, trop_coe_ne_zero 5, ?_, ?_, ?_⟩
  · intro h
    have h' : (2 : ℤ) = 5 := WithTop.coe_inj.mp (trop_injective h)
    omega
  · apply untrop_injective
    change min ((2 : ℤ) : WithTop ℤ) ((5 : ℤ) : WithTop ℤ) = ((2 : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_min]
    decide
  · apply untrop_injective
    change ((2 : ℤ) : WithTop ℤ) + ((5 : ℤ) : WithTop ℤ) = ((7 : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_add]
    decide

end MinTropical

end ExtendedTropicalSemirings
