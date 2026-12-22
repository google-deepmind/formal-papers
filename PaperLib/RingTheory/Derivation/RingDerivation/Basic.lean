module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-!
# Derivations of Arbitrary Rings

This module develops foundational infrastructure for additive derivations, inner derivations,
opposite-ring duality, and commuting and centralizing maps on possibly non-unital, possibly
non-associative rings and semirings:

1. **Additive ring derivations and Lie structure** (`RingDerivation`): additive endomorphisms
   satisfying $d(xy) = d(x)y + xd(y)$ without storing $d(1) = 0$; `AddCommMonoid` over
   `[NonUnitalNonAssocSemiring R]`; `AddCommGroup` and commutator `LieRing` structures over
   `[NonUnitalNonAssocRing R]` under $\lbrack d_1, d_2 \rbrack(x) = d_1(d_2(x)) - d_2(d_1(x))$.
2. **Constants, power and unit-inverse laws, inner derivations, and center invariance**: unital and
   cast vanishing over `[NonAssocRing R]`; self-product, power, and two-sided unit-inverse Leibniz
   formulas (`leibniz_mul_self`, `leibniz_sq`, `leibniz_pow`, `leibniz_pow_of_commute`,
   `map_units_inv`); commutator product identities (`Ring.lie_mul_right`, `Ring.lie_mul_left`),
   commutator Leibniz law `map_lie`, bundled adjoint homomorphism `innerHom` with kernel
   `Set.center R`, and Lie ideal identities `lie_inner` and `inner_lie_inner`; center invariance
   `apply_mem_center` over `[NonUnitalNonAssocSemiring R] [IsCancelAdd R]`; and opposite-ring
   equivalence `mulOppositeEquiv` with Lie-bracket compatibility `mulOppositeEquiv_lie`.
3. **Commuting, $T$-commuting, and centralizing maps**: `Ring.IsCommutingOn`,
   `Ring.IsIdealCommutingOn`, and `Ring.IsCentralizingOn` on subsets of possibly non-unital,
   possibly non-associative rings.

Direct-product and entrywise matrix constructions, differential two-sided ideals and quotient
descent, canonical module-derivation bridges, and concrete $M_2(\mathbb{Q})$ and $\mathbb{Q}[X]$
separations are developed in `PaperLib.RingTheory.Derivation.RingDerivation.Constructions`.

## Main declarations

- `RingDerivation`, `RingDerivation.leibniz`, `RingDerivation.leibniz_mul_self`,
  `RingDerivation.map_one`, `RingDerivation.leibniz_sq`, `RingDerivation.leibniz_pow`,
  `RingDerivation.leibniz_pow_of_commute`, `RingDerivation.map_units_inv`,
  `RingDerivation.commutator_apply`.
- `Ring.lie_mul_right`, `Ring.lie_mul_left`, `RingDerivation.map_lie`, `RingDerivation.inner`,
  `RingDerivation.innerHom`, `RingDerivation.inner_eq_zero_iff_mem_center`,
  `RingDerivation.mem_ker_innerHom`, `RingDerivation.coe_ker_innerHom`,
  `RingDerivation.lie_inner`, `RingDerivation.inner_lie_inner`,
  `RingDerivation.apply_mem_center`.
- `RingDerivation.mulOppositeEquiv`, `RingDerivation.mulOppositeEquiv_lie`.
- `Ring.IsCommutingOn`, `Ring.IsIdealCommutingOn`, `Ring.isIdealCommutingOn_bot_iff`,
  `Ring.isIdealCommutingOn_op_iff`, `Ring.IsCentralizingOn`,
  `Ring.IsCommutingOn.isCentralizingOn`.

## References

* Gurninder Singh Sandhu, Nadeem Ur Rehman, *On derivations and semiprime ideal of rings*,
  arXiv:2502.17965 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Definition and core API of `RingDerivation` -/

/-- An additive endomorphism $d : R \to R$ of a possibly non-unital, possibly non-associative
semiring satisfying the Leibniz rule $d(xy) = d(x)y + xd(y)$. No unitality condition $d(1) = 0$
is stored in the structure so that `RingDerivation R` applies uniformly to non-unital and unital
rings. -/
structure RingDerivation (R : Type*) [NonUnitalNonAssocSemiring R] extends R →+ R where
  /-- The Leibniz rule $d(xy) = d(x)y + xd(y)$ on products in $R$. -/
  map_mul' (x y : R) :
    toAddMonoidHom (x * y) = toAddMonoidHom x * y + x * toAddMonoidHom y

/-- The underlying additive endomorphism $R \to+ R$ of a `RingDerivation`. -/
add_decl_doc RingDerivation.toAddMonoidHom

namespace RingDerivation

section NonUnitalNonAssocSemiring
variable {R : Type*} [NonUnitalNonAssocSemiring R]

/-- Coerce a ring derivation to its underlying function $R \to R$. -/
instance instFunLike : FunLike (RingDerivation R) R R where
  coe d := d.toAddMonoidHom
  coe_injective d₁ d₂ h := by cases d₁; cases d₂; congr; exact DFunLike.coe_injective h

/-- Every ring derivation is an additive monoid endomorphism of $R$. -/
instance instAddMonoidHomClass : AddMonoidHomClass (RingDerivation R) R R where
  map_add d := d.toAddMonoidHom.map_add
  map_zero d := d.toAddMonoidHom.map_zero

attribute [coe] toAddMonoidHom

/-- Coerce a ring derivation to its underlying additive endomorphism $R \to+ R$. -/
instance instCoeToAddMonoidHom : Coe (RingDerivation R) (R →+ R) := ⟨toAddMonoidHom⟩

@[simp, norm_cast] theorem coe_toAddMonoidHom (d : RingDerivation R) : ⇑(d : R →+ R) = d := rfl

@[simp]
theorem coe_mk (f : R →+ R) (hf : ∀ x y, f (x * y) = f x * y + x * f y) : ⇑(mk f hf) = f := rfl

/-- Applying `RingDerivation.mk f hf` to `x` evaluates `f x`. -/
theorem mk_apply (f : R →+ R) (hf : ∀ x y, f (x * y) = f x * y + x * f y) (x : R) :
    mk f hf x = f x := rfl

/-- Two ring derivations are equal if and only if they agree on every element of $R$. -/
@[ext]
theorem ext {d₁ d₂ : RingDerivation R} (h : ∀ x, d₁ x = d₂ x) : d₁ = d₂ := DFunLike.ext d₁ d₂ h

/-- Pointwise congruence for equal ring derivations. -/
theorem congr_fun {d₁ d₂ : RingDerivation R} (h : d₁ = d₂) (x : R) : d₁ x = d₂ x :=
  DFunLike.congr_fun h x

/-- The Leibniz rule $d(xy) = d(x)y + xd(y)$ for a ring derivation. -/
@[simp, grind =]
theorem leibniz (d : RingDerivation R) (x y : R) : d (x * y) = d x * y + x * d y := d.map_mul' x y

/-- Leibniz rule for self-products $d(x \cdot x) = d(x)x + xd(x)$ in a possibly non-unital,
possibly non-associative semiring. -/
theorem leibniz_mul_self (d : RingDerivation R) (x : R) :
    d (x * x) = d x * x + x * d x :=
  d.leibniz x x

/-- The zero ring derivation $x \mapsto 0$. -/
instance instZero : Zero (RingDerivation R) where
  zero := { toAddMonoidHom := 0, map_mul' := fun _ _ ↦ by simp }

/-- `RingDerivation R` is inhabited by the zero derivation. -/
instance instInhabited : Inhabited (RingDerivation R) := ⟨0⟩

@[simp, grind =] theorem zero_apply (x : R) : (0 : RingDerivation R) x = 0 := rfl

/-- Pointwise sum $(d_1 + d_2)(x) = d_1(x) + d_2(x)$ of two ring derivations. -/
instance instAdd : Add (RingDerivation R) where
  add d₁ d₂ :=
    { toAddMonoidHom := (d₁ : R →+ R) + (d₂ : R →+ R)
      map_mul' := fun x y ↦ by
        simp only [AddMonoidHom.add_apply, coe_toAddMonoidHom, leibniz, add_mul, mul_add]
        exact add_add_add_comm (d₁ x * y) (x * d₁ y) (d₂ x * y) (x * d₂ y) }

@[simp, grind =]
theorem add_apply (d₁ d₂ : RingDerivation R) (x : R) : (d₁ + d₂) x = d₁ x + d₂ x := rfl

/-- Pointwise natural-number scalar multiple $(n \bullet d)(x) = n \bullet d(x)$. -/
instance instSMulNat : SMul ℕ (RingDerivation R) where
  smul n d :=
    { toAddMonoidHom := n • (d : R →+ R)
      map_mul' := fun x y ↦ by
        simp only [AddMonoidHom.nsmul_apply, coe_toAddMonoidHom, leibniz, nsmul_add,
          smul_mul_assoc, mul_smul_comm] }

@[simp, grind =]
theorem nsmul_apply (n : ℕ) (d : RingDerivation R) (x : R) : (n • d) x = n • d x := rfl

/-- Ring derivations on a possibly non-unital, possibly non-associative semiring form an additive
commutative monoid under pointwise operations. -/
instance instAddCommMonoid : AddCommMonoid (RingDerivation R) :=
  DFunLike.coe_injective.addCommMonoid _ rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

end NonUnitalNonAssocSemiring

/-! ### Pointwise additive group and commutator Lie ring structures -/

section NonUnitalNonAssocRing
variable {R : Type*} [NonUnitalNonAssocRing R]

/-- Pointwise negation $(-d)(x) = -d(x)$ of a ring derivation. -/
instance instNeg : Neg (RingDerivation R) where
  neg d :=
    { toAddMonoidHom := -(d : R →+ R)
      map_mul' := fun x y ↦ by
        simp only [AddMonoidHom.neg_apply, coe_toAddMonoidHom, leibniz, neg_add_rev, neg_mul,
          mul_neg]
        exact add_comm (-(x * d y)) (-(d x * y)) }

@[simp, grind =] theorem neg_apply (d : RingDerivation R) (x : R) : (-d) x = -d x := rfl

/-- Pointwise difference $(d_1 - d_2)(x) = d_1(x) - d_2(x)$ of two ring derivations. -/
instance instSub : Sub (RingDerivation R) where
  sub d₁ d₂ :=
    { toAddMonoidHom := (d₁ : R →+ R) - (d₂ : R →+ R)
      map_mul' := fun x y ↦ by
        simp only [AddMonoidHom.sub_apply, coe_toAddMonoidHom, leibniz, sub_mul, mul_sub]; abel }

@[simp, grind =]
theorem sub_apply (d₁ d₂ : RingDerivation R) (x : R) : (d₁ - d₂) x = d₁ x - d₂ x := rfl

/-- Pointwise integer scalar multiple $(z \bullet d)(x) = z \bullet d(x)$ of a ring derivation. -/
instance instSMulInt : SMul ℤ (RingDerivation R) where
  smul z d :=
    { toAddMonoidHom := z • (d : R →+ R)
      map_mul' := fun x y ↦ by
        simp only [AddMonoidHom.zsmul_apply, coe_toAddMonoidHom, leibniz, zsmul_add,
          smul_mul_assoc, mul_smul_comm] }

@[simp, grind =]
theorem zsmul_apply (z : ℤ) (d : RingDerivation R) (x : R) : (z • d) x = z • d x := rfl

/-- Ring derivations on a possibly non-unital, possibly non-associative ring form an additive
abelian group under pointwise operations. -/
instance instAddCommGroup : AddCommGroup (RingDerivation R) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The commutator $\lbrack d_1, d_2 \rbrack(x) = d_1(d_2(x)) - d_2(d_1(x))$ of two derivations
of a possibly non-unital, possibly non-associative ring is again a ring derivation. -/
instance instBracket : Bracket (RingDerivation R) (RingDerivation R) where
  bracket d₁ d₂ :=
    { toAddMonoidHom := (d₁ : R →+ R).comp (d₂ : R →+ R) - (d₂ : R →+ R).comp (d₁ : R →+ R)
      map_mul' := fun x y ↦ by
        simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, coe_toAddMonoidHom, leibniz,
          map_add, sub_mul, mul_sub]; abel }

@[simp, grind =]
theorem commutator_apply (d₁ d₂ : RingDerivation R) (x : R) :
    ⁅d₁, d₂⁆ x = d₁ (d₂ x) - d₂ (d₁ x) := rfl

/-- Derivations of a possibly non-unital, possibly non-associative ring form a `LieRing` under the
commutator bracket. -/
instance instLieRing : LieRing (RingDerivation R) where
  add_lie d₁ d₂ d₃ := by ext x; simp only [commutator_apply, add_apply, map_add]; abel
  lie_add d₁ d₂ d₃ := by ext x; simp only [commutator_apply, add_apply, map_add]; abel
  lie_self d := by ext x; simp only [commutator_apply, sub_self, zero_apply]
  leibniz_lie d₁ d₂ d₃ := by ext x; simp only [commutator_apply, add_apply, map_sub]; abel

end NonUnitalNonAssocRing

/-! ### Vanishing on units and casts, power formulas, and unit inverses -/

section NonAssocRing
variable {R : Type*} [NonAssocRing R]

/-- Every derivation of a unital (possibly non-associative) ring vanishes at $1$. -/
@[simp, grind =]
theorem map_one (d : RingDerivation R) : d 1 = 0 := by
  have h := congrArg (· - d 1) (d.leibniz 1 1); simpa using h.symm

/-- Every derivation of a unital (possibly non-associative) ring vanishes on natural casts. -/
@[simp, grind =]
theorem map_natCast (d : RingDerivation R) (n : ℕ) : d n = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, ih, d.map_one, add_zero]

/-- Every derivation of a unital (possibly non-associative) ring vanishes on integer casts. -/
@[simp, grind =]
theorem map_intCast (d : RingDerivation R) (z : ℤ) : d z = 0 := by
  cases z with
  | ofNat n => simp
  | negSucc n => rw [Int.cast_negSucc, map_neg, d.map_natCast, neg_zero]

/-- Every derivation of a unital (possibly non-associative) ring vanishes on `ofNat(n)`
for $n \ge 2$. -/
@[simp]
theorem map_ofNat (d : RingDerivation R) (n : ℕ) [n.AtLeastTwo] : d ofNat(n) = 0 := by
  rw [← Nat.cast_ofNat, d.map_natCast]

end NonAssocRing

section Semiring
variable {R : Type*} [Semiring R]

/-- Leibniz rule for squares in a unital semiring: $d(x^2) = d(x)x + xd(x)$. -/
theorem leibniz_sq (d : RingDerivation R) (x : R) : d (x ^ 2) = d x * x + x * d x := by
  rw [sq, d.leibniz]

end Semiring

section Ring
variable {R : Type*} [Ring R]

/-- Noncommutative Leibniz power formula in a unital associative ring:
$d(x^n) = \sum_{i=0}^{n-1} x^i d(x) x^{n - 1 - i}$ for every $n \in \mathbb{N}$. -/
theorem leibniz_pow (d : RingDerivation R) (x : R) (n : ℕ) :
    d (x ^ n) = ∑ i ∈ Finset.range n, x ^ i * d x * x ^ (n - 1 - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, d.leibniz, ih, Finset.sum_mul, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < n := Finset.mem_range.mp hi
    have hsub : n - 1 - i + 1 = n - i := by omega
    rw [mul_assoc (x ^ i * d x), ← pow_succ, hsub]

/-- When $d(x)$ commutes with $x$ in a unital associative ring, $d(x^n) = n \bullet (x^{n-1} d(x))$
for all $n \in \mathbb{N}$. -/
theorem leibniz_pow_of_commute (d : RingDerivation R) {x : R} (h : Commute (d x) x) (n : ℕ) :
    d (x ^ n) = n • (x ^ (n - 1) * d x) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [d.leibniz_pow, Nat.add_sub_cancel]
    have hterm : ∀ i ∈ Finset.range (m + 1), x ^ i * d x * x ^ (m - i) = x ^ m * d x := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_assoc, (h.pow_right (m - i)).eq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le him]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]

/-- Derivative of the inverse of a two-sided unit $u \in R^\times$ in an associative unital ring:
$d(u^{-1}) = -u^{-1} d(u) u^{-1}$. -/
theorem map_units_inv (d : RingDerivation R) (u : Rˣ) :
    d (↑u⁻¹ : R) = -(↑u⁻¹ : R) * d u * (↑u⁻¹ : R) :=
  calc d (↑u⁻¹ : R)
    _ = (↑u⁻¹ : R) * (u * d (↑u⁻¹ : R)) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (↑u⁻¹ : R) * (d (u * (↑u⁻¹ : R)) - d u * (↑u⁻¹ : R)) := by
      rw [d.leibniz, add_sub_cancel_left]
    _ = -(↑u⁻¹ : R) * d u * (↑u⁻¹ : R) := by
      rw [Units.mul_inv, d.map_one, zero_sub, mul_neg, ← mul_assoc, ← neg_mul, ← neg_mul]

end Ring

end RingDerivation

/-! ### Commutator product rules and inner derivations -/

namespace Ring

section NonUnitalRing
variable {R : Type*} [NonUnitalRing R]

/-- Right-product Leibniz rule for the associative ring commutator:
$\lbrack x, y z \rbrack = \lbrack x, y \rbrack z + y \lbrack x, z \rbrack$. -/
theorem lie_mul_right (x y z : R) : ⁅x, y * z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]; abel

/-- Left-product Leibniz rule for the associative ring commutator:
$\lbrack x y, z \rbrack = x \lbrack y, z \rbrack + \lbrack x, z \rbrack y$. -/
theorem lie_mul_left (x y z : R) : ⁅x * y, z⁆ = x * ⁅y, z⁆ + ⁅x, z⁆ * y := by
  simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]; abel

end NonUnitalRing

end Ring

namespace RingDerivation

section NonUnitalRing
variable {R : Type*} [NonUnitalRing R]

/-- Every derivation of a possibly non-unital associative ring acts as a derivation on the ring
commutator: $d(\lbrack x, y \rbrack) = \lbrack d(x), y \rbrack + \lbrack x, d(y) \rbrack$. -/
@[simp, grind =]
theorem map_lie (d : RingDerivation R) (x y : R) : d ⁅x, y⁆ = ⁅d x, y⁆ + ⁅x, d y⁆ := by
  simp only [Ring.lie_def, map_sub, d.leibniz]; abel

/-- The inner derivation $x \mapsto \lbrack x, a \rbrack = xa - ax$ determined by $a \in R$. -/
def inner (a : R) : RingDerivation R where
  toAddMonoidHom :=
    { toFun := fun x ↦ ⁅x, a⁆
      map_zero' := by simp [Ring.lie_def]
      map_add' := fun x y ↦ by simp only [Ring.lie_def, add_mul, mul_add]; abel }
  map_mul' x y := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Ring.lie_mul_left, add_comm]

/-- Definitional formula for `RingDerivation.inner` as $x \mapsto xa - ax$. -/
theorem inner_def (a x : R) : inner a x = x * a - a * x := rfl

@[simp, grind =] theorem inner_apply (a x : R) : inner a x = ⁅x, a⁆ := rfl

/-- The inner derivation associated to $0$ is the zero derivation. -/
@[simp, grind =] theorem inner_zero : inner (0 : R) = 0 := by ext x; simp [Ring.lie_def]

/-- `RingDerivation.inner` preserves addition. -/
@[simp, grind =] theorem inner_add (a b : R) : inner (a + b) = inner a + inner b := by
  ext x; simp only [inner_apply, add_apply, Ring.lie_def, mul_add, add_mul]; abel

/-- `RingDerivation.inner` commutes with negation. -/
@[simp, grind =] theorem inner_neg (a : R) : inner (-a) = -inner a := by
  ext x; simp only [inner_apply, neg_apply, Ring.lie_def, mul_neg, neg_mul]; abel

/-- An inner derivation $\mathrm{inner}(a)$ vanishes iff $a \in \mathrm{Set.center}\;R$. -/
@[simp, grind =] theorem inner_eq_zero_iff_mem_center {a : R} : inner a = 0 ↔ a ∈ Set.center R := by
  rw [RingDerivation.ext_iff, Semigroup.mem_center_iff]
  refine ⟨fun h x ↦ sub_eq_zero.mp (by simpa [Ring.lie_def] using h x), fun h x ↦ ?_⟩
  simp [Ring.lie_def, h x]

/-- Bundled additive homomorphism $a \mapsto \mathrm{inner}(a)$ from $R$ into
`RingDerivation R`. -/
def innerHom : R →+ RingDerivation R where
  toFun := inner
  map_zero' := inner_zero
  map_add' := inner_add

@[simp, grind =] theorem innerHom_apply (a : R) : innerHom a = inner a := rfl

/-- Membership characterization of the kernel of `RingDerivation.innerHom` as `Set.center R`. -/
theorem mem_ker_innerHom {a : R} : a ∈ (innerHom (R := R)).ker ↔ a ∈ Set.center R := by
  rw [AddMonoidHom.mem_ker, innerHom_apply, inner_eq_zero_iff_mem_center]

/-- The underlying set of the kernel of `RingDerivation.innerHom` equals `Set.center R`. -/
@[simp, grind =]
theorem coe_ker_innerHom : ((innerHom (R := R)).ker : Set R) = Set.center R :=
  Set.ext fun _ ↦ mem_ker_innerHom

/-- Lie ideal property of inner derivations: $\lbrack d, \mathrm{inner}(a) \rbrack =
\mathrm{inner}(d(a))$ for every derivation $d$ and $a \in R$. -/
@[simp, grind =]
theorem lie_inner (d : RingDerivation R) (a : R) : ⁅d, inner a⁆ = inner (d a) := by
  ext x
  rw [commutator_apply, inner_apply, map_lie, inner_apply, inner_apply, add_sub_cancel_left]

/-- Commutator bracket of two inner derivations:
$\lbrack \mathrm{inner}(a), \mathrm{inner}(b) \rbrack = \mathrm{inner}(\lbrack b, a \rbrack)$. -/
@[grind =]
theorem inner_lie_inner (a b : R) : ⁅inner a, inner b⁆ = inner ⁅b, a⁆ := by
  rw [lie_inner, inner_apply]

end NonUnitalRing

/-! ### Center invariance -/

section Center
variable {R : Type*} [NonUnitalNonAssocSemiring R] [IsCancelAdd R]

/-- Every derivation of an additively cancellative possibly non-unital, possibly non-associative
semiring (in particular, of any possibly non-unital, possibly non-associative ring) maps the
multiplicative center `Set.center R` into itself. -/
theorem apply_mem_center (d : RingDerivation R) {z : R} (hz : z ∈ Set.center R) :
    d z ∈ Set.center R := by
  rw [Set.mem_center_iff] at hz ⊢
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [commute_iff_eq]
    have hxz := congrArg d (hz.comm x).eq
    rw [d.leibniz, d.leibniz, (hz.comm (d x)).eq, add_comm (d z * x) (d x * z)] at hxz
    exact add_left_cancel hxz
  · have hxyz := congrArg d (hz.left_assoc x y)
    simp only [d.leibniz, mul_add, add_mul, hz.left_assoc (d x) y, hz.left_assoc x (d y),
      add_assoc ((d z * x) * y)] at hxyz
    exact add_right_cancel hxyz
  · have hxyz := congrArg d (hz.right_assoc x y)
    simp only [d.leibniz, add_mul, mul_add, hz.right_assoc (d x) y, hz.right_assoc x (d y),
      ← add_assoc] at hxyz
    exact add_left_cancel hxyz

end Center

/-! ### Opposite-ring equivalence -/

section OppositeSemiring
variable {R : Type*} [NonUnitalNonAssocSemiring R]

/-- Additive equivalence between derivations of $R$ and derivations of its opposite semiring
$R^{\mathrm{mop}}$, sending $d$ to $\mathrm{op}(x) \mapsto \mathrm{op}(d(x))$. -/
def mulOppositeEquiv : RingDerivation R ≃+ RingDerivation Rᵐᵒᵖ where
  toFun d :=
    { toAddMonoidHom :=
        { toFun := fun y ↦ MulOpposite.op (d y.unop), map_zero' := by simp
          map_add' := fun x y ↦ by simp }
      map_mul' := fun x y ↦ by
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, MulOpposite.unop_mul, d.leibniz,
          MulOpposite.op_add, MulOpposite.op_mul, MulOpposite.op_unop]
        exact add_comm (x * MulOpposite.op (d y.unop)) (MulOpposite.op (d x.unop) * y) }
  invFun d :=
    { toAddMonoidHom :=
        { toFun := fun x ↦ (d (MulOpposite.op x)).unop, map_zero' := by simp
          map_add' := fun x y ↦ by simp }
      map_mul' := fun x y ↦ by
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have h := congrArg MulOpposite.unop (d.leibniz (MulOpposite.op y) (MulOpposite.op x))
        rw [← MulOpposite.op_mul, MulOpposite.unop_add, MulOpposite.unop_mul,
          MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op] at h
        exact h.trans (add_comm _ _) }
  left_inv d := by ext x; rfl
  right_inv d := by ext x; rfl
  map_add' d₁ d₂ := by ext x; simp

@[simp, grind =]
theorem mulOppositeEquiv_apply (d : RingDerivation R) (y : Rᵐᵒᵖ) :
    mulOppositeEquiv d y = MulOpposite.op (d y.unop) := rfl

@[simp, grind =]
theorem mulOppositeEquiv_symm_apply (d : RingDerivation Rᵐᵒᵖ) (x : R) :
    mulOppositeEquiv.symm d x = (d (MulOpposite.op x)).unop := rfl

end OppositeSemiring

section OppositeRing
variable {R : Type*} [NonUnitalNonAssocRing R]

/-- `RingDerivation.mulOppositeEquiv` preserves the commutator Lie bracket of derivations. -/
@[simp, grind =]
theorem mulOppositeEquiv_lie (d₁ d₂ : RingDerivation R) :
    mulOppositeEquiv ⁅d₁, d₂⁆ = ⁅mulOppositeEquiv d₁, mulOppositeEquiv d₂⁆ := by
  ext y
  simp only [mulOppositeEquiv_apply, commutator_apply, MulOpposite.op_sub, MulOpposite.unop_op]

end OppositeRing

end RingDerivation

/-! ### Commuting, $T$-commuting, and centralizing maps on subsets -/

namespace Ring

section NonUnitalNonAssocRing
variable {R : Type*} [NonUnitalNonAssocRing R]

/-- A map $f : R \to R$ on a possibly non-unital, possibly non-associative ring is commuting on
$K \subseteq R$ if $\lbrack f(x), x \rbrack = 0$ for all $x \in K$. -/
def IsCommutingOn (f : R → R) (K : Set R) : Prop := ∀ x ∈ K, ⁅f x, x⁆ = 0

/-- Definitional unfolding of `Ring.IsCommutingOn`. -/
theorem isCommutingOn_def (f : R → R) (K : Set R) : IsCommutingOn f K = ∀ x ∈ K, ⁅f x, x⁆ = 0 := rfl

@[simp low, grind =]
theorem isCommutingOn_iff {f : R → R} {K : Set R} : IsCommutingOn f K ↔ ∀ x ∈ K, ⁅f x, x⁆ = 0 :=
  Iff.rfl

/-- Subset anti-monotonicity of `Ring.IsCommutingOn`. -/
theorem IsCommutingOn.mono {f : R → R} {K₁ K₂ : Set R} (h : IsCommutingOn f K₂) (hK : K₁ ⊆ K₂) :
    IsCommutingOn f K₁ := fun x hx ↦ h x (hK hx)

/-- Every map $f : R \to R$ is vacuously commuting on the empty set. -/
@[simp] theorem isCommutingOn_empty (f : R → R) : IsCommutingOn f (∅ : Set R) :=
  fun _ hx ↦ False.elim hx

/-- The zero map $0 : R \to R$ is commuting on every subset $K \subseteq R$. -/
@[simp] theorem isCommutingOn_zero (K : Set R) : IsCommutingOn (0 : R → R) K := by
  intro x _; simp [Ring.lie_def]

/-- A map $f : R \to R$ on a possibly non-unital, possibly non-associative ring is $T$-commuting on
$K \subseteq R$ for a two-sided ideal $T$ of $R$ if $\lbrack f(x), x \rbrack \in T$ for all
$x \in K$. -/
def IsIdealCommutingOn (f : R → R) (T : TwoSidedIdeal R) (K : Set R) : Prop :=
  ∀ x ∈ K, ⁅f x, x⁆ ∈ T

/-- Definitional unfolding of `Ring.IsIdealCommutingOn`. -/
theorem isIdealCommutingOn_def (f : R → R) (T : TwoSidedIdeal R) (K : Set R) :
    IsIdealCommutingOn f T K = ∀ x ∈ K, ⁅f x, x⁆ ∈ T := rfl

@[simp low, grind =]
theorem isIdealCommutingOn_iff {f : R → R} {T : TwoSidedIdeal R} {K : Set R} :
    IsIdealCommutingOn f T K ↔ ∀ x ∈ K, ⁅f x, x⁆ ∈ T := Iff.rfl

/-- `Ring.IsIdealCommutingOn` is monotone in the target ideal $T$ and anti-monotone in the subset
$K$. -/
theorem IsIdealCommutingOn.mono {f : R → R} {T₁ T₂ : TwoSidedIdeal R} {K₁ K₂ : Set R}
    (h : IsIdealCommutingOn f T₁ K₂) (hT : T₁ ≤ T₂) (hK : K₁ ⊆ K₂) :
    IsIdealCommutingOn f T₂ K₁ :=
  fun x hx ↦ hT (h x (hK hx))

/-- Every map $f : R \to R$ is vacuously $T$-commuting on the empty set. -/
@[simp] theorem isIdealCommutingOn_empty (f : R → R) (T : TwoSidedIdeal R) :
    IsIdealCommutingOn f T (∅ : Set R) :=
  fun _ hx ↦ False.elim hx

/-- Every map $f : R \to R$ is $\top$-commuting on any subset $K \subseteq R$. -/
@[simp] theorem isIdealCommutingOn_top (f : R → R) (K : Set R) :
    IsIdealCommutingOn f ⊤ K :=
  fun _ _ ↦ TwoSidedIdeal.mem_top R

/-- The zero map $0 : R \to R$ is $T$-commuting on every subset $K \subseteq R$. -/
@[simp] theorem isIdealCommutingOn_zero (T : TwoSidedIdeal R) (K : Set R) :
    IsIdealCommutingOn (0 : R → R) T K := by
  intro x _; rw [Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self]; exact T.zero_mem

/-- A map $f : R \to R$ is $\bot$-commuting on $K$ if and only if it is commuting on $K$. -/
@[simp] theorem isIdealCommutingOn_bot_iff {f : R → R} {K : Set R} :
    IsIdealCommutingOn f ⊥ K ↔ IsCommutingOn f K := by
  simp only [isIdealCommutingOn_iff, isCommutingOn_iff, TwoSidedIdeal.mem_bot]

/-- Passing to the opposite ring $R^{\mathrm{mop}}$ preserves and reflects
`Ring.IsIdealCommutingOn`. -/
@[simp] theorem isIdealCommutingOn_op_iff {f : R → R} {T : TwoSidedIdeal R} {K : Set R} :
    IsIdealCommutingOn (fun y : Rᵐᵒᵖ ↦ MulOpposite.op (f y.unop)) T.op
      (MulOpposite.unop ⁻¹' K) ↔ IsIdealCommutingOn f T K := by
  simp only [isIdealCommutingOn_iff, Set.mem_preimage, TwoSidedIdeal.mem_op_iff, Ring.lie_def,
    MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_op]
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · simpa only [neg_sub, MulOpposite.unop_op] using T.neg_mem (h (MulOpposite.op x) hx)
  · simpa only [neg_sub] using T.neg_mem (h y.unop hy)

/-- A map $f : R \to R$ on a possibly non-unital, possibly non-associative ring is centralizing on
$K \subseteq R$ if $\lbrack f(x), x \rbrack \in \mathrm{Set.center}\;R$ for all $x \in K$. -/
def IsCentralizingOn (f : R → R) (K : Set R) : Prop := ∀ x ∈ K, ⁅f x, x⁆ ∈ Set.center R

/-- Definitional unfolding of `Ring.IsCentralizingOn`. -/
theorem isCentralizingOn_def (f : R → R) (K : Set R) :
    IsCentralizingOn f K = ∀ x ∈ K, ⁅f x, x⁆ ∈ Set.center R := rfl

@[simp low, grind =]
theorem isCentralizingOn_iff {f : R → R} {K : Set R} :
    IsCentralizingOn f K ↔ ∀ x ∈ K, ⁅f x, x⁆ ∈ Set.center R := Iff.rfl

/-- Subset anti-monotonicity of `Ring.IsCentralizingOn`. -/
theorem IsCentralizingOn.mono {f : R → R} {K₁ K₂ : Set R} (h : IsCentralizingOn f K₂)
    (hK : K₁ ⊆ K₂) : IsCentralizingOn f K₁ := fun x hx ↦ h x (hK hx)

/-- Every map $f : R \to R$ is vacuously centralizing on the empty set. -/
@[simp] theorem isCentralizingOn_empty (f : R → R) : IsCentralizingOn f (∅ : Set R) :=
  fun _ hx ↦ False.elim hx

/-- Every map that is commuting on $K$ is centralizing on $K$. -/
theorem IsCommutingOn.isCentralizingOn {f : R → R} {K : Set R} (h : IsCommutingOn f K) :
    IsCentralizingOn f K := by
  intro x hx
  rw [h x hx, Set.mem_center_iff]
  exact ⟨fun _ ↦ by simp [Commute, SemiconjBy], fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- The zero map $0 : R \to R$ is centralizing on every subset $K \subseteq R$. -/
@[simp] theorem isCentralizingOn_zero (K : Set R) : IsCentralizingOn (0 : R → R) K :=
  (isCommutingOn_zero K).isCentralizingOn

end NonUnitalNonAssocRing

end Ring
