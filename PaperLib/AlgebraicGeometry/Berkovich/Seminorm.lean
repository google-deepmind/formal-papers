module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Berkovich Multiplicative Seminorms and Distinguished Coefficient Tuples

This module develops the algebraic and ultrametric theory of Berkovich multiplicative seminorms
`v : R → ℝ` on general unital rings `R` and commutative rings:

1. **Berkovich multiplicative seminorms**: the unbundled predicate `IsBerkovichSeminorm` and the
   bundled structure `BerkovichSeminorm R` extending Mathlib's `MulRingSeminorm R` with the
   ultrametric inequality `v (x + y) ≤ max (v x) (v y)`, `ℝ≥0`-valued evaluation
   `BerkovichSeminorm.toNNReal : R →*₀ ℝ≥0`, and the canonical equivalence
   `BerkovichSeminorm.equivNonarchMulRingSeminorm` with
   `{ v : MulRingSeminorm R // IsNonarchimedean v }`.
2. **Isosceles principle, unit balls, prime support, and pullback**: equality in the ultrametric
   inequality when values differ (`BerkovichSeminorm.map_add_eq_max_of_ne`,
   `BerkovichSeminorm.map_sub_eq_max_of_ne`), the closed unit ball subring
   `BerkovichSeminorm.closedUnitBall`, the proper open unit ball ideal
   `BerkovichSeminorm.openUnitBall`, the proper support ideal `BerkovichSeminorm.supp` (prime when
   `R` is commutative), and contravariant pullback `BerkovichSeminorm.comap` and
   `BerkovichSeminorm.comapEquiv` along ring homomorphisms and isomorphisms.
3. **Trivial Berkovich seminorm and concrete witnesses**: `BerkovichSeminorm.trivial D` on any
   nontrivial zero-divisor-free ring `D`, its support and unit balls, and concrete positive and
   negative witnesses on `ℤ` (including the archimedean `MulRingSeminorm ℤ` that fails
   `IsNonarchimedean`).
4. **Tuple Gauss norms and Weierstrass distinguished tuples**: the finite supremum Gauss norm
   `BerkovichSeminorm.gaussNorm` on coefficient tuples `Fin (N + 1) → R`, Weierstrass distinguished
   tuples `BerkovichSeminorm.IsWeierstrassDistinguished`, uniqueness of the distinguished degree,
   and concrete witnesses on `ℤ`.

## Main declarations

- `IsBerkovichSeminorm`, `isBerkovichSeminorm_iff`: predicate characterizing real-valued Berkovich
  multiplicative seminorms on a ring `R`.
- `BerkovichSeminorm`: bundled Berkovich multiplicative seminorms on `R`.
- `BerkovichSeminorm.ofMulRingSeminorm`, `BerkovichSeminorm.ofIsBerkovichSeminorm`,
  `BerkovichSeminorm.toNNReal`, `BerkovichSeminorm.equivNonarchMulRingSeminorm`: constructors,
  `ℝ≥0`-valued `MonoidWithZeroHom`, and equivalence with nonarchimedean `MulRingSeminorm`s.
- `BerkovichSeminorm.closedUnitBall`, `BerkovichSeminorm.openUnitBall`, `BerkovichSeminorm.supp`,
  `BerkovichSeminorm.isPrime_supp`: unit balls and prime support ideal.
- `BerkovichSeminorm.comap`, `BerkovichSeminorm.comapEquiv`: contravariant functoriality along ring
  homomorphisms and ring equivalences.
- `BerkovichSeminorm.trivial`, `BerkovichSeminorm.intArchimedeanMulRingSeminorm`: trivial Berkovich
  seminorm on zero-divisor-free nontrivial rings and archimedean counterexample on `ℤ`.
- `BerkovichSeminorm.gaussNorm`, `BerkovichSeminorm.IsWeierstrassDistinguished`,
  `BerkovichSeminorm.IsWeierstrassDistinguished.eq_of_isWeierstrassDistinguished`: tuple Gauss norm
  and Weierstrass distinguished tuples with degree uniqueness.
-/

@[expose] public section

open scoped NNReal

section Predicate

variable {R : Type*} [Ring R]

/-- A real-valued function `f : R → ℝ` on a unital ring `R` is a Berkovich multiplicative seminorm
if `f 0 = 0`, `f 1 = 1`, `f` is nonnegative and negation-invariant, `f` satisfies the ultrametric
inequality `f (x + y) ≤ max (f x) (f y)`, and `f` is multiplicative (`f (x * y) = f x * f y`). -/
def IsBerkovichSeminorm (f : R → ℝ) : Prop :=
  f 0 = 0 ∧ f 1 = 1 ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f (-x) = f x) ∧
    (∀ x y, f (x + y) ≤ max (f x) (f y)) ∧ (∀ x y, f (x * y) = f x * f y)

/-- Unfolding equivalence for `IsBerkovichSeminorm`. -/
@[grind =]
lemma isBerkovichSeminorm_iff {f : R → ℝ} :
    IsBerkovichSeminorm f ↔
      f 0 = 0 ∧ f 1 = 1 ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f (-x) = f x) ∧
        (∀ x y, f (x + y) ≤ max (f x) (f y)) ∧ (∀ x y, f (x * y) = f x * f y) :=
  Iff.rfl

end Predicate

/-- A Berkovich multiplicative seminorm on a unital ring `R` is a multiplicative ring seminorm
`v : MulRingSeminorm R` satisfying the ultrametric (strong triangle) inequality
`v (x + y) ≤ max (v x) (v y)` for all `x, y : R`. -/
structure BerkovichSeminorm (R : Type*) [Ring R] extends MulRingSeminorm R where
  /-- The ultrametric (strong triangle) inequality `v (x + y) ≤ max (v x) (v y)`. -/
  map_add_le_max' : ∀ x y : R, toFun (x + y) ≤ max (toFun x) (toFun y)

attribute [nolint docBlame] BerkovichSeminorm.toMulRingSeminorm

namespace BerkovichSeminorm

section Basic

variable {R : Type*} [Ring R]

/-- Coercion of a `BerkovichSeminorm R` to a function `R → ℝ`. -/
instance instFunLike : FunLike (BerkovichSeminorm R) R ℝ where
  coe v := v.toFun
  coe_injective v w h := by
    cases v
    cases w
    congr
    exact MulRingSeminorm.ext (congr_fun h)

/-- `BerkovichSeminorm R` is a class of multiplicative ring seminorms `R → ℝ`. -/
instance instMulRingSeminormClass : MulRingSeminormClass (BerkovichSeminorm R) R ℝ where
  map_zero v := v.map_zero'
  map_one v := v.map_one'
  map_add_le_add v := v.add_le'
  map_mul v := v.map_mul'
  map_neg_eq_map v := v.neg'

/-- `BerkovichSeminorm R` satisfies `NonarchimedeanHomClass`. -/
instance instNonarchimedeanHomClass : NonarchimedeanHomClass (BerkovichSeminorm R) R ℝ where
  map_add_le_max v := v.map_add_le_max'

/-- Two Berkovich multiplicative seminorms are equal if they agree on every element of `R`. -/
@[ext]
lemma ext {v w : BerkovichSeminorm R} (h : ∀ x, v x = w x) : v = w :=
  DFunLike.ext v w h

/-- Evaluating the underlying `MulRingSeminorm` of `v` at `x` agrees with `v x`. -/
@[simp, grind =]
lemma toMulRingSeminorm_apply (v : BerkovichSeminorm R) (x : R) :
    v.toMulRingSeminorm x = v x := rfl

/-- Coercing `v.toMulRingSeminorm` to a function `R → ℝ` agrees with coercing `v`. -/
@[simp]
lemma coe_toMulRingSeminorm (v : BerkovichSeminorm R) :
    (v.toMulRingSeminorm : R → ℝ) = v := rfl

/-- Every Berkovich multiplicative seminorm takes nonnegative values. -/
lemma apply_nonneg (v : BerkovichSeminorm R) (x : R) : 0 ≤ v x :=
  NonnegHomClass.apply_nonneg v x

/-- A Berkovich multiplicative seminorm is invariant under negation. -/
lemma map_neg (v : BerkovichSeminorm R) (x : R) : v (-x) = v x :=
  map_neg_eq_map v x

/-- A Berkovich multiplicative seminorm maps `-1` to `1`. -/
lemma map_neg_one (v : BerkovichSeminorm R) : v (-1) = 1 := by
  rw [map_neg_eq_map, map_one]

/-- A Berkovich multiplicative seminorm preserves natural-number powers. -/
lemma map_pow (v : BerkovichSeminorm R) (x : R) (n : ℕ) : v (x ^ n) = v x ^ n :=
  _root_.map_pow v x n

/-- A Berkovich multiplicative seminorm is symmetric under subtraction: `v (x - y) = v (y - x)`. -/
lemma map_sub_rev (v : BerkovichSeminorm R) (x y : R) : v (x - y) = v (y - x) :=
  _root_.map_sub_rev v x y

/-- Ultrametric (strong triangle) inequality for addition: `v (x + y) ≤ max (v x) (v y)`. -/
lemma map_add_le_max (v : BerkovichSeminorm R) (x y : R) :
    v (x + y) ≤ max (v x) (v y) :=
  v.map_add_le_max' x y

/-- Ultrametric inequality for subtraction: `v (x - y) ≤ max (v x) (v y)`. -/
lemma map_sub_le_max (v : BerkovichSeminorm R) (x y : R) :
    v (x - y) ≤ max (v x) (v y) := by
  simpa [sub_eq_add_neg, map_neg_eq_map] using v.map_add_le_max x (-y)

/-- The underlying function of a `BerkovichSeminorm` satisfies `IsNonarchimedean`. -/
lemma isNonarchimedean (v : BerkovichSeminorm R) : IsNonarchimedean v :=
  v.map_add_le_max'

/-- The underlying function of a `BerkovichSeminorm` satisfies `IsBerkovichSeminorm`. -/
lemma isBerkovichSeminorm (v : BerkovichSeminorm R) : IsBerkovichSeminorm v :=
  ⟨map_zero v, map_one v, v.apply_nonneg, v.map_neg, v.map_add_le_max, map_mul v⟩

/-- Constructs a `BerkovichSeminorm R` from a `MulRingSeminorm R` satisfying `IsNonarchimedean`. -/
def ofMulRingSeminorm (v : MulRingSeminorm R) (hna : IsNonarchimedean v) :
    BerkovichSeminorm R where
  toMulRingSeminorm := v
  map_add_le_max' := hna

/-- Evaluating `ofMulRingSeminorm v hna` at `x` yields `v x`. -/
@[simp, grind =]
lemma ofMulRingSeminorm_apply (v : MulRingSeminorm R) (hna : IsNonarchimedean v) (x : R) :
    ofMulRingSeminorm v hna x = v x := rfl

/-- The underlying `MulRingSeminorm` of `ofMulRingSeminorm v hna` is `v`. -/
@[simp]
lemma toMulRingSeminorm_ofMulRingSeminorm (v : MulRingSeminorm R) (hna : IsNonarchimedean v) :
    (ofMulRingSeminorm v hna).toMulRingSeminorm = v := rfl

/-- Constructs a `BerkovichSeminorm R` from a function `f : R → ℝ` satisfying
`IsBerkovichSeminorm f`. -/
def ofIsBerkovichSeminorm (f : R → ℝ) (hf : IsBerkovichSeminorm f) : BerkovichSeminorm R where
  toFun := f
  map_zero' := hf.1
  add_le' _ _ := IsNonarchimedean.add_le hf.2.2.1 hf.2.2.2.2.1
  neg' := hf.2.2.2.1
  map_one' := hf.2.1
  map_mul' := hf.2.2.2.2.2
  map_add_le_max' := hf.2.2.2.2.1

/-- Evaluating `ofIsBerkovichSeminorm f hf` at `x` yields `f x`. -/
@[simp, grind =]
lemma ofIsBerkovichSeminorm_apply (f : R → ℝ) (hf : IsBerkovichSeminorm f) (x : R) :
    ofIsBerkovichSeminorm f hf x = f x := rfl

/-- A subsingleton ring admits no Berkovich multiplicative seminorms because `v 0 = 0` and
`v 1 = 1` are incompatible when `0 = 1`. -/
instance instIsEmpty [Subsingleton R] : IsEmpty (BerkovichSeminorm R) :=
  ⟨fun v ↦ zero_ne_one ((map_zero v).symm.trans (by rw [Subsingleton.elim (0 : R) 1, map_one]))⟩

/-- Evaluates a Berkovich multiplicative seminorm as a `MonoidWithZeroHom` into `ℝ≥0`. -/
def toNNReal (v : BerkovichSeminorm R) : R →*₀ ℝ≥0 where
  toFun x := ⟨v x, v.apply_nonneg x⟩
  map_zero' := NNReal.eq (map_zero v)
  map_one' := NNReal.eq (map_one v)
  map_mul' x y := NNReal.eq (map_mul v x y)

/-- Coercing `v.toNNReal x` back to `ℝ` recovers `v x`. -/
@[simp, grind =]
lemma coe_toNNReal (v : BerkovichSeminorm R) (x : R) : (v.toNNReal x : ℝ) = v x := rfl

/-- Evaluating `v.toNNReal` at `0` yields `0`. -/
@[simp]
lemma toNNReal_zero (v : BerkovichSeminorm R) : v.toNNReal 0 = 0 := map_zero v.toNNReal

/-- Evaluating `v.toNNReal` at `1` yields `1`. -/
@[simp]
lemma toNNReal_one (v : BerkovichSeminorm R) : v.toNNReal 1 = 1 := map_one v.toNNReal

/-- `v.toNNReal` is invariant under negation: `v.toNNReal (-x) = v.toNNReal x`. -/
@[simp]
lemma toNNReal_neg (v : BerkovichSeminorm R) (x : R) : v.toNNReal (-x) = v.toNNReal x :=
  NNReal.eq (v.map_neg x)

/-- `v.toNNReal` is multiplicative: `v.toNNReal (x * y) = v.toNNReal x * v.toNNReal y`. -/
@[simp]
lemma toNNReal_mul (v : BerkovichSeminorm R) (x y : R) :
    v.toNNReal (x * y) = v.toNNReal x * v.toNNReal y :=
  map_mul v.toNNReal x y

/-- Ultrametric inequality for `BerkovichSeminorm.toNNReal`. -/
lemma toNNReal_add_le_max (v : BerkovichSeminorm R) (x y : R) :
    v.toNNReal (x + y) ≤ max (v.toNNReal x) (v.toNNReal y) := by
  rw [← NNReal.coe_le_coe, NNReal.coe_max]
  exact v.map_add_le_max x y

/-- Canonical equivalence between `BerkovichSeminorm R` and the subtype of Mathlib
`MulRingSeminorm R` satisfying `IsNonarchimedean`. -/
def equivNonarchMulRingSeminorm :
    BerkovichSeminorm R ≃ { v : MulRingSeminorm R // IsNonarchimedean v } where
  toFun v := ⟨v.toMulRingSeminorm, v.isNonarchimedean⟩
  invFun v := ofMulRingSeminorm v.val v.property
  left_inv v := by ext x; rfl
  right_inv v := by ext x; rfl

/-- Forward application formula for `BerkovichSeminorm.equivNonarchMulRingSeminorm`. -/
@[simp]
lemma equivNonarchMulRingSeminorm_apply (v : BerkovichSeminorm R) :
    equivNonarchMulRingSeminorm v = ⟨v.toMulRingSeminorm, v.isNonarchimedean⟩ := rfl

/-- Inverse application formula for `BerkovichSeminorm.equivNonarchMulRingSeminorm`. -/
@[simp]
lemma equivNonarchMulRingSeminorm_symm_apply
    (v : { v : MulRingSeminorm R // IsNonarchimedean v }) :
    equivNonarchMulRingSeminorm.symm v = ofMulRingSeminorm v.val v.property := rfl

/-- Nonarchimedean isosceles principle (right): if `v x < v y`, then `v (x + y) = v y`. -/
lemma map_add_eq_right_of_lt (v : BerkovichSeminorm R) {x y : R} (h : v x < v y) :
    v (x + y) = v y :=
  v.isNonarchimedean.add_eq_right_of_lt v.map_neg h

/-- Nonarchimedean isosceles principle (left): if `v y < v x`, then `v (x + y) = v x`. -/
lemma map_add_eq_left_of_lt (v : BerkovichSeminorm R) {x y : R} (h : v y < v x) :
    v (x + y) = v x :=
  v.isNonarchimedean.add_eq_left_of_lt v.map_neg h

/-- Nonarchimedean isosceles principle for addition: if `v x ≠ v y`, then
`v (x + y) = max (v x) (v y)`. -/
lemma map_add_eq_max_of_ne (v : BerkovichSeminorm R) {x y : R} (h : v x ≠ v y) :
    v (x + y) = max (v x) (v y) :=
  v.isNonarchimedean.add_eq_max_of_ne v.map_neg h

/-- Nonarchimedean isosceles principle for subtraction: if `v x ≠ v y`, then
`v (x - y) = max (v x) (v y)`. -/
lemma map_sub_eq_max_of_ne (v : BerkovichSeminorm R) {x y : R} (h : v x ≠ v y) :
    v (x - y) = max (v x) (v y) := by
  rw [sub_eq_add_neg, v.map_add_eq_max_of_ne (by simpa [v.map_neg] using h), v.map_neg]

/-- The closed unit ball `{x : R | v x ≤ 1}` of a Berkovich multiplicative seminorm `v`, bundled
as a subring of `R`. -/
def closedUnitBall (v : BerkovichSeminorm R) : Subring R where
  carrier := {x : R | v x ≤ 1}
  mul_mem' {x y} hx hy := by
    have hx1 : v x ≤ 1 := hx
    have hy1 : v y ≤ 1 := hy
    change v (x * y) ≤ 1
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hy1 (v.apply_nonneg x)).trans
      (by simpa only [mul_one] using hx1)
  one_mem' := by simp
  add_mem' {x y} hx hy := (v.map_add_le_max x y).trans (max_le hx hy)
  zero_mem' := by simp
  neg_mem' {x} hx := by simpa [map_neg_eq_map] using hx

/-- Membership criterion for `BerkovichSeminorm.closedUnitBall`:
`x ∈ v.closedUnitBall ↔ v x ≤ 1`. -/
@[simp, grind =]
lemma mem_closedUnitBall_iff {v : BerkovichSeminorm R} {x : R} :
    x ∈ v.closedUnitBall ↔ v x ≤ 1 := Iff.rfl

/-- Underlying set of the closed unit ball subring `v.closedUnitBall`. -/
@[simp]
lemma coe_closedUnitBall (v : BerkovichSeminorm R) :
    (v.closedUnitBall : Set R) = {x : R | v x ≤ 1} := rfl

/-- The open unit ball `{x : v.closedUnitBall | v x.1 < 1}` of a Berkovich multiplicative seminorm
`v`, bundled as a proper left ideal of `v.closedUnitBall` (also closed under right multiplication
by `BerkovichSeminorm.mul_mem_openUnitBall_right`). -/
def openUnitBall (v : BerkovichSeminorm R) : Ideal v.closedUnitBall where
  carrier := {x : v.closedUnitBall | v x.val < 1}
  add_mem' {x y} hx hy := (v.map_add_le_max x.val y.val).trans_lt (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' r {x} hx := by
    have hr1 : v r.val ≤ 1 := r.property
    have hx1 : v x.val < 1 := hx
    change v (r.val * x.val) < 1
    rw [map_mul]
    rcases (v.apply_nonneg r.val).eq_or_lt with hr0 | hrpos
    · simp [← hr0]
    · exact (mul_lt_mul_of_pos_left hx1 hrpos).trans_le (by simpa only [mul_one] using hr1)

/-- Membership criterion for `BerkovichSeminorm.openUnitBall`: `x ∈ v.openUnitBall ↔ v x.1 < 1`. -/
@[simp, grind =]
lemma mem_openUnitBall_iff {v : BerkovichSeminorm R} {x : v.closedUnitBall} :
    x ∈ v.openUnitBall ↔ v x.val < 1 := Iff.rfl

/-- The open unit ball `v.openUnitBall` is closed under right multiplication by elements of
`v.closedUnitBall`, making it a two-sided ideal of `v.closedUnitBall`. -/
lemma mul_mem_openUnitBall_right {v : BerkovichSeminorm R} {x : v.closedUnitBall}
    (hx : x ∈ v.openUnitBall) (r : v.closedUnitBall) :
    x * r ∈ v.openUnitBall := by
  rw [mem_openUnitBall_iff, Subring.coe_mul, map_mul]
  have hr1 : v r.val ≤ 1 := r.property
  have hx1 : v x.val < 1 := hx
  rcases (v.apply_nonneg r.val).eq_or_lt with hr0 | hrpos
  · simp [← hr0]
  · exact (mul_lt_mul_of_pos_right hx1 hrpos).trans_le (by simpa only [one_mul] using hr1)

/-- The multiplicative identity `1` does not belong to `v.openUnitBall`. -/
lemma one_notMem_openUnitBall (v : BerkovichSeminorm R) :
    (1 : v.closedUnitBall) ∉ v.openUnitBall := by simp

/-- The open unit ball `v.openUnitBall` is a proper ideal of `v.closedUnitBall`. -/
lemma openUnitBall_ne_top (v : BerkovichSeminorm R) :
    v.openUnitBall ≠ ⊤ :=
  (Ideal.ne_top_iff_one v.openUnitBall).mpr v.one_notMem_openUnitBall

/-- The support ideal `{x : R | v x = 0}` of a Berkovich multiplicative seminorm `v`. -/
def supp (v : BerkovichSeminorm R) : Ideal R where
  carrier := {x : R | v x = 0}
  add_mem' {x y} hx hy := by
    have hx0 : v x = 0 := hx
    have hy0 : v y = 0 := hy
    change v (x + y) = 0
    exact le_antisymm ((v.map_add_le_max x y).trans_eq (by simp [hx0, hy0])) (v.apply_nonneg _)
  zero_mem' := map_zero v
  smul_mem' r {x} hx := by
    have hx0 : v x = 0 := hx
    change v (r * x) = 0
    rw [map_mul, hx0, mul_zero]

/-- Membership criterion for `BerkovichSeminorm.supp`: `x ∈ v.supp ↔ v x = 0`. -/
@[simp, grind =]
lemma mem_supp_iff {v : BerkovichSeminorm R} {x : R} :
    x ∈ v.supp ↔ v x = 0 := Iff.rfl

/-- The support `v.supp` is closed under right multiplication by arbitrary ring elements, making it
a two-sided ideal of `R`. -/
lemma mul_mem_supp_right {v : BerkovichSeminorm R} {x : R} (hx : x ∈ v.supp) (r : R) :
    x * r ∈ v.supp := by
  rw [mem_supp_iff, map_mul, mem_supp_iff.mp hx, zero_mul]

/-- The multiplicative identity `1` does not belong to the support ideal `v.supp`. -/
lemma one_notMem_supp (v : BerkovichSeminorm R) : (1 : R) ∉ v.supp := by simp

/-- The support ideal `v.supp` is a proper ideal of `R`. -/
lemma supp_ne_top (v : BerkovichSeminorm R) : v.supp ≠ ⊤ :=
  (Ideal.ne_top_iff_one v.supp).mpr v.one_notMem_supp

end Basic

section CommRing

variable {R : Type*} [CommRing R]

/-- On a commutative ring `R`, the support ideal `v.supp` of any Berkovich multiplicative seminorm
`v` is a prime ideal. -/
instance isPrime_supp (v : BerkovichSeminorm R) : v.supp.IsPrime where
  ne_top' := v.supp_ne_top
  mem_or_mem' {x y} hxy := by
    rw [mem_supp_iff, map_mul, mul_eq_zero] at hxy
    exact hxy

end CommRing

section Pullback

variable {A B C : Type*} [Ring A] [Ring B] [Ring C]

/-- Contravariant functorial pullback `v.comap φ` of a Berkovich multiplicative seminorm `v` on `B`
along a ring homomorphism `φ : A →+* B`. -/
def comap (φ : A →+* B) (v : BerkovichSeminorm B) : BerkovichSeminorm A where
  toFun a := v (φ a)
  map_zero' := by rw [map_zero, map_zero]
  add_le' a₁ a₂ := by rw [map_add]; exact map_add_le_add v (φ a₁) (φ a₂)
  neg' a := by rw [RingHom.map_neg, v.map_neg]
  map_one' := by rw [map_one, map_one]
  map_mul' a₁ a₂ := by rw [map_mul, map_mul]
  map_add_le_max' a₁ a₂ := by rw [map_add]; exact v.map_add_le_max (φ a₁) (φ a₂)

/-- Function-level formula for `BerkovichSeminorm.comap`. -/
lemma comap_def (φ : A →+* B) (v : BerkovichSeminorm B) :
    (v.comap φ : A → ℝ) = v ∘ φ := rfl

/-- Evaluating the pullback `v.comap φ` at `a` yields `v (φ a)`. -/
@[simp, grind =]
lemma comap_apply (φ : A →+* B) (v : BerkovichSeminorm B) (a : A) :
    v.comap φ a = v (φ a) := rfl

/-- Pulling back a Berkovich multiplicative seminorm along `RingHom.id` is the identity. -/
@[simp]
lemma comap_id (v : BerkovichSeminorm A) : v.comap (RingHom.id A) = v := by ext a; rfl

/-- Pullback of Berkovich multiplicative seminorms is contravariantly functorial under composition
of ring homomorphisms. -/
lemma comap_comp (ψ : B →+* C) (φ : A →+* B) (v : BerkovichSeminorm C) :
    v.comap (ψ.comp φ) = (v.comap ψ).comap φ := by ext a; rfl

/-- The support ideal of a pulled-back Berkovich seminorm `v.comap φ` equals the ideal preimage
`v.supp.comap φ`. -/
@[simp]
lemma supp_comap (φ : A →+* B) (v : BerkovichSeminorm B) :
    (v.comap φ).supp = v.supp.comap φ := by ext a; rfl

/-- The underlying set of the closed unit ball of `v.comap φ` is the preimage under `φ` of the
closed unit ball of `v`. -/
lemma preimage_closedUnitBall_comap (φ : A →+* B) (v : BerkovichSeminorm B) :
    ((v.comap φ).closedUnitBall : Set A) = φ ⁻¹' (v.closedUnitBall : Set B) := rfl

/-- Contravariant equivalence between Berkovich multiplicative seminorms induced by a ring
equivalence `e : A ≃+* B`. -/
def comapEquiv (e : A ≃+* B) : BerkovichSeminorm B ≃ BerkovichSeminorm A where
  toFun := comap e.toRingHom
  invFun := comap e.symm.toRingHom
  left_inv v := by ext b; simp
  right_inv v := by ext a; simp

/-- Applying `BerkovichSeminorm.comapEquiv e` agrees with pulling back along `e.toRingHom`. -/
@[simp]
lemma comapEquiv_apply (e : A ≃+* B) (v : BerkovichSeminorm B) :
    comapEquiv e v = v.comap e.toRingHom := rfl

/-- Applying `(BerkovichSeminorm.comapEquiv e).symm` agrees with pulling back along
`e.symm.toRingHom`. -/
@[simp]
lemma comapEquiv_symm_apply (e : A ≃+* B) (v : BerkovichSeminorm A) :
    (comapEquiv e).symm v = v.comap e.symm.toRingHom := rfl

/-- `BerkovichSeminorm.comapEquiv` sends the identity ring equivalence to the identity
equivalence. -/
@[simp]
lemma comapEquiv_refl :
    comapEquiv (RingEquiv.refl A) = Equiv.refl (BerkovichSeminorm A) := by ext v a; rfl

/-- `BerkovichSeminorm.comapEquiv` reverses composition of ring equivalences. -/
lemma comapEquiv_trans (e₁ : A ≃+* B) (e₂ : B ≃+* C) :
    comapEquiv (e₁.trans e₂) = (comapEquiv e₂).trans (comapEquiv e₁) := by ext v a; rfl

end Pullback

section Trivial

/-- The trivial Berkovich multiplicative seminorm on a nontrivial ring `D` without zero divisors,
taking value `0` at `0` and `1` at every nonzero element. -/
noncomputable def trivial (D : Type*) [Ring D] [Nontrivial D] [NoZeroDivisors D] :
    BerkovichSeminorm D :=
  let _ : DecidableEq D := Classical.decEq D
  ofIsBerkovichSeminorm (fun x : D ↦ if x = 0 then 0 else 1) <| by
    refine ⟨by simp, by simp, fun x ↦ ?_, fun x ↦ by simp, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · by_cases hx : x = 0 <;> simp [hx]
    · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hxy : x + y = 0 <;> simp_all
    · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]

variable {D : Type*} [Ring D] [Nontrivial D] [NoZeroDivisors D]

/-- Explicit piecewise formula for `BerkovichSeminorm.trivial D` under any `[DecidableEq D]`
instance. -/
lemma trivial_def [DecidableEq D] (x : D) :
    trivial D x = if x = 0 then 0 else 1 := by
  change (let _ : DecidableEq D := Classical.decEq D; if x = 0 then (0 : ℝ) else 1) =
    if x = 0 then 0 else 1
  dsimp only
  split_ifs <;> rfl

/-- Evaluating `BerkovichSeminorm.trivial D` at `0` yields `0`. -/
@[simp]
lemma trivial_zero : trivial D 0 = 0 := map_zero (trivial D)

/-- Evaluating `BerkovichSeminorm.trivial D` at any nonzero element `x ≠ 0` yields `1`. -/
lemma trivial_of_ne_zero {x : D} (hx : x ≠ 0) : trivial D x = 1 := by
  classical
  rw [trivial_def, ite_eq_right_iff]
  exact fun h ↦ False.elim (hx h)

/-- The support ideal of `BerkovichSeminorm.trivial D` is the bottom ideal `⊥`. -/
@[simp]
lemma supp_trivial : (trivial D).supp = ⊥ := by
  classical
  ext x
  rw [mem_supp_iff, trivial_def, Ideal.mem_bot]
  split_ifs with hx <;> simp [hx]

/-- The closed unit ball of `BerkovichSeminorm.trivial D` is the entire ring `⊤`. -/
@[simp]
lemma closedUnitBall_trivial : (trivial D).closedUnitBall = ⊤ := by
  classical
  ext x
  simp only [mem_closedUnitBall_iff, Subring.mem_top, iff_true, trivial_def]
  split_ifs <;> norm_num

/-- The open unit ball of `BerkovichSeminorm.trivial D` is the bottom ideal `⊥`. -/
@[simp]
lemma openUnitBall_trivial : (trivial D).openUnitBall = ⊥ := by
  classical
  ext x
  rw [mem_openUnitBall_iff, trivial_def, Ideal.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
  split_ifs with hx <;> simp [hx]

end Trivial

section Witnesses

/-- Concrete positive witness on `ℤ`: the trivial Berkovich seminorm `trivial ℤ` satisfies
`IsBerkovichSeminorm`. -/
theorem isBerkovichSeminorm_trivial_int :
    IsBerkovichSeminorm (trivial ℤ : ℤ → ℝ) :=
  (trivial ℤ).isBerkovichSeminorm

/-- The archimedean absolute value `n ↦ |(n : ℝ)|` on `ℤ` bundled as a Mathlib
`MulRingSeminorm ℤ`. -/
def intArchimedeanMulRingSeminorm : MulRingSeminorm ℤ where
  toFun n := |(n : ℝ)|
  map_zero' := by simp
  add_le' m n := by push_cast; exact abs_add_le (m : ℝ) (n : ℝ)
  neg' n := by simp
  map_one' := by simp
  map_mul' m n := by push_cast; exact abs_mul (m : ℝ) (n : ℝ)

/-- Evaluating `intArchimedeanMulRingSeminorm` at `n : ℤ` yields `|(n : ℝ)|`. -/
@[simp, grind =]
lemma intArchimedeanMulRingSeminorm_apply (n : ℤ) :
    intArchimedeanMulRingSeminorm n = |(n : ℝ)| := rfl

/-- The archimedean `MulRingSeminorm ℤ` given by `n ↦ |(n : ℝ)|` is not nonarchimedean (`|1 + 1| =
2 > 1 = max |1| |1|`). -/
theorem not_isNonarchimedean_intArchimedeanMulRingSeminorm :
    ¬ IsNonarchimedean intArchimedeanMulRingSeminorm := by
  intro hna
  have h11 := hna 1 1
  norm_num [intArchimedeanMulRingSeminorm_apply] at h11

end Witnesses

end BerkovichSeminorm

section GlobalWitnesses

/-- Concrete negative witness on `ℤ`: the identically zero map `(0 : ℤ → ℝ)` fails `v 1 = 1` and
therefore does not satisfy `IsBerkovichSeminorm`. -/
theorem not_isBerkovichSeminorm_zero_int :
    ¬ IsBerkovichSeminorm (0 : ℤ → ℝ) := by
  rw [isBerkovichSeminorm_iff]
  norm_num

/-- Concrete negative witness on `ℤ`: the archimedean absolute value `fun n : ℤ ↦ |(n : ℝ)|` is a
multiplicative ring seminorm (`BerkovichSeminorm.intArchimedeanMulRingSeminorm`), yet fails the
ultrametric inequality and therefore does not satisfy `IsBerkovichSeminorm`. -/
theorem not_isBerkovichSeminorm_int_abs :
    ¬ IsBerkovichSeminorm (fun n : ℤ ↦ |(n : ℝ)|) := by
  intro hf
  exact BerkovichSeminorm.not_isNonarchimedean_intArchimedeanMulRingSeminorm hf.2.2.2.2.1

end GlobalWitnesses

namespace BerkovichSeminorm

section GaussNorm

variable {R : Type*} [Ring R]

/-- The polynomial tuple Gauss norm `v.gaussNorm c = max_{i : Fin (N + 1)} v (c i)` of a finite
coefficient tuple `c : Fin (N + 1) → R` with respect to a Berkovich multiplicative seminorm `v`. -/
def gaussNorm (v : BerkovichSeminorm R) {N : ℕ} (c : Fin (N + 1) → R) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v (c i))

/-- Explicit `Finset.sup'` formula for `BerkovichSeminorm.gaussNorm`. -/
lemma gaussNorm_def (v : BerkovichSeminorm R) {N : ℕ} (c : Fin (N + 1) → R) :
    v.gaussNorm c = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v (c i)) := rfl

/-- Every entry `v (c i)` is bounded above by the tuple Gauss norm `v.gaussNorm c`. -/
lemma le_gaussNorm (v : BerkovichSeminorm R) {N : ℕ} (c : Fin (N + 1) → R) (i : Fin (N + 1)) :
    v (c i) ≤ v.gaussNorm c :=
  Finset.le_sup' (fun j ↦ v (c j)) (Finset.mem_univ i)

/-- The tuple Gauss norm `v.gaussNorm c` is at most `M` if and only if `v (c i) ≤ M` for every
index `i : Fin (N + 1)`. -/
@[simp, grind =]
lemma gaussNorm_le_iff (v : BerkovichSeminorm R) {N : ℕ} (c : Fin (N + 1) → R) (M : ℝ) :
    v.gaussNorm c ≤ M ↔ ∀ i : Fin (N + 1), v (c i) ≤ M :=
  (Finset.sup'_le_iff Finset.univ_nonempty (fun j ↦ v (c j))).trans
    ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- The tuple Gauss norm `v.gaussNorm c` is nonnegative. -/
lemma gaussNorm_nonneg (v : BerkovichSeminorm R) {N : ℕ} (c : Fin (N + 1) → R) :
    0 ≤ v.gaussNorm c :=
  (v.apply_nonneg (c 0)).trans (v.le_gaussNorm c 0)

/-- The tuple Gauss norm of the zero tuple `0 : Fin (N + 1) → R` is `0`. -/
@[simp]
lemma gaussNorm_zero (v : BerkovichSeminorm R) {N : ℕ} :
    v.gaussNorm (0 : Fin (N + 1) → R) = 0 :=
  le_antisymm ((v.gaussNorm_le_iff 0 0).mpr fun _ ↦ by simp) (v.gaussNorm_nonneg 0)

/-- The tuple Gauss norm is invariant under negation of coefficient tuples. -/
@[simp]
lemma gaussNorm_neg (v : BerkovichSeminorm R) {N : ℕ} (c : Fin (N + 1) → R) :
    v.gaussNorm (-c) = v.gaussNorm c := by
  apply le_antisymm
  · rw [gaussNorm_le_iff]
    intro i
    simpa [Pi.neg_apply, v.map_neg] using v.le_gaussNorm c i
  · rw [gaussNorm_le_iff]
    intro i
    simpa [Pi.neg_apply, v.map_neg] using v.le_gaussNorm (-c) i

/-- Ultrametric inequality for the tuple Gauss norm:
`v.gaussNorm (c₁ + c₂) ≤ max (v.gaussNorm c₁) (v.gaussNorm c₂)`. -/
lemma gaussNorm_add_le_max (v : BerkovichSeminorm R) {N : ℕ} (c₁ c₂ : Fin (N + 1) → R) :
    v.gaussNorm (c₁ + c₂) ≤ max (v.gaussNorm c₁) (v.gaussNorm c₂) := by
  rw [gaussNorm_le_iff]
  intro i
  calc
    v ((c₁ + c₂) i) = v (c₁ i + c₂ i) := rfl
    _ ≤ max (v (c₁ i)) (v (c₂ i)) := v.map_add_le_max (c₁ i) (c₂ i)
    _ ≤ max (v.gaussNorm c₁) (v.gaussNorm c₂) :=
      max_le_max (v.le_gaussNorm c₁ i) (v.le_gaussNorm c₂ i)

/-- Every tuple Gauss norm `v.gaussNorm c` is attained at some index `i : Fin (N + 1)`. -/
lemma exists_eq_gaussNorm (v : BerkovichSeminorm R) {N : ℕ} (c : Fin (N + 1) → R) :
    ∃ i : Fin (N + 1), v (c i) = v.gaussNorm c := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin (N + 1) ↦ v (c j))
  exact ⟨i, hi.symm⟩

/-- Compatibility of `BerkovichSeminorm.gaussNorm` with pullback along a ring homomorphism
`φ : A →+* B`. -/
@[simp]
lemma gaussNorm_comap {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (v : BerkovichSeminorm B)
    {N : ℕ} (c : Fin (N + 1) → A) :
    (v.comap φ).gaussNorm c = v.gaussNorm (φ ∘ c) := rfl

/-- A coefficient tuple `c : Fin (N + 1) → R` is Weierstrass distinguished of degree
`d : Fin (N + 1)` with respect to `v` if `v (c d) = 1`, `v (c i) ≤ 1` for all `i < d`, and
`v (c i) < 1` for all `i > d`. -/
def IsWeierstrassDistinguished (v : BerkovichSeminorm R) {N : ℕ} (d : Fin (N + 1))
    (c : Fin (N + 1) → R) : Prop :=
  v (c d) = 1 ∧ (∀ i < d, v (c i) ≤ 1) ∧ (∀ i > d, v (c i) < 1)

/-- Unfolding equivalence for `BerkovichSeminorm.IsWeierstrassDistinguished`. -/
@[grind =]
lemma isWeierstrassDistinguished_iff {v : BerkovichSeminorm R} {N : ℕ} {d : Fin (N + 1)}
    {c : Fin (N + 1) → R} :
    v.IsWeierstrassDistinguished d c ↔
      v (c d) = 1 ∧ (∀ i < d, v (c i) ≤ 1) ∧ (∀ i > d, v (c i) < 1) := Iff.rfl

/-- If `c` is Weierstrass distinguished of degree `d` with respect to `v`, then its tuple Gauss
norm equals `1`. -/
lemma IsWeierstrassDistinguished.gaussNorm_eq_one {v : BerkovichSeminorm R} {N : ℕ}
    {d : Fin (N + 1)} {c : Fin (N + 1) → R} (hd : v.IsWeierstrassDistinguished d c) :
    v.gaussNorm c = 1 := by
  apply le_antisymm
  · rw [v.gaussNorm_le_iff]
    intro i
    rcases lt_trichotomy i d with hlt | rfl | hgt
    · exact hd.2.1 i hlt
    · exact hd.1.le
    · exact (hd.2.2 i hgt).le
  · rw [← hd.1]
    exact v.le_gaussNorm c d

/-- Pullback invariance of `BerkovichSeminorm.IsWeierstrassDistinguished` along a ring homomorphism
`φ : A →+* B`. -/
lemma isWeierstrassDistinguished_comap_iff {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (v : BerkovichSeminorm B) {N : ℕ} (d : Fin (N + 1)) (c : Fin (N + 1) → A) :
    (v.comap φ).IsWeierstrassDistinguished d c ↔ v.IsWeierstrassDistinguished d (φ ∘ c) :=
  Iff.rfl

/-- Uniqueness of the Weierstrass distinguished degree: if `c` is Weierstrass distinguished of
both degree `d₁` and degree `d₂` with respect to `v`, then `d₁ = d₂`. -/
theorem IsWeierstrassDistinguished.eq_of_isWeierstrassDistinguished {v : BerkovichSeminorm R}
    {N : ℕ} {d₁ d₂ : Fin (N + 1)} {c : Fin (N + 1) → R}
    (hd₁ : v.IsWeierstrassDistinguished d₁ c) (hd₂ : v.IsWeierstrassDistinguished d₂ c) :
    d₁ = d₂ := by
  rcases lt_trichotomy d₁ d₂ with hlt | heq | hgt
  · exfalso
    have hlt1 : v (c d₂) < 1 := hd₁.2.2 d₂ hlt
    rw [hd₂.1] at hlt1
    exact lt_irrefl 1 hlt1
  · exact heq
  · exfalso
    have hlt1 : v (c d₁) < 1 := hd₂.2.2 d₁ hgt
    rw [hd₁.1] at hlt1
    exact lt_irrefl 1 hlt1

/-- Concrete positive witness on `ℤ`: with respect to `trivial ℤ`, the tuple `![1, 0]` is
Weierstrass distinguished of degree `0`. -/
theorem isWeierstrassDistinguished_trivial_int_one_zero :
    (trivial ℤ).IsWeierstrassDistinguished 0 ![1, 0] := by
  rw [isWeierstrassDistinguished_iff]
  refine ⟨trivial_of_ne_zero one_ne_zero, fun i hi ↦ (Fin.not_lt_zero i hi).elim, fun i hi ↦ ?_⟩
  rcases i with ⟨_ | _ | i, hi_lt⟩
  · exact (lt_irrefl 0 hi).elim
  · simp
  · omega

/-- Concrete negative witness on `ℤ`: with respect to `trivial ℤ`, the zero tuple `![0, 0]` is not
Weierstrass distinguished of any degree `d : Fin 2`. -/
theorem not_isWeierstrassDistinguished_trivial_int_zero_zero (d : Fin 2) :
    ¬ (trivial ℤ).IsWeierstrassDistinguished d ![0, 0] := by
  rw [isWeierstrassDistinguished_iff]
  rcases d with ⟨_ | _ | d, hd_lt⟩
  · simp
  · simp
  · omega

end GaussNorm

end BerkovichSeminorm
