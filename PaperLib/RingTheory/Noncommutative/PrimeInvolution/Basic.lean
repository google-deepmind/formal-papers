module

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.RingTheory.SimpleRing.NonUnitalHerstein
import Mathlib.Algebra.Star.Center

/-!
# Involutions of the First and Second Kind, Torsion, and Central Loci in Prime Rings

Develops foundational infrastructure for associative (possibly non-unital) rings and `⋆`-rings,
focusing on additive `n`-torsion-freeness, the associative anti-commutator `x * y + y * x`,
involutions of the first and second kind relative to `Set.center R`, central cancellation and the
`2`-torsion dichotomy in prime rings, and central skew-adjoint and self-adjoint witnesses for
second-kind involutions:

- **Positive-integer additive torsion-freeness**: `PaperLib.Ring.IsNTorsionFree`, its `n = 0`
  exclusion and `n = 2` specialization, cancellation on `AddCommGroup`, and bridges from
  `IsAddTorsionFree`.
- **Associative anti-commutator**: `PaperLib.Ring.anticommutator` (`x * y + y * x`), bilinearity,
  symmetry, diagonal doubling `anticommutator x x = (2 : ℕ) • (x * x)`, compatibility with `star`,
  self-adjointness of `anticommutator x (star x)`, and extraction of central factors.
- **Involutions of the first and second kind**: `PaperLib.StarRing.IsFirstKind` and
  `PaperLib.StarRing.IsSecondKind` defined by inclusion or non-inclusion of `Set.center R` in
  `selfAdjoint R`, logical complementarity, `TrivialStar` base instance, and existence of nonzero
  central skew-adjoint elements `z - star z` (characterized completely when
  `PaperLib.Ring.IsNTorsionFree 2 R`).
- **Two-subgroup union, central cancellation, and `2`-torsion dichotomy in prime rings**:
  `PaperLib.AddSubgroup.eq_top_or_eq_top_of_coe_union_eq_univ`, central zero-divisor and
  central-quotient cancellation in `[NonUnitalRing R] [IsPrimeRing R]`, the prime-ring `2`-torsion
  dichotomy `PaperLib.IsPrimeRing.char_two_or_isNTorsionFree_two`, and existence of nonzero central
  self-adjoint elements `k * k` under `PaperLib.StarRing.IsSecondKind`
  (`PaperLib.StarRing.IsSecondKind.exists_mem_selfAdjoint_center_ne_zero`).
- **Concrete witnesses and hypothesis sharpness**: `PaperLib.Complex.instIsSecondKind` (`ℂ` with
  complex conjugation) and the characteristic-`2` counterexample on `ZMod 2` equipped with
  `starRingOfComm`, showing that `PaperLib.Ring.IsNTorsionFree 2 R` cannot be omitted in
  `PaperLib.StarRing.isSecondKind_iff_exists_mem_skewAdjoint_center_ne_zero`.

## Main definitions

* `PaperLib.Ring.IsNTorsionFree`, `PaperLib.Ring.anticommutator`
* `PaperLib.StarRing.IsFirstKind`, `PaperLib.StarRing.IsSecondKind`

## Main results

* `PaperLib.Ring.isNTorsionFree_def`, `PaperLib.Ring.isNTorsionFree_iff`,
  `PaperLib.Ring.not_isNTorsionFree_zero`, `PaperLib.Ring.isNTorsionFree_two_iff`,
  `PaperLib.Ring.IsNTorsionFree.pos`, `PaperLib.Ring.IsNTorsionFree.eq_zero_of_nsmul_eq_zero`,
  `PaperLib.Ring.IsNTorsionFree.eq_of_nsmul_eq`, `PaperLib.Ring.IsNTorsionFree.of_isAddTorsionFree`,
  `PaperLib.Ring.isNTorsionFree_two_of_isAddTorsionFree`
* `PaperLib.Ring.anticommutator_def`, `PaperLib.Ring.anticommutator_comm`,
  `PaperLib.Ring.anticommutator_add_left`, `PaperLib.Ring.anticommutator_add_right`,
  `PaperLib.Ring.anticommutator_sub_left`, `PaperLib.Ring.anticommutator_sub_right`,
  `PaperLib.Ring.anticommutator_self`, `PaperLib.Ring.star_anticommutator`,
  `PaperLib.Ring.anticommutator_star_self_mem_selfAdjoint`,
  `PaperLib.Ring.anticommutator_mul_central_right`,
  `PaperLib.Ring.anticommutator_mul_central_left`
* `PaperLib.StarRing.isFirstKind_iff`, `PaperLib.StarRing.isSecondKind_iff`,
  `PaperLib.StarRing.isSecondKind_iff_not_isFirstKind`,
  `PaperLib.StarRing.not_isFirstKind_and_isSecondKind`,
  `PaperLib.StarRing.IsFirstKind.star_eq_of_mem_center`,
  `PaperLib.StarRing.instIsFirstKindOfTrivialStar`,
  `PaperLib.StarRing.IsSecondKind.exists_mem_skewAdjoint_center_ne_zero`,
  `PaperLib.StarRing.isSecondKind_iff_exists_mem_skewAdjoint_center_ne_zero`,
  `PaperLib.StarRing.IsSecondKind.exists_mem_selfAdjoint_center_ne_zero`
* `PaperLib.AddSubgroup.eq_top_or_eq_top_of_coe_union_eq_univ`
* `PaperLib.IsPrimeRing.eq_zero_or_eq_zero_of_mul_mem_center_eq_zero`,
  `PaperLib.IsPrimeRing.eq_zero_or_eq_zero_of_mem_center_mul_eq_zero`,
  `PaperLib.IsPrimeRing.mul_self_ne_zero_of_mem_center_ne_zero`,
  `PaperLib.IsPrimeRing.mem_center_or_eq_zero_of_mul_mem_center`,
  `PaperLib.IsPrimeRing.mem_center_or_eq_zero_of_mem_center_mul`,
  `PaperLib.IsPrimeRing.char_two_or_isNTorsionFree_two`
* `PaperLib.Complex.instIsSecondKind`, `PaperLib.Complex.exists_mem_skewAdjoint_center_ne_zero`,
  `PaperLib.Complex.exists_mem_selfAdjoint_center_ne_zero`,
  `PaperLib.ZMod.exists_mem_skewAdjoint_center_ne_zero_and_not_isSecondKind_two`

## References

* S. A. Amitsur, *Rings with involution*, Israel J. Math. **6** (1968), 99–106,
  DOI `10.1007/bf02760175`.
* I. N. Herstein, *Jordan derivations of prime rings*, Proc. Amer. Math. Soc. **8** (1957),
  1104–1110, DOI `10.1090/s0002-9939-1957-0095864-2`.
* N. Jacobson, *Structure of Rings*, AMS Colloquium Publications **37** (1956),
  ISBN `978-0-8218-1037-8`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer
  (1999), DOI `10.1007/978-1-4612-0525-8`.
* Gurninder Singh Sandhu, Geetika Gudwani, Mohammadi El Hamdoui, *Commutativity criteria for
  prime rings with involution via pairs of endomorphisms*, arXiv:2601.06576 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### 1. Positive-integer additive torsion-freeness and associative anti-commutators -/

namespace Ring

section TorsionFree

/-- An additive monoid `R` is `n`-torsion-free (`PaperLib.Ring.IsNTorsionFree n R`) when `0 < n`
and scalar multiplication by `n` has trivial kernel (`∀ x : R, n • x = 0 → x = 0`). Requiring
`0 < n` excludes the degenerate exponent `n = 0`. -/
@[expose]
def IsNTorsionFree (n : ℕ) (R : Type*) [AddMonoid R] : Prop :=
  0 < n ∧ ∀ x : R, n • x = 0 → x = 0

/-- Definitional equality for `PaperLib.Ring.IsNTorsionFree`. -/
theorem isNTorsionFree_def (n : ℕ) (R : Type*) [AddMonoid R] :
    IsNTorsionFree n R = (0 < n ∧ ∀ x : R, n • x = 0 → x = 0) := rfl

/-- Logical characterization of `PaperLib.Ring.IsNTorsionFree n R`. -/
@[grind =]
theorem isNTorsionFree_iff {n : ℕ} {R : Type*} [AddMonoid R] :
    IsNTorsionFree n R ↔ 0 < n ∧ ∀ x : R, n • x = 0 → x = 0 := Iff.rfl

/-- No additive monoid is `0`-torsion-free because `0 < 0` is false. -/
@[simp]
theorem not_isNTorsionFree_zero (R : Type*) [AddMonoid R] : ¬ IsNTorsionFree 0 R :=
  fun h ↦ Nat.lt_irrefl 0 h.1

/-- Characterization of `2`-torsion-freeness: `PaperLib.Ring.IsNTorsionFree 2 R` holds if and only
if `∀ x : R, (2 : ℕ) • x = 0 → x = 0`. -/
@[grind =]
theorem isNTorsionFree_two_iff {R : Type*} [AddMonoid R] :
    IsNTorsionFree 2 R ↔ ∀ x : R, (2 : ℕ) • x = 0 → x = 0 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.zero_lt_two, h⟩⟩

/-- Positivity of the exponent `n` from `Ring.IsNTorsionFree n R`. -/
theorem IsNTorsionFree.pos {n : ℕ} {R : Type*} [AddMonoid R] (h : IsNTorsionFree n R) : 0 < n :=
  h.1

/-- Triviality of `n`-torsion elements under `Ring.IsNTorsionFree n R`. -/
theorem IsNTorsionFree.eq_zero_of_nsmul_eq_zero {n : ℕ} {R : Type*} [AddMonoid R]
    (h : IsNTorsionFree n R) {x : R} (hx : n • x = 0) : x = 0 :=
  h.2 x hx

/-- Injectivity of `n • ·` on an additive commutative group satisfying `Ring.IsNTorsionFree n R`. -/
theorem IsNTorsionFree.eq_of_nsmul_eq {n : ℕ} {R : Type*} [AddCommGroup R]
    (h : IsNTorsionFree n R) {x y : R} (hxy : n • x = n • y) : x = y :=
  sub_eq_zero.mp <| h.eq_zero_of_nsmul_eq_zero (by rw [nsmul_sub, sub_eq_zero, hxy])

/-- Any `IsAddTorsionFree` additive monoid is `n`-torsion-free for every positive `n : ℕ`. -/
theorem IsNTorsionFree.of_isAddTorsionFree {n : ℕ} {R : Type*} [AddMonoid R]
    [IsAddTorsionFree R] (hn : 0 < n) : IsNTorsionFree n R :=
  ⟨hn, fun x hx ↦ eq_of_nsmul_eq_nsmul_of_addCommute hn.ne' (AddCommute.zero_right x)
    (hx.trans (nsmul_zero n).symm)⟩

/-- Every `IsAddTorsionFree` additive monoid is `2`-torsion-free. -/
theorem isNTorsionFree_two_of_isAddTorsionFree (R : Type*) [AddMonoid R] [IsAddTorsionFree R] :
    IsNTorsionFree 2 R :=
  IsNTorsionFree.of_isAddTorsionFree Nat.zero_lt_two

end TorsionFree

section Anticommutator

/-- The **associative anti-commutator** (symmetrized Jordan product) `x ∘ y = x * y + y * x` on a
type equipped with multiplication and addition. -/
@[expose]
def anticommutator {R : Type*} [Mul R] [Add R] (x y : R) : R :=
  x * y + y * x

/-- Definitional unfolding of `PaperLib.Ring.anticommutator`. -/
theorem anticommutator_def {R : Type*} [Mul R] [Add R] (x y : R) :
    anticommutator x y = x * y + y * x := rfl

/-- Left-zero annihilation for `Ring.anticommutator`. -/
@[simp, grind =]
theorem anticommutator_zero_left {R : Type*} [NonUnitalNonAssocSemiring R] (x : R) :
    anticommutator 0 x = 0 := by
  rw [anticommutator_def, zero_mul, mul_zero, zero_add]

/-- Right-zero annihilation for `Ring.anticommutator`. -/
@[simp, grind =]
theorem anticommutator_zero_right {R : Type*} [NonUnitalNonAssocSemiring R] (x : R) :
    anticommutator x 0 = 0 := by
  rw [anticommutator_def, mul_zero, zero_mul, zero_add]

/-- Symmetry of `Ring.anticommutator`: `anticommutator x y = anticommutator y x`. -/
theorem anticommutator_comm {R : Type*} [Mul R] [AddCommMagma R] (x y : R) :
    anticommutator x y = anticommutator y x :=
  add_comm (x * y) (y * x)

/-- Left additivity of `Ring.anticommutator`. -/
theorem anticommutator_add_left {R : Type*} [NonUnitalNonAssocSemiring R] (x y z : R) :
    anticommutator (x + y) z = anticommutator x z + anticommutator y z := by
  simp only [anticommutator_def, add_mul, mul_add]
  abel

/-- Right additivity of `Ring.anticommutator`. -/
theorem anticommutator_add_right {R : Type*} [NonUnitalNonAssocSemiring R] (x y z : R) :
    anticommutator x (y + z) = anticommutator x y + anticommutator x z := by
  simp only [anticommutator_def, mul_add, add_mul]
  abel

/-- Left negation compatibility for `Ring.anticommutator`. -/
@[simp]
theorem anticommutator_neg_left {R : Type*} [NonUnitalNonAssocRing R] (x y : R) :
    anticommutator (-x) y = -anticommutator x y := by
  simp only [anticommutator_def, neg_mul, mul_neg, neg_add_rev]
  abel

/-- Right negation compatibility for `Ring.anticommutator`. -/
@[simp]
theorem anticommutator_neg_right {R : Type*} [NonUnitalNonAssocRing R] (x y : R) :
    anticommutator x (-y) = -anticommutator x y := by
  simp only [anticommutator_def, mul_neg, neg_mul, neg_add_rev]
  abel

/-- Left subtraction linearity of `Ring.anticommutator`. -/
theorem anticommutator_sub_left {R : Type*} [NonUnitalNonAssocRing R] (x y z : R) :
    anticommutator (x - y) z = anticommutator x z - anticommutator y z := by
  rw [sub_eq_add_neg, anticommutator_add_left, anticommutator_neg_left, ← sub_eq_add_neg]

/-- Right subtraction linearity of `Ring.anticommutator`. -/
theorem anticommutator_sub_right {R : Type*} [NonUnitalNonAssocRing R] (x y z : R) :
    anticommutator x (y - z) = anticommutator x y - anticommutator x z := by
  rw [sub_eq_add_neg, anticommutator_add_right, anticommutator_neg_right, ← sub_eq_add_neg]

/-- Diagonal evaluation of `Ring.anticommutator`: `anticommutator x x = (2 : ℕ) • (x * x)`. -/
theorem anticommutator_self {R : Type*} [Mul R] [AddMonoid R] (x : R) :
    anticommutator x x = (2 : ℕ) • (x * x) :=
  (two_nsmul (x * x)).symm

/-- Compatibility of `Ring.anticommutator` with an involution `star`:
`star (anticommutator x y) = anticommutator (star x) (star y)`. -/
@[simp]
theorem star_anticommutator {R : Type*} [NonUnitalNonAssocSemiring R] [StarRing R] (x y : R) :
    star (anticommutator x y) = anticommutator (star x) (star y) := by
  rw [anticommutator_def, star_add, star_mul, star_mul, add_comm, anticommutator_def]

/-- For every `x : R`, the symmetrized norm trace
`anticommutator x (star x) = x * star x + star x * x` is self-adjoint. -/
theorem anticommutator_star_self_mem_selfAdjoint {R : Type*} [NonUnitalNonAssocRing R]
    [StarRing R] (x : R) : anticommutator x (star x) ∈ selfAdjoint R := by
  rw [selfAdjoint.mem_iff, star_anticommutator, star_star, anticommutator_comm]

/-- Central factors pull out of the right argument of `Ring.anticommutator`. -/
theorem anticommutator_mul_central_right {R : Type*} [NonUnitalRing R] {x y z : R}
    (hz : z ∈ Set.center R) : anticommutator x (y * z) = anticommutator x y * z := by
  have hxz : x * z = z * x := Semigroup.mem_center_iff.mp hz x
  rw [anticommutator_def, anticommutator_def, add_mul, ← mul_assoc x y z, mul_assoc y z x, ← hxz,
    mul_assoc y x z]

/-- Central factors pull out of the left argument of `Ring.anticommutator`. -/
theorem anticommutator_mul_central_left {R : Type*} [NonUnitalRing R] {x y z : R}
    (hz : z ∈ Set.center R) : anticommutator (x * z) y = anticommutator x y * z := by
  rw [anticommutator_comm, anticommutator_mul_central_right hz, anticommutator_comm]

end Anticommutator

end Ring

/-! ### 2. Involutions of the first and second kind and central skew-adjoint elements -/

namespace StarRing

section Kinds

/-- A `⋆`-additive group with multiplication has an **involution of the first kind**
(`StarRing.IsFirstKind R`) if every central element is self-adjoint
(`Set.center R ⊆ selfAdjoint R`). -/
class IsFirstKind (R : Type*) [Mul R] [AddGroup R] [StarAddMonoid R] : Prop where
  /-- Every element of `Set.center R` belongs to `selfAdjoint R`. -/
  center_subset_selfAdjoint : Set.center R ⊆ (selfAdjoint R : Set R)

/-- A `⋆`-additive group with multiplication has an **involution of the second kind**
(`StarRing.IsSecondKind R`) if `Set.center R` is not contained in `selfAdjoint R`, i.e., there
exists a central element not fixed by `star`. -/
class IsSecondKind (R : Type*) [Mul R] [AddGroup R] [StarAddMonoid R] : Prop where
  /-- Not every element of `Set.center R` is self-adjoint. -/
  not_center_subset_selfAdjoint : ¬ Set.center R ⊆ (selfAdjoint R : Set R)

/-- Pointwise characterization of `StarRing.IsFirstKind R`: `star z = z` for all
`z ∈ Set.center R`. -/
@[grind =]
theorem isFirstKind_iff {R : Type*} [Mul R] [AddGroup R] [StarAddMonoid R] :
    IsFirstKind R ↔ ∀ z ∈ Set.center R, star z = z :=
  ⟨fun h _ hz ↦ selfAdjoint.mem_iff.mp (h.center_subset_selfAdjoint hz),
    fun h ↦ ⟨fun z hz ↦ selfAdjoint.mem_iff.mpr (h z hz)⟩⟩

/-- Pointwise characterization of `StarRing.IsSecondKind R`: there exists `z ∈ Set.center R` with
`star z ≠ z`. -/
@[grind =]
theorem isSecondKind_iff {R : Type*} [Mul R] [AddGroup R] [StarAddMonoid R] :
    IsSecondKind R ↔ ∃ z ∈ Set.center R, star z ≠ z := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hz, hne⟩ ↦ ⟨fun hsub ↦ hne (selfAdjoint.mem_iff.mp (hsub hz))⟩⟩
  have hnot : ¬ ∀ z ∈ Set.center R, star z = z :=
    fun hall ↦ h.not_center_subset_selfAdjoint fun z hz ↦ selfAdjoint.mem_iff.mpr (hall z hz)
  push Not at hnot
  exact hnot

/-- `StarRing.IsSecondKind R` is the logical negation of `StarRing.IsFirstKind R`. -/
theorem isSecondKind_iff_not_isFirstKind {R : Type*} [Mul R] [AddGroup R] [StarAddMonoid R] :
    IsSecondKind R ↔ ¬ IsFirstKind R :=
  ⟨fun h h1 ↦ h.not_center_subset_selfAdjoint h1.center_subset_selfAdjoint,
    fun h ↦ ⟨fun hsub ↦ h ⟨hsub⟩⟩⟩

/-- No `⋆`-ring can simultaneously have an involution of the first kind and of the second kind. -/
theorem not_isFirstKind_and_isSecondKind (R : Type*) [Mul R] [AddGroup R] [StarAddMonoid R] :
    ¬ (IsFirstKind R ∧ IsSecondKind R) :=
  fun ⟨h1, h2⟩ ↦ h2.not_center_subset_selfAdjoint h1.center_subset_selfAdjoint

/-- Under `StarRing.IsFirstKind R`, every central element `z ∈ Set.center R` satisfies
`star z = z`. -/
theorem IsFirstKind.star_eq_of_mem_center {R : Type*} [Mul R] [AddGroup R] [StarAddMonoid R]
    [IsFirstKind R] {z : R} (hz : z ∈ Set.center R) : star z = z :=
  selfAdjoint.mem_iff.mp (IsFirstKind.center_subset_selfAdjoint hz)

/-- Every trivial `⋆`-structure (`TrivialStar R`) is an involution of the first kind. -/
instance instIsFirstKindOfTrivialStar (R : Type*) [Mul R] [AddGroup R] [StarAddMonoid R]
    [TrivialStar R] : IsFirstKind R where
  center_subset_selfAdjoint _ _ := selfAdjoint.mem_iff.mpr (star_trivial _)

end Kinds

section SkewCentral

/-- Every `⋆`-ring with an involution of the second kind contains a nonzero central skew-adjoint
element (namely `z - star z` for any `z ∈ Set.center R` with `star z ≠ z`). -/
theorem IsSecondKind.exists_mem_skewAdjoint_center_ne_zero (R : Type*)
    [NonUnitalNonAssocRing R] [StarRing R] [IsSecondKind R] :
    ∃ k ∈ skewAdjoint R, k ∈ Set.center R ∧ k ≠ 0 := by
  obtain ⟨z, hz, hne⟩ := isSecondKind_iff.mp ‹IsSecondKind R›
  refine ⟨z - star z, ?_, ?_, sub_ne_zero.mpr hne.symm⟩
  · rw [skewAdjoint.mem_iff, star_sub, star_star, neg_sub]
  · rw [sub_eq_add_neg]
    exact Set.add_mem_center hz (Set.neg_mem_center (Set.star_mem_center hz))

/-- Over a `2`-torsion-free `⋆`-ring `R`, the involution is of the second kind if and only if
`R` admits a nonzero central skew-adjoint element. -/
theorem isSecondKind_iff_exists_mem_skewAdjoint_center_ne_zero {R : Type*}
    [NonUnitalNonAssocRing R] [StarRing R] (h2 : Ring.IsNTorsionFree 2 R) :
    IsSecondKind R ↔ ∃ k ∈ skewAdjoint R, k ∈ Set.center R ∧ k ≠ 0 := by
  refine ⟨fun _ ↦ IsSecondKind.exists_mem_skewAdjoint_center_ne_zero R,
    fun ⟨k, hk_skew, hk_cent, hk0⟩ ↦ isSecondKind_iff.mpr ⟨k, hk_cent, fun hk_eq ↦ hk0 ?_⟩⟩
  have hsum : (2 : ℕ) • k = 0 := by
    rw [two_nsmul, ← add_eq_zero_iff_eq_neg.mpr (hk_eq.symm.trans (skewAdjoint.mem_iff.mp hk_skew))]
  exact h2.eq_zero_of_nsmul_eq_zero hsum

end SkewCentral

end StarRing

/-! ### 3. Two-subgroup union, central cancellation, and `2`-torsion dichotomy in prime rings -/

namespace AddSubgroup

/-- A group cannot be covered by two proper additive subgroups: if `(A : Set G) ∪ (B : Set G) =
Set.univ`, then `A = ⊤` or `B = ⊤`. -/
theorem eq_top_or_eq_top_of_coe_union_eq_univ {G : Type*} [AddGroup G] {A B : AddSubgroup G}
    (h : (A : Set G) ∪ (B : Set G) = Set.univ) : A = ⊤ ∨ B = ⊤ := by
  by_contra! hne
  rcases hne with ⟨hA, hB⟩
  have hA' : ∃ a : G, a ∉ A := by
    by_contra! hall
    exact hA (eq_top_iff.mpr fun x _ ↦ hall x)
  have hB' : ∃ b : G, b ∉ B := by
    by_contra! hall
    exact hB (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨a, ha⟩ := hA'
  obtain ⟨b, hb⟩ := hB'
  have haB : a ∈ B := ((Set.mem_union a A B).mp (h ▸ Set.mem_univ a)).resolve_left ha
  have hbA : b ∈ A := ((Set.mem_union b A B).mp (h ▸ Set.mem_univ b)).resolve_right hb
  rcases (Set.mem_union (a + b) A B).mp (h ▸ Set.mem_univ (a + b)) with habA | habB
  · exact ha (by simpa only [add_sub_cancel_right] using A.sub_mem habA hbA)
  · exact hb (by simpa only [neg_add_cancel_left] using B.add_mem (B.neg_mem haB) habB)

end AddSubgroup

namespace IsPrimeRing

section PrimeCenter

variable {R : Type*} [NonUnitalRing R] [IsPrimeRing R]

/-- **Right central cancellation in prime rings**: if `c ∈ Set.center R` and `a * c = 0`, then
`a = 0` or `c = 0`. -/
theorem eq_zero_or_eq_zero_of_mul_mem_center_eq_zero {a c : R} (hc : c ∈ Set.center R)
    (hac : a * c = 0) : a = 0 ∨ c = 0 :=
  NonUnitalRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero fun r ↦ by
    rw [mul_assoc, Semigroup.mem_center_iff.mp hc r, ← mul_assoc, hac, zero_mul]

/-- **Left central cancellation in prime rings**: if `c ∈ Set.center R` and `c * a = 0`, then
`c = 0` or `a = 0`. -/
theorem eq_zero_or_eq_zero_of_mem_center_mul_eq_zero {c a : R} (hc : c ∈ Set.center R)
    (hca : c * a = 0) : c = 0 ∨ a = 0 :=
  (eq_zero_or_eq_zero_of_mul_mem_center_eq_zero hc
    ((Semigroup.mem_center_iff.mp hc a).trans hca)).symm

/-- Every nonzero central element `c ∈ Set.center R` of a prime ring satisfies `c * c ≠ 0`. -/
theorem mul_self_ne_zero_of_mem_center_ne_zero {c : R} (hc : c ∈ Set.center R) (hc0 : c ≠ 0) :
    c * c ≠ 0 :=
  fun hcc ↦ (eq_zero_or_eq_zero_of_mul_mem_center_eq_zero hc hcc).elim hc0 hc0

/-- **Central quotient descent on the right**: in a prime ring `R`, if `c ∈ Set.center R` and
`a * c ∈ Set.center R`, then `a ∈ Set.center R` or `c = 0`. -/
theorem mem_center_or_eq_zero_of_mul_mem_center {a c : R} (hc : c ∈ Set.center R)
    (hac : a * c ∈ Set.center R) : a ∈ Set.center R ∨ c = 0 := by
  by_cases hc0 : c = 0
  · exact Or.inr hc0
  · refine Or.inl (Semigroup.mem_center_iff.mpr fun r ↦ ?_)
    have hcomm : (r * a - a * r) * c = 0 := by
      rw [sub_mul, mul_assoc r a c, Semigroup.mem_center_iff.mp hac r, mul_assoc a r c,
        Semigroup.mem_center_iff.mp hc r, ← mul_assoc a c r, sub_self]
    exact sub_eq_zero.mp
      ((eq_zero_or_eq_zero_of_mul_mem_center_eq_zero hc hcomm).resolve_right hc0)

/-- **Central quotient descent on the left**: in a prime ring `R`, if `c ∈ Set.center R` and
`c * a ∈ Set.center R`, then `a ∈ Set.center R` or `c = 0`. -/
theorem mem_center_or_eq_zero_of_mem_center_mul {c a : R} (hc : c ∈ Set.center R)
    (hca : c * a ∈ Set.center R) : a ∈ Set.center R ∨ c = 0 :=
  mem_center_or_eq_zero_of_mul_mem_center hc
    ((Semigroup.mem_center_iff.mp hc a).symm ▸ hca)

end PrimeCenter

/-- **Characteristic-`2` vs `2`-torsion-free dichotomy for prime rings**: every associative
(possibly non-unital) prime ring `R` either satisfies `∀ x : R, (2 : ℕ) • x = 0` or is
`2`-torsion-free (`Ring.IsNTorsionFree 2 R`). -/
theorem char_two_or_isNTorsionFree_two (R : Type*) [NonUnitalRing R] [IsPrimeRing R] :
    (∀ x : R, (2 : ℕ) • x = 0) ∨ Ring.IsNTorsionFree 2 R := by
  rw [Ring.isNTorsionFree_two_iff]
  by_cases hchar : ∀ x : R, (2 : ℕ) • x = 0
  · exact Or.inl hchar
  · push Not at hchar
    obtain ⟨y, hy⟩ := hchar
    refine Or.inr fun x hx ↦ ?_
    have hxy : ∀ r : R, x * r * ((2 : ℕ) • y) = 0 := fun r ↦ by
      rw [mul_smul_comm, ← smul_mul_assoc, ← smul_mul_assoc, hx, zero_mul, zero_mul]
    exact (NonUnitalRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero hxy).resolve_right hy

end IsPrimeRing

namespace StarRing

/-- In any associative (possibly non-unital) prime `⋆`-ring `R` with an involution of the second
kind (`StarRing.IsSecondKind R`), there exists a nonzero central self-adjoint element (obtained as
`k * k` for a nonzero central skew-adjoint element `k`). -/
theorem IsSecondKind.exists_mem_selfAdjoint_center_ne_zero (R : Type*) [NonUnitalRing R]
    [IsPrimeRing R] [StarRing R] [IsSecondKind R] :
    ∃ h ∈ selfAdjoint R, h ∈ Set.center R ∧ h ≠ 0 := by
  obtain ⟨k, hk_skew, hk_cent, hk0⟩ := IsSecondKind.exists_mem_skewAdjoint_center_ne_zero R
  refine ⟨k * k, ?_, Set.mul_mem_center hk_cent hk_cent,
    IsPrimeRing.mul_self_ne_zero_of_mem_center_ne_zero hk_cent hk0⟩
  rw [selfAdjoint.mem_iff, star_mul, skewAdjoint.mem_iff.mp hk_skew, neg_mul_neg]

end StarRing

/-! ### 4. Concrete domain-authentic witnesses and characteristic-`2` sharpness -/

namespace Complex

/-- Complex conjugation on `ℂ` is an involution of the second kind, witnessed by `Complex.I ∈
Set.center ℂ` with `star Complex.I = -Complex.I ≠ Complex.I`. -/
instance instIsSecondKind : StarRing.IsSecondKind ℂ := by
  refine StarRing.isSecondKind_iff.mpr
    ⟨Complex.I, Semigroup.mem_center_iff.mpr fun a ↦ mul_comm a Complex.I, ?_⟩
  rw [Complex.star_def, Complex.conj_I]
  exact neg_ne_self.mpr Complex.I_ne_zero

/-- Concrete non-vacuity witness on `ℂ`: `ℂ` admits a nonzero central skew-adjoint element. -/
theorem exists_mem_skewAdjoint_center_ne_zero :
    ∃ k ∈ skewAdjoint ℂ, k ∈ Set.center ℂ ∧ k ≠ 0 :=
  StarRing.IsSecondKind.exists_mem_skewAdjoint_center_ne_zero ℂ

/-- Concrete non-vacuity witness on `ℂ`: as a prime `⋆`-ring of the second kind, `ℂ` admits a
nonzero central self-adjoint element. -/
theorem exists_mem_selfAdjoint_center_ne_zero :
    ∃ h ∈ selfAdjoint ℂ, h ∈ Set.center ℂ ∧ h ≠ 0 :=
  StarRing.IsSecondKind.exists_mem_selfAdjoint_center_ne_zero ℂ

end Complex

namespace ZMod

section Sharpness

attribute [local instance] starRingOfComm
local instance instTrivialStarZModTwo : TrivialStar (ZMod 2) := ⟨fun _ ↦ rfl⟩

/-- **Characteristic-`2` sharpness witness**: equipping `ZMod 2` with the trivial commutative
involution `starRingOfComm`, the identity `1 : ZMod 2` is a nonzero central skew-adjoint element
(`star 1 = 1 = -1`), yet `ZMod 2` is of the first kind (`¬ StarRing.IsSecondKind (ZMod 2)`). Thus
`Ring.IsNTorsionFree 2 R` cannot be omitted in
`StarRing.isSecondKind_iff_exists_mem_skewAdjoint_center_ne_zero`. -/
theorem exists_mem_skewAdjoint_center_ne_zero_and_not_isSecondKind_two :
    (∃ k ∈ skewAdjoint (ZMod 2), k ∈ Set.center (ZMod 2) ∧ k ≠ 0) ∧
      ¬ StarRing.IsSecondKind (ZMod 2) := by
  refine ⟨⟨1, ?_, Set.one_mem_center, one_ne_zero⟩, ?_⟩
  · rw [skewAdjoint.mem_iff, star_trivial]
    decide
  · rw [StarRing.isSecondKind_iff_not_isFirstKind, not_not]
    exact inferInstance

end Sharpness

end ZMod

end PaperLib
