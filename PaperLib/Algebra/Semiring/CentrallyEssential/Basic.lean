module

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Data.ENat.Monoid
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Nilpotent.Basic
public import TauCeti.RingTheory.GrothendieckRing

/-!
# Centrally Essential Semirings: Core Definitions, Semiprimeness, Idempotents, and Completions

This module develops the core theory of centrally essential semirings and their structural
companions: semisubtractive additive monoids, Chermnykh-reduced semirings, semiprime semirings,
complemented idempotents with matrix and block-triangular non-examples, and the universal ring of
differences `Algebra.GrothendieckAddGroup S`.

## Main declarations

* `Semiring.IsCentrallyEssential`, `Semiring.isCentrallyEssential_iff`,
  `Semiring.IsCentrallyEssential.exists_mul_mem_center`,
  `Semiring.IsCentrallyEssential.of_isMulCommutative`,
  `Semiring.IsCentrallyEssential.of_subsingleton`,
  `Semiring.IsCentrallyEssential.exists_mul_eq_zero_right_of_left`,
  `Semiring.IsCentrallyEssential.exists_mul_eq_zero_left_of_right`,
  `Semiring.IsCentrallyEssential.noZeroDivisors_of_forall_left`,
  `Semiring.IsCentrallyEssential.noZeroDivisors_of_forall_right`: centrally essential semirings and
  one-sided zero-divisor symmetry.
* `Semiring.IsSemisubtractive`, `Semiring.isSemisubtractive_iff`,
  `Semiring.IsSemisubtractive.of_addCommGroup`, `Semiring.IsSemisubtractive.nat`,
  `Semiring.IsSemisubtractive.exists_grothendieck_eq_or_neg`,
  `Semiring.isSemisubtractive_iff_grothendieck_eq_union_neg`: semisubtractive additive structures
  and their Grothendieck-group characterization.
* `Semiring.IsChermnykhReduced`, `Semiring.isChermnykhReduced_iff`,
  `Semiring.IsChermnykhReduced.to_isReduced`, `Semiring.isChermnykhReduced_iff_isReduced_of_ring`,
  `Semiring.isChermnykhReduced_iff_isReduced_grothendieck`, `Semiring.IsChermnykhReduced.nat`,
  `Semiring.IsChermnykhReduced.boolSemifield`, `ENat.not_isChermnykhReduced`: Chermnykh-reduced
  semirings, comparison with `IsReduced`, and separating witnesses.
* `Semiring.IsSemiprimeSemiring`, `Semiring.isSemiprimeSemiring_iff`,
  `Semiring.isSemiprimeSemiring_iff_sq_eq_bot`,
  `Semiring.isSemiprimeSemiring_iff_forall_mul_mul_eq_zero`,
  `Semiring.isSemiprimeSemiring_iff_isSemiprimeRing`, `Semiring.IsSemiprimeSemiring.of_isReduced`,
  `Semiring.IsSemiprimeSemiring.isReduced_of_isMulCommutative`,
  `Semiring.IsSemiprimeSemiring.center`: semiprime semirings, ring bridge, and center inheritance.
* `Semiring.IsComplementedIdempotent`, `Semiring.isComplementedIdempotent_iff`,
  `Semiring.IsComplementedIdempotent.add_eq_one`, `Semiring.IsComplementedIdempotent.of_add_eq_one`,
  `Semiring.isComplementedIdempotent_zero`, `Semiring.isComplementedIdempotent_one`,
  `Semiring.IsComplementedIdempotent.mem_center_of_isCentrallyEssential`,
  `Matrix.isComplementedIdempotent_single_diag`, `Matrix.not_isCentrallyEssential_of_nontrivial`,
  `Matrix.not_isCentrallyEssential_blockTriangularSubsemiring`,
  `Matrix.not_isCentrallyEssential_fin`, `Matrix.not_isCentrallyEssential_blockTriangular_fin`:
  centrality of complemented idempotents and failure of central essentiality for matrix and
  block-triangular semirings of rank at least `2`.
* `Algebra.GrothendieckAddGroup.ofRingHom_injective_iff_isCancelAdd`,
  `Algebra.GrothendieckAddGroup.ofRingHom_mem_center_of_mem_center`,
  `RingHom.IsRingOfDifferences`, `RingHom.isRingOfDifferences_iff`,
  `RingHom.isRingOfDifferences_id`, `Algebra.GrothendieckAddGroup.isRingOfDifferences_ofRingHom`,
  `Algebra.GrothendieckAddGroup.ringOfDifferencesEquiv`,
  `Algebra.GrothendieckAddGroup.ringOfDifferencesEquiv_ofRingHom`,
  `Semiring.IsCentrallyEssential.of_ringEquiv`, `Semiring.IsSemisubtractive.of_ringEquiv`,
  `Semiring.IsChermnykhReduced.of_ringEquiv`, `Semiring.IsSemiprimeSemiring.of_ringEquiv`:
  universal ring of differences, uniqueness up to ring isomorphism, and isomorphism transfer lemmas.
-/

@[expose] public section

namespace Semiring

/-! ### 1. Centrally Essential Semirings -/

/-- A unital semiring `S` is *centrally essential* if for every nonzero `x : S` there exist
nonzero central elements `y, z ∈ Subsemiring.center S` such that `x * y = z`. -/
class IsCentrallyEssential (S : Type*) [Semiring S] : Prop where
  /-- Every nonzero element has a nonzero central right multiple that is nonzero and central. -/
  exists_mul_mem_center_ne_zero :
    ∀ ⦃x : S⦄, x ≠ 0 →
      ∃ y ∈ Subsemiring.center S, ∃ z ∈ Subsemiring.center S, y ≠ 0 ∧ z ≠ 0 ∧ x * y = z

section IsCentrallyEssential

variable {S T : Type*} [Semiring S] [Semiring T]

/-- Equivalence characterization of `IsCentrallyEssential`. -/
theorem isCentrallyEssential_iff :
    IsCentrallyEssential S ↔
      ∀ ⦃x : S⦄, x ≠ 0 →
        ∃ y ∈ Subsemiring.center S, ∃ z ∈ Subsemiring.center S, y ≠ 0 ∧ z ≠ 0 ∧ x * y = z :=
  ⟨fun h ↦ h.exists_mul_mem_center_ne_zero, fun h ↦ ⟨h⟩⟩

/-- Convenient form of central essentiality giving a nonzero central multiplier `y` with
`x * y ∈ Subsemiring.center S` and `x * y ≠ 0`. -/
theorem IsCentrallyEssential.exists_mul_mem_center [IsCentrallyEssential S] {x : S} (hx : x ≠ 0) :
    ∃ y ∈ Subsemiring.center S, y ≠ 0 ∧ x * y ∈ Subsemiring.center S ∧ x * y ≠ 0 := by
  obtain ⟨y, hy, z, hz, hy0, hz0, hxy⟩ :=
    IsCentrallyEssential.exists_mul_mem_center_ne_zero hx
  exact ⟨y, hy, hy0, hxy ▸ hz, hxy ▸ hz0⟩

/-- Every multiplicatively commutative semiring is centrally essential. -/
theorem IsCentrallyEssential.of_isMulCommutative [IsMulCommutative S] :
    IsCentrallyEssential S where
  exists_mul_mem_center_ne_zero {x} hx := by
    refine ⟨1, one_mem _, x, Subsemiring.mem_center_iff.mpr fun g ↦ mul_comm' g x, ?_, hx,
      mul_one x⟩
    intro h1
    apply hx
    calc
      x = x * 1 := (mul_one x).symm
      _ = x * 0 := by rw [h1]
      _ = 0 := mul_zero x

/-- Every subsingleton semiring is vacuously centrally essential. -/
theorem IsCentrallyEssential.of_subsingleton [Subsingleton S] : IsCentrallyEssential S where
  exists_mul_mem_center_ne_zero {x} hx :=
    absurd (Subsingleton.elim x 0) hx

/-- Every subsingleton semiring is vacuously centrally essential. -/
instance (priority := 100) IsCentrallyEssential.instSubsingleton [Subsingleton S] :
    IsCentrallyEssential S :=
  IsCentrallyEssential.of_subsingleton

/-- Transfer of central essentiality along a ring isomorphism. -/
theorem IsCentrallyEssential.of_ringEquiv (e : S ≃+* T) [IsCentrallyEssential S] :
    IsCentrallyEssential T where
  exists_mul_mem_center_ne_zero {x} hx := by
    have hsx : e.symm x ≠ 0 := fun h ↦ hx (by simpa using congrArg e h)
    obtain ⟨y, hy, z, hz, hy0, hz0, hxy⟩ :=
      IsCentrallyEssential.exists_mul_mem_center_ne_zero hsx
    refine ⟨e y, ?_, e z, ?_, ?_, ?_, ?_⟩
    · rw [Subsemiring.mem_center_iff]
      intro g
      rw [← e.apply_symm_apply g, ← map_mul, ← map_mul, Subsemiring.mem_center_iff.mp hy]
    · rw [Subsemiring.mem_center_iff]
      intro g
      rw [← e.apply_symm_apply g, ← map_mul, ← map_mul, Subsemiring.mem_center_iff.mp hz]
    · exact fun h ↦ hy0 (e.injective (h.trans (map_zero e).symm))
    · exact fun h ↦ hz0 (e.injective (h.trans (map_zero e).symm))
    · have := congrArg e hxy
      simpa [map_mul] using this

/-- If `a * b = 0` with `b ≠ 0` in a centrally essential semiring `S`, then there exists a nonzero
central element `c` with `c * a = 0`. -/
theorem IsCentrallyEssential.exists_mul_eq_zero_right_of_left [IsCentrallyEssential S]
    {a b : S} (hb : b ≠ 0) (hab : a * b = 0) :
    ∃ c ∈ Subsemiring.center S, c ≠ 0 ∧ c * a = 0 := by
  obtain ⟨y, _, _, hyz, hy0⟩ := IsCentrallyEssential.exists_mul_mem_center hb
  refine ⟨b * y, hyz, hy0, ?_⟩
  rw [← Subsemiring.mem_center_iff.mp hyz a, ← mul_assoc, hab, zero_mul]

/-- If `b * a = 0` with `b ≠ 0` in a centrally essential semiring `S`, then there exists a nonzero
central element `c` with `a * c = 0`. -/
theorem IsCentrallyEssential.exists_mul_eq_zero_left_of_right [IsCentrallyEssential S]
    {a b : S} (hb : b ≠ 0) (hab : b * a = 0) :
    ∃ c ∈ Subsemiring.center S, c ≠ 0 ∧ a * c = 0 := by
  obtain ⟨y, hy, _, hyz, hy0⟩ := IsCentrallyEssential.exists_mul_mem_center hb
  refine ⟨b * y, hyz, hy0, ?_⟩
  rw [Subsemiring.mem_center_iff.mp hyz a, Subsemiring.mem_center_iff.mp hy b, mul_assoc, hab,
    mul_zero]

/-- A centrally essential semiring in which no nonzero central element is a left zero divisor has
no nonzero zero divisors. -/
theorem IsCentrallyEssential.noZeroDivisors_of_forall_left [IsCentrallyEssential S]
    (h : ∀ c ∈ Subsemiring.center S, c ≠ 0 → ∀ a : S, c * a = 0 → a = 0) :
    NoZeroDivisors S where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    by_cases hb : b = 0
    · exact Or.inr hb
    · obtain ⟨c, hc, hc0, hca⟩ := IsCentrallyEssential.exists_mul_eq_zero_right_of_left hb hab
      exact Or.inl (h c hc hc0 a hca)

/-- A centrally essential semiring in which no nonzero central element is a right zero divisor has
no nonzero zero divisors. -/
theorem IsCentrallyEssential.noZeroDivisors_of_forall_right [IsCentrallyEssential S]
    (h : ∀ c ∈ Subsemiring.center S, c ≠ 0 → ∀ a : S, a * c = 0 → a = 0) :
    NoZeroDivisors S where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    by_cases ha : a = 0
    · exact Or.inl ha
    · obtain ⟨c, hc, hc0, hbc⟩ := IsCentrallyEssential.exists_mul_eq_zero_left_of_right ha hab
      exact Or.inr (h c hc hc0 b hbc)

end IsCentrallyEssential

instance (priority := 100) IsCentrallyEssential.instCommSemiring {S : Type*} [CommSemiring S] :
    IsCentrallyEssential S :=
  IsCentrallyEssential.of_isMulCommutative

/-! ### 2. Semisubtractive Additive Monoids and Semirings -/

/-- An additive magma `M` is *semisubtractive* if for any `a, b : M` there exists `x : M` such
that `a + x = b` or `b + x = a`. -/
class IsSemisubtractive (M : Type*) [Add M] : Prop where
  /-- Every pair of elements is comparable by a one-sided additive translation. -/
  exists_add_eq_or_add_eq : ∀ a b : M, ∃ x : M, a + x = b ∨ b + x = a

section IsSemisubtractive

/-- Equivalence characterization of `IsSemisubtractive`. -/
theorem isSemisubtractive_iff (M : Type*) [Add M] :
    IsSemisubtractive M ↔ ∀ a b : M, ∃ x : M, a + x = b ∨ b + x = a :=
  ⟨fun h ↦ h.exists_add_eq_or_add_eq, fun h ↦ ⟨h⟩⟩

/-- Every commutative additive group is semisubtractive. -/
theorem IsSemisubtractive.of_addCommGroup {R : Type*} [AddCommGroup R] :
    IsSemisubtractive R where
  exists_add_eq_or_add_eq a b := ⟨b - a, Or.inl (add_sub_cancel a b)⟩

instance (priority := 100) IsSemisubtractive.instAddCommGroup {R : Type*} [AddCommGroup R] :
    IsSemisubtractive R :=
  IsSemisubtractive.of_addCommGroup

instance IsSemisubtractive.nat : IsSemisubtractive ℕ where
  exists_add_eq_or_add_eq a b := by
    rcases le_total a b with h | h
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨x, Or.inl rfl⟩
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨x, Or.inr rfl⟩

/-- Transfer of semisubtractivity along a ring isomorphism. -/
theorem IsSemisubtractive.of_ringEquiv {S T : Type*} [Semiring S] [Semiring T] (e : S ≃+* T)
    [IsSemisubtractive S] : IsSemisubtractive T where
  exists_add_eq_or_add_eq a b := by
    obtain ⟨x, hx | hx⟩ := IsSemisubtractive.exists_add_eq_or_add_eq (e.symm a) (e.symm b)
    · exact ⟨e x, Or.inl (by simpa [map_add] using congrArg e hx)⟩
    · exact ⟨e x, Or.inr (by simpa [map_add] using congrArg e hx)⟩

/-- Every element in the Grothendieck group of a semisubtractive commutative additive monoid lies
in the image of `of` or its negative. -/
theorem IsSemisubtractive.exists_grothendieck_eq_or_neg {M : Type*} [AddCommMonoid M]
    [IsSemisubtractive M] (z : Algebra.GrothendieckAddGroup M) :
    ∃ x : M,
      z = Algebra.GrothendieckAddGroup.of x ∨ z = -Algebra.GrothendieckAddGroup.of x := by
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
  obtain ⟨x, hx | hx⟩ := IsSemisubtractive.exists_add_eq_or_add_eq a b
  · refine ⟨x, Or.inr ?_⟩
    have hof : Algebra.GrothendieckAddGroup.of a + Algebra.GrothendieckAddGroup.of x =
        Algebra.GrothendieckAddGroup.of b := by
      rw [← map_add, hx]
    rw [← hof]
    abel
  · refine ⟨x, Or.inl ?_⟩
    have hof : Algebra.GrothendieckAddGroup.of b + Algebra.GrothendieckAddGroup.of x =
        Algebra.GrothendieckAddGroup.of a := by
      rw [← map_add, hx]
    rw [← hof]
    abel

/-- An additively cancellative commutative monoid `M` is semisubtractive if and only if every
element of `Algebra.GrothendieckAddGroup M` is of the form `of x` or `-of x`. -/
theorem isSemisubtractive_iff_grothendieck_eq_union_neg {M : Type*} [AddCommMonoid M]
    [IsCancelAdd M] :
    IsSemisubtractive M ↔
      ∀ z : Algebra.GrothendieckAddGroup M,
        ∃ x : M,
          z = Algebra.GrothendieckAddGroup.of x ∨ z = -Algebra.GrothendieckAddGroup.of x := by
  refine ⟨fun _ z ↦ IsSemisubtractive.exists_grothendieck_eq_or_neg z, fun h ↦ ⟨fun a b ↦ ?_⟩⟩
  have hinj : Function.Injective (Algebra.GrothendieckAddGroup.of : M →+ _) := by
    intro m₁ m₂ hm
    obtain ⟨⟨c, _⟩, hc⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).eq_iff_exists.mp hm
    exact add_left_cancel hc
  obtain ⟨x, hx | hx⟩ := h (Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b)
  · refine ⟨x, Or.inr ?_⟩
    apply hinj
    rw [map_add]
    have hsub : Algebra.GrothendieckAddGroup.of b + Algebra.GrothendieckAddGroup.of x =
        Algebra.GrothendieckAddGroup.of a := by
      rw [← hx]
      abel
    exact hsub
  · refine ⟨x, Or.inl ?_⟩
    apply hinj
    rw [map_add]
    have hsub : Algebra.GrothendieckAddGroup.of a + Algebra.GrothendieckAddGroup.of x =
        Algebra.GrothendieckAddGroup.of b := by
      have hneg := congrArg Neg.neg hx
      rw [neg_neg, neg_sub] at hneg
      rw [← hneg]
      abel
    exact hsub

end IsSemisubtractive

/-! ### 3. Chermnykh-Reduced Semirings -/

/-- A semiring `S` is *Chermnykh-reduced* if `x ^ 2 + y ^ 2 = x * y + y * x` implies `x = y`. -/
class IsChermnykhReduced (S : Type*) [Semiring S] : Prop where
  /-- Diagonal quadratic identity forcing equality. -/
  eq_of_sq_add_sq_eq_mul_add_mul :
    ∀ ⦃x y : S⦄, x ^ 2 + y ^ 2 = x * y + y * x → x = y

section IsChermnykhReduced

variable {S T : Type*} [Semiring S] [Semiring T]

/-- Equivalence characterization of `IsChermnykhReduced`. -/
theorem isChermnykhReduced_iff :
    IsChermnykhReduced S ↔ ∀ ⦃x y : S⦄, x ^ 2 + y ^ 2 = x * y + y * x → x = y :=
  ⟨fun h ↦ h.eq_of_sq_add_sq_eq_mul_add_mul, fun h ↦ ⟨h⟩⟩

/-- Every Chermnykh-reduced semiring is reduced (`IsReduced`). -/
theorem IsChermnykhReduced.to_isReduced [IsChermnykhReduced S] :
    IsReduced S :=
  (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun x hx ↦
    IsChermnykhReduced.eq_of_sq_add_sq_eq_mul_add_mul (y := 0) (by simpa using hx)

/-- In any ring `R`, Chermnykh-reducedness coincides with `IsReduced R`. -/
theorem isChermnykhReduced_iff_isReduced_of_ring {R : Type*} [Ring R] :
    IsChermnykhReduced R ↔ IsReduced R := by
  refine ⟨fun h ↦ h.to_isReduced, fun _ ↦ ⟨fun x y hxy ↦ ?_⟩⟩
  have hsq : (x - y) ^ 2 = 0 := by
    rw [sq, sub_mul, mul_sub, mul_sub]
    have heq : x * x - x * y - (y * x - y * y) = (x ^ 2 + y ^ 2) - (x * y + y * x) := by
      simp only [sq]
      abel
    rw [heq, hxy, sub_self]
  exact sub_eq_zero.mp ((isReduced_iff_pow_one_lt 2 one_lt_two).mp inferInstance (x - y) hsq)

/-- An additively cancellative semiring `S` is Chermnykh-reduced if and only if its Grothendieck
ring of differences `Algebra.GrothendieckAddGroup S` is reduced. -/
theorem isChermnykhReduced_iff_isReduced_grothendieck [IsCancelAdd S] :
    IsChermnykhReduced S ↔ IsReduced (Algebra.GrothendieckAddGroup S) := by
  have hinj : Function.Injective (Algebra.GrothendieckAddGroup.of : S →+ _) := by
    intro m₁ m₂ hm
    obtain ⟨⟨c, _⟩, hc⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid S)).eq_iff_exists.mp hm
    exact add_left_cancel hc
  rw [isChermnykhReduced_iff, isReduced_iff_pow_one_lt 2 one_lt_two]
  constructor
  · intro h z hz
    obtain ⟨x, y, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
    have hsq : (Algebra.GrothendieckAddGroup.of x - Algebra.GrothendieckAddGroup.of y) ^ 2 =
        Algebra.GrothendieckAddGroup.of (x ^ 2 + y ^ 2) -
          Algebra.GrothendieckAddGroup.of (x * y + y * x) := by
      rw [sq, sub_mul, mul_sub, mul_sub, map_add, map_add]
      simp only [Algebra.GrothendieckAddGroup.of_mul_of, sq]
      abel
    rw [hsq, sub_eq_zero] at hz
    have hxy : x = y := h (hinj hz)
    rw [hxy, sub_self]
  · intro h x y hxy
    apply hinj
    rw [← sub_eq_zero]
    refine h (Algebra.GrothendieckAddGroup.of x - Algebra.GrothendieckAddGroup.of y) ?_
    rw [sq, sub_mul, mul_sub, mul_sub]
    have hsq :
        Algebra.GrothendieckAddGroup.of x * Algebra.GrothendieckAddGroup.of x -
            Algebra.GrothendieckAddGroup.of x * Algebra.GrothendieckAddGroup.of y -
          (Algebra.GrothendieckAddGroup.of y * Algebra.GrothendieckAddGroup.of x -
            Algebra.GrothendieckAddGroup.of y * Algebra.GrothendieckAddGroup.of y) =
          Algebra.GrothendieckAddGroup.of (x ^ 2 + y ^ 2) -
            Algebra.GrothendieckAddGroup.of (x * y + y * x) := by
      rw [map_add, map_add]
      simp only [Algebra.GrothendieckAddGroup.of_mul_of, sq]
      abel
    rw [hsq, hxy, sub_self]

/-- Transfer of Chermnykh-reducedness along a ring isomorphism. -/
theorem IsChermnykhReduced.of_ringEquiv (e : S ≃+* T) [IsChermnykhReduced S] :
    IsChermnykhReduced T where
  eq_of_sq_add_sq_eq_mul_add_mul {x y} hxy := by
    have hpre : (e.symm x) ^ 2 + (e.symm y) ^ 2 = e.symm x * e.symm y + e.symm y * e.symm x := by
      simpa [map_add, map_mul, map_pow] using congrArg e.symm hxy
    exact e.symm.injective (IsChermnykhReduced.eq_of_sq_add_sq_eq_mul_add_mul hpre)

instance IsChermnykhReduced.nat : IsChermnykhReduced ℕ where
  eq_of_sq_add_sq_eq_mul_add_mul {x y} hxy := by
    zify at hxy
    have hsq : ((x : ℤ) - y) ^ 2 = 0 := by linarith
    exact Int.ofNat.inj (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Positive witness on a non-cancellative additively idempotent semifield: `BoolSemifield` is
Chermnykh-reduced (in fact, `x ^ 2 + y ^ 2 = x * y + y * x ↔ x = y` in `BoolSemifield`). -/
instance IsChermnykhReduced.boolSemifield : IsChermnykhReduced BoolSemifield where
  eq_of_sq_add_sq_eq_mul_add_mul {x y} hxy := by
    cases x with | mk x =>
    cases y with | mk y =>
    cases x <;> cases y
    · rfl
    · have hv : ((0 : BoolSemifield) ^ 2 + (1 : BoolSemifield) ^ 2).val =
          ((0 : BoolSemifield) * 1 + 1 * 0).val := congrArg BoolSemifield.val hxy
      rw [sq, sq] at hv
      exact absurd hv (by decide)
    · have hv : ((1 : BoolSemifield) ^ 2 + (0 : BoolSemifield) ^ 2).val =
          ((1 : BoolSemifield) * 0 + 0 * 1).val := congrArg BoolSemifield.val hxy
      rw [sq, sq] at hv
      exact absurd hv (by decide)
    · rfl

end IsChermnykhReduced

end Semiring

/-- Separating witness: `ℕ∞` (`ENat`) is reduced (`NoZeroDivisors ℕ∞`), yet not
Chermnykh-reduced because `1 ^ 2 + ⊤ ^ 2 = ⊤ = 1 * ⊤ + ⊤ * 1` while `1 ≠ ⊤`. -/
theorem ENat.not_isChermnykhReduced : ¬ Semiring.IsChermnykhReduced ℕ∞ := by
  intro h
  have h1 : (1 : ℕ∞) = ⊤ :=
    @Semiring.IsChermnykhReduced.eq_of_sq_add_sq_eq_mul_add_mul ℕ∞ _ h 1 ⊤ (by simp)
  exact ENat.one_ne_top h1

namespace Semiring

/-! ### 4. Semiprime Semirings -/

/-- A unital semiring `S` is *semiprime* if every nilpotent two-sided ideal `I` of `S` is `⊥`. -/
class IsSemiprimeSemiring (S : Type*) [Semiring S] : Prop where
  /-- Every two-sided ideal with `I ^ n = ⊥` (`0 < n`) is `⊥`. -/
  eq_bot_of_pow_eq_bot : ∀ (I : Ideal S) [I.IsTwoSided] {n : ℕ}, 0 < n → I ^ n = ⊥ → I = ⊥

section IsSemiprimeSemiring

variable {S T : Type*} [Semiring S] [Semiring T]

/-- Equivalence characterization of `IsSemiprimeSemiring`. -/
theorem isSemiprimeSemiring_iff :
    IsSemiprimeSemiring S ↔
      ∀ (I : Ideal S) [I.IsTwoSided] {n : ℕ}, 0 < n → I ^ n = ⊥ → I = ⊥ :=
  ⟨fun h ↦ h.eq_bot_of_pow_eq_bot, fun h ↦ ⟨h⟩⟩

private lemma eq_bot_of_two_pow_eq_bot
    (hsq : ∀ (I : Ideal S) [I.IsTwoSided], I * I = ⊥ → I = ⊥) :
    ∀ (k : ℕ) (I : Ideal S) [I.IsTwoSided], I ^ (2 ^ k) = ⊥ → I = ⊥
  | 0, I, _, h => by rwa [pow_zero, Submodule.pow_one] at h
  | k + 1, I, hI, h => by
    have hmul : I ^ (2 ^ k) * I ^ (2 ^ k) = ⊥ := by
      rwa [← Ideal.IsTwoSided.pow_add, ← two_mul, mul_comm 2 (2 ^ k), ← pow_succ]
    have hk : I ^ (2 ^ k) = ⊥ := hsq (I ^ (2 ^ k)) hmul
    exact eq_bot_of_two_pow_eq_bot hsq k I hk

/-- A semiring `S` is semiprime if and only if every two-sided ideal `I` with `I * I = ⊥` is `⊥`. -/
theorem isSemiprimeSemiring_iff_sq_eq_bot :
    IsSemiprimeSemiring S ↔ ∀ (I : Ideal S) [I.IsTwoSided], I * I = ⊥ → I = ⊥ := by
  refine ⟨fun h I _ hmul ↦ ?_, fun h ↦ ⟨fun I _ n _ hn ↦ ?_⟩⟩
  · exact IsSemiprimeSemiring.eq_bot_of_pow_eq_bot I (n := 2) (by decide)
      (by rw [Submodule.pow_succ, Submodule.pow_one]; exact hmul)
  · have hle : I ^ (2 ^ n) ≤ I ^ n := Ideal.pow_le_pow_right Nat.lt_two_pow_self.le
    rw [hn, le_bot_iff] at hle
    exact eq_bot_of_two_pow_eq_bot h n I hle

/-- Elementwise sandwich characterization of semiprime semirings: `S` is semiprime if and only
if `(∀ r : S, a * r * a = 0) → a = 0` for every `a : S`. -/
theorem isSemiprimeSemiring_iff_forall_mul_mul_eq_zero :
    IsSemiprimeSemiring S ↔ ∀ a : S, (∀ r : S, a * r * a = 0) → a = 0 := by
  rw [isSemiprimeSemiring_iff_sq_eq_bot]
  refine ⟨fun h a ha ↦ ?_, fun h I _ hI ↦ ?_⟩
  · let J : Ideal S := Ideal.span {a} * ⊤
    have haJ : a ∈ J :=
      mul_one a ▸ Submodule.mul_mem_mul (Ideal.mem_span_singleton_self a) trivial
    have hJJ : J * J = ⊥ := by
      rw [eq_bot_iff, Ideal.mul_le]
      intro u hu v hv
      refine Submodule.mul_induction_on hu
        (fun r hr x _ ↦ ?_)
        (fun _ _ hx hy ↦ add_mul _ _ v ▸ Submodule.add_mem _ hx hy)
      obtain ⟨r', rfl⟩ := Ideal.mem_span_singleton'.mp hr
      refine Submodule.mul_induction_on hv
        (fun s hs y _ ↦ ?_)
        (fun _ _ hz hw ↦ mul_add (r' * a * x) _ _ ▸ Submodule.add_mem _ hz hw)
      obtain ⟨s', rfl⟩ := Ideal.mem_span_singleton'.mp hs
      have heq : r' * a * x * (s' * a * y) = r' * (a * (x * s') * a) * y := by
        simp only [mul_assoc]
      rw [Submodule.mem_bot, heq, ha (x * s'), mul_zero, zero_mul]
    have hJbot : J = ⊥ := h J hJJ
    exact (Submodule.mem_bot S).mp (hJbot ▸ haJ)
  · rw [eq_bot_iff]
    intro a haI
    rw [Submodule.mem_bot]
    refine h a fun r ↦ ?_
    have hmem : a * r * a ∈ I * I :=
      Submodule.mul_mem_mul (I.mul_mem_right r haI) haI
    rwa [hI, Submodule.mem_bot] at hmem

/-- Over a ring `R`, `IsSemiprimeSemiring R` is equivalent to `IsSemiprimeRing R`. -/
theorem isSemiprimeSemiring_iff_isSemiprimeRing {R : Type*} [Ring R] :
    IsSemiprimeSemiring R ↔ IsSemiprimeRing R := by
  rw [isSemiprimeSemiring_iff_sq_eq_bot, isSemiprimeRing_iff_isSemiprime_bot,
    TwoSidedIdeal.isSemiprime_iff]
  constructor
  · intro h J hJJ
    have hmul : J.asIdeal * J.asIdeal = ⊥ := by
      rw [← TwoSidedIdeal.asIdeal_mul, ← TwoSidedIdeal.bot_asIdeal]
      exact congrArg TwoSidedIdeal.asIdeal (le_bot_iff.mp hJJ)
    have hJ : J.asIdeal = ⊥ := h J.asIdeal hmul
    rw [← TwoSidedIdeal.bot_asIdeal] at hJ
    exact le_of_eq (TwoSidedIdeal.asIdeal_injective hJ)
  · intro h I _ hI
    have hJ : I.toTwoSided * I.toTwoSided ≤ ⊥ := by
      rw [← TwoSidedIdeal.orderIsoIsTwoSided.map_rel_iff]
      change (I.toTwoSided * I.toTwoSided).asIdeal ≤ (⊥ : TwoSidedIdeal R).asIdeal
      rw [TwoSidedIdeal.asIdeal_mul, Ideal.asIdeal_toTwoSided, TwoSidedIdeal.bot_asIdeal, hI]
    have hbot : I.toTwoSided = ⊥ := le_bot_iff.mp (h hJ)
    simpa [Ideal.asIdeal_toTwoSided] using congrArg TwoSidedIdeal.asIdeal hbot

/-- Every reduced semiring is semiprime. -/
instance (priority := 100) IsSemiprimeSemiring.of_isReduced [IsReduced S] :
    IsSemiprimeSemiring S where
  eq_bot_of_pow_eq_bot _ _ _ hn h := (Ideal.pow_eq_bot hn.ne').mp h

/-- A multiplicatively commutative semiprime semiring is reduced. -/
theorem IsSemiprimeSemiring.isReduced_of_isMulCommutative [IsSemiprimeSemiring S]
    [IsMulCommutative S] : IsReduced S := by
  rw [isReduced_iff_pow_one_lt 2 one_lt_two]
  intro x hx
  refine (isSemiprimeSemiring_iff_forall_mul_mul_eq_zero.mp inferInstance) x fun r ↦ ?_
  rw [mul_comm' x r, mul_assoc, ← sq, hx, mul_zero]

/-- Transfer of semiprimeness along a ring isomorphism. -/
theorem IsSemiprimeSemiring.of_ringEquiv (e : S ≃+* T) [IsSemiprimeSemiring S] :
    IsSemiprimeSemiring T := by
  rw [isSemiprimeSemiring_iff_sq_eq_bot]
  intro I _ hI
  let J : Ideal S := I.comap (e : S →+* T)
  have hJJ : J * J = ⊥ := by
    rw [eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [Submodule.mem_bot]
    apply e.injective
    rw [map_mul, map_zero]
    have hab : e a * e b ∈ I * I := Submodule.mul_mem_mul ha hb
    rwa [hI, Submodule.mem_bot] at hab
  have hJbot : J = ⊥ := (isSemiprimeSemiring_iff_sq_eq_bot.mp inferInstance) J hJJ
  exact Ideal.eq_bot_of_comap_eq_bot' e.surjective hJbot

/-- The center of a semiprime semiring is a semiprime semiring. -/
theorem IsSemiprimeSemiring.center [IsSemiprimeSemiring S] :
    IsSemiprimeSemiring (Subsemiring.center S) := by
  rw [isSemiprimeSemiring_iff_sq_eq_bot]
  intro J _ hJ
  let I : Ideal S := Ideal.span (Subtype.val '' (J : Set (Subsemiring.center S)))
  have hItwo : I.IsTwoSided := by
    refine ⟨fun {a} b ha ↦ ?_⟩
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      rw [← Subsemiring.mem_center_iff.mp z.property b]
      exact I.mul_mem_left b (Ideal.subset_span ⟨z, hz, rfl⟩)
    | zero => rw [zero_mul]; exact I.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact I.add_mem hx hy
    | smul r x _ hx => rw [smul_eq_mul, mul_assoc]; exact I.mul_mem_left r hx
  have hII : I * I = ⊥ := by
    rw [eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z₁, hz₁, rfl⟩ := hx
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨z₂, hz₂, rfl⟩ := hy
        have hzmul : z₁ * z₂ ∈ J * J := Submodule.mul_mem_mul hz₁ hz₂
        rw [hJ, Submodule.mem_bot] at hzmul
        rw [Submodule.mem_bot, ← Subsemiring.coe_mul, hzmul, ZeroMemClass.coe_zero]
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y₁ y₂ _ _ hy₁ hy₂ => rw [mul_add]; exact Submodule.add_mem _ hy₁ hy₂
      | smul s y _ hy =>
        rw [smul_eq_mul, ← mul_assoc, ← Subsemiring.mem_center_iff.mp z₁.property s, mul_assoc]
        have hy0 : (z₁ : S) * y = 0 := (Submodule.mem_bot S).mp hy
        rw [Submodule.mem_bot, hy0, mul_zero]
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x₁ x₂ _ _ hx₁ hx₂ => rw [add_mul]; exact Submodule.add_mem _ hx₁ hx₂
    | smul r x _ hx =>
      rw [smul_eq_mul, mul_assoc]
      have hx0 : x * b = 0 := (Submodule.mem_bot S).mp hx
      rw [Submodule.mem_bot, hx0, mul_zero]
  have hIbot : I = ⊥ := (isSemiprimeSemiring_iff_sq_eq_bot.mp inferInstance) I hII
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_bot]
  apply Subtype.ext
  have hzI : (z : S) ∈ I := Ideal.subset_span ⟨z, hz, rfl⟩
  rwa [hIbot, Submodule.mem_bot] at hzI

end IsSemiprimeSemiring

/-! ### 5. Complemented Idempotents and Matrix Non-Central-Essentiality -/

/-- An element `e` is a *complemented idempotent* if `e * e = e` and there exists an idempotent
`f` with `f * f = f` and `e + f = 1`. -/
def IsComplementedIdempotent {S : Type*} [Add S] [Mul S] [One S] (e : S) : Prop :=
  e * e = e ∧ ∃ f : S, f * f = f ∧ e + f = 1

section IsComplementedIdempotent

/-- Equivalence characterization of `IsComplementedIdempotent`. -/
theorem isComplementedIdempotent_iff {S : Type*} [Add S] [Mul S] [One S] (e : S) :
    IsComplementedIdempotent e ↔ e * e = e ∧ ∃ f : S, f * f = f ∧ e + f = 1 :=
  Iff.rfl

/-- A complemented idempotent admits a complement `f` with `f * f = f` and `e + f = 1`. -/
theorem IsComplementedIdempotent.add_eq_one {S : Type*} [Add S] [Mul S] [One S] {e : S}
    (he : IsComplementedIdempotent e) : ∃ f : S, f * f = f ∧ e + f = 1 :=
  he.2

/-- Constructor for `IsComplementedIdempotent` from explicit idempotents summing to `1`. -/
theorem IsComplementedIdempotent.of_add_eq_one {S : Type*} [Add S] [Mul S] [One S] {e f : S}
    (he : e * e = e) (hf : f * f = f) (hsum : e + f = 1) : IsComplementedIdempotent e :=
  ⟨he, f, hf, hsum⟩

/-- `0` is a complemented idempotent in any non-associative semiring (complemented by `1`). -/
@[simp]
theorem isComplementedIdempotent_zero {S : Type*} [NonAssocSemiring S] :
    IsComplementedIdempotent (0 : S) :=
  ⟨MulZeroClass.zero_mul (0 : S), 1, one_mul (1 : S), zero_add (1 : S)⟩

/-- `1` is a complemented idempotent in any non-associative semiring (complemented by `0`). -/
@[simp]
theorem isComplementedIdempotent_one {S : Type*} [NonAssocSemiring S] :
    IsComplementedIdempotent (1 : S) :=
  ⟨one_mul (1 : S), 0, MulZeroClass.zero_mul (0 : S), add_zero (1 : S)⟩

/-- In an additively cancellative centrally essential semiring, every complemented idempotent is
central. -/
theorem IsComplementedIdempotent.mem_center_of_isCentrallyEssential {S : Type*} [Semiring S]
    [IsCancelAdd S] [IsCentrallyEssential S] {e : S} (he : IsComplementedIdempotent e) :
    e ∈ Subsemiring.center S := by
  obtain ⟨hee, f, hff, hef⟩ := he
  have hfe : f + e = 1 := by rwa [add_comm]
  have hef0 : e * f = 0 := by
    apply add_left_cancel (a := e)
    calc
      e + e * f = e * e + e * f := by rw [hee]
      _ = e * (e + f) := (mul_add e e f).symm
      _ = e := by rw [hef, mul_one]
      _ = e + 0 := (add_zero e).symm
  have hfe0 : f * e = 0 := by
    apply add_left_cancel (a := e)
    calc
      e + f * e = e * e + f * e := by rw [hee]
      _ = (e + f) * e := (add_mul e f e).symm
      _ = e := by rw [hef, one_mul]
      _ = e + 0 := (add_zero e).symm
  have hex : ∀ x : S, e * x * f = 0 := by
    intro x
    by_contra hne
    obtain ⟨y, hy, _, hz, hz0⟩ := IsCentrallyEssential.exists_mul_mem_center hne
    have h1 : e * (e * x * f * y) = e * x * f * y := by
      simp only [← mul_assoc, hee]
    have h2 : e * (e * x * f * y) = 0 := by
      rw [Subsemiring.mem_center_iff.mp hz e, mul_assoc (e * x * f) y e,
        ← Subsemiring.mem_center_iff.mp hy e, ← mul_assoc (e * x * f) e y,
        mul_assoc (e * x) f e, hfe0, mul_zero, zero_mul]
    exact hz0 (h1.symm.trans h2)
  have hfx : ∀ x : S, f * x * e = 0 := by
    intro x
    by_contra hne
    obtain ⟨y, hy, _, hz, hz0⟩ := IsCentrallyEssential.exists_mul_mem_center hne
    have h1 : f * (f * x * e * y) = f * x * e * y := by
      simp only [← mul_assoc, hff]
    have h2 : f * (f * x * e * y) = 0 := by
      rw [Subsemiring.mem_center_iff.mp hz f, mul_assoc (f * x * e) y f,
        ← Subsemiring.mem_center_iff.mp hy f, ← mul_assoc (f * x * e) f y,
        mul_assoc (f * x) e f, hef0, mul_zero, zero_mul]
    exact hz0 (h1.symm.trans h2)
  rw [Subsemiring.mem_center_iff]
  intro x
  have hl : x * e = e * x * e := by
    calc
      x * e = 1 * x * e := by rw [one_mul]
      _ = (e + f) * x * e := by rw [hef]
      _ = e * x * e + f * x * e := by rw [add_mul, add_mul]
      _ = e * x * e := by rw [hfx x, add_zero]
  have hr : e * x = e * x * e := by
    calc
      e * x = e * x * 1 := (mul_one _).symm
      _ = e * x * (e + f) := by rw [hef]
      _ = e * x * e + e * x * f := by rw [mul_add]
      _ = e * x * e := by rw [hex x, add_zero]
  exact hl.trans hr.symm

end IsComplementedIdempotent

end Semiring

section MatrixNonExamples

open Semiring

namespace Matrix

/-- Diagonal matrix units `Matrix.single i i (1 : S)` are complemented idempotents. -/
theorem isComplementedIdempotent_single_diag {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring S] (i : ι) :
    IsComplementedIdempotent (Matrix.single i i (1 : S)) := by
  refine ⟨by simp, ∑ j ∈ Finset.univ.erase i, Matrix.single j j (1 : S), ?_, ?_⟩
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      exact Matrix.single_mul_single_of_ne (1 : S) j j k hkj.symm 1
    · intro hjn
      exact absurd hj hjn
  · ext r c
    rw [Matrix.add_apply, Matrix.one_apply]
    simp only [Matrix.sum_apply, Matrix.single_apply]
    have hsum : (if i = r ∧ i = c then (1 : S) else 0) +
        ∑ j ∈ Finset.univ.erase i, (if j = r ∧ j = c then (1 : S) else 0) =
        ∑ j : ι, (if j = r ∧ j = c then (1 : S) else 0) :=
      Finset.add_sum_erase Finset.univ (fun j ↦ if j = r ∧ j = c then (1 : S) else 0)
        (Finset.mem_univ i)
    rw [hsum]
    by_cases hrc : r = c
    · subst hrc
      simp
    · rw [ite_eq_right (fun h ↦ absurd h hrc)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact ite_eq_right (fun h ↦ absurd (h.1.symm.trans h.2) hrc)

/-- No matrix semiring `Matrix ι ι S` of size `2 ≤ Fintype.card ι` over a nontrivial additively
cancellative semiring `S` is centrally essential. -/
theorem not_isCentrallyEssential_of_nontrivial {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring S] [IsCancelAdd S] [Nontrivial S] (hcard : 2 ≤ Fintype.card ι) :
    ¬ IsCentrallyEssential (Matrix ι ι S) := by
  intro hce
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le one_lt_two hcard)
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hic : Matrix.single i i (1 : S) ∈ Subsemiring.center (Matrix ι ι S) :=
    (Matrix.isComplementedIdempotent_single_diag i).mem_center_of_isCentrallyEssential
  have hcomm := Subsemiring.mem_center_iff.mp hic (Matrix.single i j (1 : S))
  have hmul_eq : (Matrix.single i j (1 : S) * Matrix.single i i (1 : S)) i j =
      (Matrix.single i i (1 : S) * Matrix.single i j (1 : S)) i j :=
    congrArg (fun M : Matrix ι ι S ↦ M i j) hcomm
  rw [Matrix.single_mul_single_of_ne (1 : S) i j i hij.symm 1,
    Matrix.single_mul_single_same] at hmul_eq
  simp [Matrix.zero_apply] at hmul_eq

/-- No upper-triangular matrix semiring `Matrix.blockTriangularSubsemiring S id` over a
nontrivial additively cancellative semiring `S` with `2 ≤ Fintype.card ι` is centrally essential. -/
theorem not_isCentrallyEssential_blockTriangularSubsemiring {ι S : Type*} [Fintype ι]
    [LinearOrder ι] [DecidableEq ι] [Semiring S] [IsCancelAdd S] [Nontrivial S]
    (hcard : 2 ≤ Fintype.card ι) :
    ¬ IsCentrallyEssential (Matrix.blockTriangularSubsemiring S (_root_.id : ι → ι)) := by
  intro hce
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le one_lt_two hcard)
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  obtain ⟨i, j, hij⟩ : ∃ i j : ι, i < j := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h⟩
    · exact ⟨b, a, h⟩
  let T := Matrix.blockTriangularSubsemiring S (_root_.id : ι → ι)
  let e : T := ⟨Matrix.single i i 1, Matrix.blockTriangular_single le_rfl 1⟩
  let f : T :=
    ⟨∑ k ∈ Finset.univ.erase i, Matrix.single k k (1 : S),
      Subsemiring.sum_mem _ fun k _ ↦ Matrix.blockTriangular_single le_rfl 1⟩
  have he_comp : IsComplementedIdempotent e := by
    refine ⟨Subtype.ext (by simp [e]), f, Subtype.ext ?_, Subtype.ext ?_⟩
    · change (∑ k ∈ Finset.univ.erase i, Matrix.single k k (1 : S)) *
          (∑ k ∈ Finset.univ.erase i, Matrix.single k k (1 : S)) =
        ∑ k ∈ Finset.univ.erase i, Matrix.single k k (1 : S)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        exact Matrix.single_mul_single_of_ne (1 : S) k k l hlk.symm 1
      · intro hkn
        exact absurd hk hkn
    · ext r c
      rw [Subsemiring.coe_add, Matrix.add_apply, OneMemClass.coe_one, Matrix.one_apply]
      simp only [e, f, Matrix.sum_apply, Matrix.single_apply]
      have hsum : (if i = r ∧ i = c then (1 : S) else 0) +
          ∑ k ∈ Finset.univ.erase i, (if k = r ∧ k = c then (1 : S) else 0) =
          ∑ k : ι, (if k = r ∧ k = c then (1 : S) else 0) :=
        Finset.add_sum_erase Finset.univ (fun k ↦ if k = r ∧ k = c then (1 : S) else 0)
          (Finset.mem_univ i)
      rw [hsum]
      by_cases hrc : r = c
      · subst hrc; simp
      · rw [ite_eq_right (fun h ↦ absurd h hrc)]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        exact ite_eq_right (fun h ↦ absurd (h.1.symm.trans h.2) hrc)
  have hec : e ∈ Subsemiring.center T := he_comp.mem_center_of_isCentrallyEssential
  let x : T := ⟨Matrix.single i j 1, Matrix.blockTriangular_single hij.le 1⟩
  have hcomm := congrArg Subtype.val (Subsemiring.mem_center_iff.mp hec x)
  have hmul_eq : (Matrix.single i j (1 : S) * Matrix.single i i (1 : S)) i j =
      (Matrix.single i i (1 : S) * Matrix.single i j (1 : S)) i j :=
    congrArg (fun M : Matrix ι ι S ↦ M i j) hcomm
  rw [Matrix.single_mul_single_of_ne (1 : S) i j i hij.ne.symm 1,
    Matrix.single_mul_single_same] at hmul_eq
  simp [Matrix.zero_apply] at hmul_eq

/-- For `2 ≤ n`, `Matrix (Fin n) (Fin n) S` is not centrally essential when `S` is nontrivial and
additively cancellative. -/
theorem not_isCentrallyEssential_fin {n : ℕ} {S : Type*} [Semiring S] [IsCancelAdd S]
    [Nontrivial S] (hn : 2 ≤ n) :
    ¬ IsCentrallyEssential (Matrix (Fin n) (Fin n) S) :=
  Matrix.not_isCentrallyEssential_of_nontrivial (by simpa using hn)

/-- For `2 ≤ n`, the upper-triangular matrix semiring over `Fin n` is not centrally essential when
`S` is nontrivial and additively cancellative. -/
theorem not_isCentrallyEssential_blockTriangular_fin {n : ℕ} {S : Type*} [Semiring S]
    [IsCancelAdd S] [Nontrivial S] (hn : 2 ≤ n) :
    ¬ IsCentrallyEssential (Matrix.blockTriangularSubsemiring S (_root_.id : Fin n → Fin n)) :=
  Matrix.not_isCentrallyEssential_blockTriangularSubsemiring (by simpa using hn)

end Matrix

end MatrixNonExamples

/-! ### 6. Universal Ring of Differences and Uniqueness -/

namespace RingHom

/-- A semiring homomorphism `ι : S →+* R` into a ring `R` exhibits `R` as a *ring of differences*
of `S` if `ι` is injective and every element of `R` has the form `ι x - ι y`. -/
structure IsRingOfDifferences {S R : Type*} [Semiring S] [Ring R] (ι : S →+* R) : Prop where
  /-- The embedding `ι` is injective. -/
  injective : Function.Injective ι
  /-- Every element of `R` is a difference of two elements in the image of `ι`. -/
  exists_eq_sub : ∀ a : R, ∃ x y : S, a = ι x - ι y

/-- Equivalence characterization of `RingHom.IsRingOfDifferences`. -/
theorem isRingOfDifferences_iff {S R : Type*} [Semiring S] [Ring R] (ι : S →+* R) :
    IsRingOfDifferences ι ↔ Function.Injective ι ∧ ∀ a : R, ∃ x y : S, a = ι x - ι y :=
  ⟨fun h ↦ ⟨h.injective, h.exists_eq_sub⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Every unital ring `R` is a ring of differences of itself via `RingHom.id R`. -/
@[simp]
theorem isRingOfDifferences_id (R : Type*) [Ring R] :
    IsRingOfDifferences (RingHom.id R) :=
  ⟨Function.injective_id, fun a ↦ ⟨a, 0, by simp⟩⟩

end RingHom

namespace Algebra.GrothendieckAddGroup

/-- The canonical semiring homomorphism `ofRingHom : S →+* GrothendieckAddGroup S` is injective
if and only if `S` is additively cancellative. -/
theorem ofRingHom_injective_iff_isCancelAdd (S : Type*) [Semiring S] :
    Function.Injective (ofRingHom : S →+* GrothendieckAddGroup S) ↔ IsCancelAdd S := by
  refine ⟨fun hinj ↦ ?_, fun _ x y hxy ↦ ?_⟩
  · have hleft : IsLeftCancelAdd S := ⟨fun a b c hab ↦ hinj <| by
      have hof : ofRingHom a + ofRingHom b = ofRingHom a + ofRingHom c := by
        rw [← map_add, ← map_add]
        exact congrArg ofRingHom hab
      exact add_left_cancel hof⟩
    exact AddCommMagma.IsLeftCancelAdd.toIsCancelAdd S
  · rw [ofRingHom_apply, ofRingHom_apply] at hxy
    obtain ⟨⟨c, _⟩, hc⟩ :=
      (AddLocalization.addMonoidOf (⊤ : AddSubmonoid S)).eq_iff_exists.mp hxy
    exact add_left_cancel hc

/-- Central elements of `S` remain central in `GrothendieckAddGroup S` under `ofRingHom`. -/
theorem ofRingHom_mem_center_of_mem_center {S : Type*} [Semiring S] {c : S}
    (hc : c ∈ Subsemiring.center S) :
    ofRingHom c ∈ Subring.center (GrothendieckAddGroup S) := by
  rw [Subring.mem_center_iff]
  intro g
  obtain ⟨x, y, rfl⟩ := exists_eq_sub_of g
  rw [ofRingHom_apply, sub_mul, mul_sub, of_mul_of, of_mul_of, of_mul_of, of_mul_of,
    Subsemiring.mem_center_iff.mp hc x, Subsemiring.mem_center_iff.mp hc y]

/-- For an additively cancellative semiring `S`, `GrothendieckAddGroup S` is a ring of
differences of `S` via `ofRingHom`. -/
theorem isRingOfDifferences_ofRingHom (S : Type*) [Semiring S] [IsCancelAdd S] :
    RingHom.IsRingOfDifferences (ofRingHom : S →+* GrothendieckAddGroup S) :=
  ⟨(ofRingHom_injective_iff_isCancelAdd S).mpr inferInstance, fun a ↦ by
    obtain ⟨x, y, ha⟩ := exists_eq_sub_of a
    exact ⟨x, y, by simpa [ofRingHom_apply] using ha⟩⟩

/-- Uniqueness of the ring of differences: any ring `R` generated as differences by an injective
semiring homomorphism `ι : S →+* R` is canonically ring-isomorphic to `GrothendieckAddGroup S`. -/
noncomputable def ringOfDifferencesEquiv {S R : Type*} [Semiring S] [Ring R] {ι : S →+* R}
    (hι : Function.Injective ι) (hsurj : ∀ a : R, ∃ x y : S, a = ι x - ι y) :
    GrothendieckAddGroup S ≃+* R := by
  refine RingEquiv.ofBijective (liftRingHom ι) ⟨fun z₁ z₂ hz ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨x₁, y₁, rfl⟩ := exists_eq_sub_of z₁
    obtain ⟨x₂, y₂, rfl⟩ := exists_eq_sub_of z₂
    simp only [map_sub, liftRingHom_apply_of] at hz
    have hadd : ι (x₁ + y₂) = ι (x₂ + y₁) := by
      rw [map_add, map_add]
      exact (sub_eq_sub_iff_add_eq_add.mp hz)
    have hs : x₁ + y₂ = x₂ + y₁ := hι hadd
    have hof : (of x₁ : GrothendieckAddGroup S) + of y₂ = of x₂ + of y₁ := by
      rw [← map_add, ← map_add, hs]
    exact sub_eq_sub_iff_add_eq_add.mpr hof
  · obtain ⟨x, y, rfl⟩ := hsurj a
    refine ⟨of x - of y, ?_⟩
    rw [map_sub, liftRingHom_apply_of, liftRingHom_apply_of]

/-- Evaluation of `ringOfDifferencesEquiv` matches `liftRingHom ι`. -/
@[simp]
theorem ringOfDifferencesEquiv_apply {S R : Type*} [Semiring S] [Ring R] {ι : S →+* R}
    (hι : Function.Injective ι) (hsurj : ∀ a : R, ∃ x y : S, a = ι x - ι y)
    (z : GrothendieckAddGroup S) :
    ringOfDifferencesEquiv hι hsurj z = liftRingHom ι z := rfl

/-- `ringOfDifferencesEquiv` maps `ofRingHom x` to `ι x`. -/
theorem ringOfDifferencesEquiv_ofRingHom {S R : Type*} [Semiring S] [Ring R] {ι : S →+* R}
    (hι : Function.Injective ι) (hsurj : ∀ a : R, ∃ x y : S, a = ι x - ι y) (x : S) :
    ringOfDifferencesEquiv hι hsurj (ofRingHom x) = ι x := by
  rw [ofRingHom_apply]
  exact liftRingHom_apply_of ι x

end Algebra.GrothendieckAddGroup
