module

public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic

/-!
# Cartesian Products of Canonical Hypergroups and Krasner Hyperrings

Given two hyperstructures `R` and `S`, their Cartesian product `KrasnerProd R S` carries
componentwise zero, identity, negation, multiplication, and binary hyperaddition
`r ∈ hadd p q ↔ r.fst ∈ hadd p.fst q.fst ∧ r.snd ∈ hadd p.snd q.snd`.

1. **Product structure and basic API (`KrasnerProd`)**: canonical equivalence `KrasnerProd.equiv`
   onto `R × S`, `Fintype` and `DiscreteHyper.instFintype` instances, cardinality product law
   `KrasnerProd.card_eq_mul`, `Nonempty` and left/right `Nontrivial` instances, and `@[simp]`
   component lemmas.
2. **Hypergroup and Krasner hyperring hierarchy**: `Polygroup`, `AddCanonicalHypergroup`,
   `NonUnitalKrasnerHyperring`, `KrasnerHyperring`, and `CommKrasnerHyperring` instances on
   `KrasnerProd R S`, together with bundled projection homomorphisms (`KrasnerProd.fstAddHom`,
   `KrasnerProd.sndAddHom`, `KrasnerProd.fstHom`, `KrasnerProd.sndHom`).
3. **Zero-divisor obstruction and non-hyperfield theorem**: whenever `R` and `S` are nontrivial,
   `(⟨1, 0⟩ : KrasnerProd R S) * ⟨0, 1⟩ = 0` witnesses zero divisors (`¬ NoZeroDivisors`), failure
   of multiplicative closure on nonzero elements, non-invertibility of `⟨1, 0⟩`, and the
   impossibility of extending the product multiplication to a `CommGroupWithZero` or
   `KrasnerHyperfield`.
4. **Concrete finite witness**: `KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))` is
   a `6`-element commutative Krasner hyperring with explicit zero divisors `⟨1, 0⟩ * ⟨0, 1⟩ = 0`.

## Main declarations
- `DiscreteHyper.instNonempty`, `DiscreteHyper.instFintype`, `DiscreteHyper.card_eq`: `Nonempty`,
  `Fintype`, and cardinality API for `DiscreteHyper`.
- `KrasnerProd`, `KrasnerProd.equiv`, `KrasnerProd.instFintype`, `KrasnerProd.card_eq_mul`,
  `KrasnerProd.instNonempty`, `KrasnerProd.instNontrivialLeft`, `KrasnerProd.instNontrivialRight`:
  Cartesian product carrier, equivalence to `R × S`, finiteness, and nontriviality.
- `KrasnerProd.instPolygroup`, `KrasnerProd.instAddCanonicalHypergroup`,
  `KrasnerProd.instNonUnitalKrasnerHyperring`, `KrasnerProd.instKrasnerHyperring`,
  `KrasnerProd.instCommKrasnerHyperring`: hypergroup and Krasner hyperring instances on
  `KrasnerProd R S`.
- `KrasnerProd.fstAddHom`, `KrasnerProd.sndAddHom`, `KrasnerProd.fstHom`, `KrasnerProd.sndHom`:
  bundled good coordinate projections.
- `KrasnerProd.mul_one_zero_zero_one`, `KrasnerProd.exists_mul_eq_zero`,
  `KrasnerProd.not_noZeroDivisors`, `KrasnerProd.not_mul_closed_ne_zero`,
  `KrasnerProd.not_exists_mul_inv_one_zero`, `KrasnerProd.not_exists_commGroupWithZero`,
  `KrasnerProd.false_of_krasnerHyperfield`, `KrasnerProd.not_krasnerHyperfield`,
  `KrasnerProd.isEmpty_krasnerHyperfield`: zero-divisor obstruction and non-hyperfield theorems.
- `krasnerProd_discreteHyper_zmod_two_three_card`,
  `krasnerProd_discreteHyper_zmod_two_three_mul_eq_zero`,
  `exists_finite_commKrasnerHyperring_zeroDivisors`: finite `6`-element commutative Krasner
  hyperring witness with zero divisors.

## References

* Surdive Atamewoue Tsafack, Ogadoa Amassayoga, Babatunde Onasanya, Yuming Feng, *Existence
  theorem of finite Krasner hyperfields*, arXiv:2104.08888 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

/-! ### Section 1: `Fintype` and `Nonempty` Support for `DiscreteHyper` -/

namespace DiscreteHyper

/-- `DiscreteHyper α` is nonempty whenever `α` is nonempty. -/
instance instNonempty {α : Type*} [Nonempty α] : Nonempty (DiscreteHyper α) :=
  Nonempty.map DiscreteHyper.equiv ‹Nonempty α›

/-- `DiscreteHyper α` inherits finiteness from `α`. -/
instance instFintype {α : Type*} [Fintype α] : Fintype (DiscreteHyper α) :=
  Fintype.ofEquiv α DiscreteHyper.equiv

/-- Cardinality of `DiscreteHyper α` equals the cardinality of `α`. -/
@[simp] theorem card_eq {α : Type*} [Fintype α] :
    Fintype.card (DiscreteHyper α) = Fintype.card α :=
  Fintype.card_congr DiscreteHyper.equiv.symm

end DiscreteHyper

/-! ### Section 2: `KrasnerProd` Carrier, Equivalence, Fintype, and Nontriviality -/

/-- Cartesian product `R × S` equipped with componentwise hyperaddition and single-valued
operations for polygroups, canonical hypergroups, and Krasner hyperrings. -/
@[ext] structure KrasnerProd (R S : Type*) where
  /-- First coordinate in `R`. -/
  fst : R
  /-- Second coordinate in `S`. -/
  snd : S

namespace KrasnerProd

section Basic
variable {R S : Type*}

/-- Canonical bijection `KrasnerProd R S ≃ R × S`. -/
def equiv : KrasnerProd R S ≃ R × S where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `KrasnerProd.equiv`. -/
@[simp, grind =] theorem equiv_apply (p : KrasnerProd R S) : equiv p = (p.fst, p.snd) := rfl

/-- Inverse evaluation of `KrasnerProd.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (p : R × S) : equiv.symm p = ⟨p.1, p.2⟩ := rfl

/-- `KrasnerProd R S` inherits finiteness from `R` and `S`. -/
instance instFintype [Fintype R] [Fintype S] : Fintype (KrasnerProd R S) :=
  Fintype.ofEquiv (R × S) equiv.symm

/-- Cardinality of `KrasnerProd R S` equals `Fintype.card R * Fintype.card S`. -/
@[simp] theorem card_eq_mul [Fintype R] [Fintype S] :
    Fintype.card (KrasnerProd R S) = Fintype.card R * Fintype.card S := by
  rw [Fintype.card_congr equiv, Fintype.card_prod]

/-- `KrasnerProd R S` is nonempty whenever both factors are nonempty. -/
instance instNonempty [Nonempty R] [Nonempty S] : Nonempty (KrasnerProd R S) :=
  Nonempty.elim ‹Nonempty R› fun r ↦ Nonempty.elim ‹Nonempty S› fun s ↦ ⟨⟨r, s⟩⟩

/-- `KrasnerProd R S` inherits `Inhabited` from `R` and `S`. -/
instance instInhabited [Inhabited R] [Inhabited S] : Inhabited (KrasnerProd R S) :=
  ⟨⟨default, default⟩⟩

/-- `KrasnerProd R S` is nontrivial whenever `R` is nontrivial and `S` is nonempty. -/
instance instNontrivialLeft [Nontrivial R] [Nonempty S] : Nontrivial (KrasnerProd R S) :=
  (equiv (R := R) (S := S)).nontrivial

/-- `KrasnerProd R S` is nontrivial whenever `R` is nonempty and `S` is nontrivial. -/
instance instNontrivialRight [Nonempty R] [Nontrivial S] : Nontrivial (KrasnerProd R S) :=
  (equiv (R := R) (S := S)).nontrivial

end Basic

/-! ### Section 3: Componentwise Operations and Simplification API -/

section Ops
variable {R S : Type*}

/-- Componentwise scalar zero `⟨0, 0⟩` on `KrasnerProd R S`. -/
instance instZero [Zero R] [Zero S] : Zero (KrasnerProd R S) := ⟨⟨0, 0⟩⟩

/-- Componentwise multiplicative identity `⟨1, 1⟩` on `KrasnerProd R S`. -/
instance instOne [One R] [One S] : One (KrasnerProd R S) := ⟨⟨1, 1⟩⟩

/-- Componentwise negation `⟨-x.fst, -x.snd⟩` on `KrasnerProd R S`. -/
instance instNeg [Neg R] [Neg S] : Neg (KrasnerProd R S) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

/-- Componentwise multiplication `⟨x.fst * y.fst, x.snd * y.snd⟩` on `KrasnerProd R S`. -/
instance instMul [Mul R] [Mul S] : Mul (KrasnerProd R S) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, x.snd * y.snd⟩⟩

/-- Componentwise binary hyperaddition `{r | r.fst ∈ p.fst + q.fst ∧ r.snd ∈ p.snd + q.snd}`
on `KrasnerProd R S`. -/
instance instHyperAdd [HyperAdd R] [HyperAdd S] : HyperAdd (KrasnerProd R S) where
  hadd p q := {r | r.fst ∈ HyperAdd.hadd p.fst q.fst ∧ r.snd ∈ HyperAdd.hadd p.snd q.snd}

/-- First coordinate of `0 : KrasnerProd R S`. -/
@[simp, grind =] theorem fst_zero [Zero R] [Zero S] : (0 : KrasnerProd R S).fst = 0 := rfl

/-- Second coordinate of `0 : KrasnerProd R S`. -/
@[simp, grind =] theorem snd_zero [Zero R] [Zero S] : (0 : KrasnerProd R S).snd = 0 := rfl

/-- First coordinate of `1 : KrasnerProd R S`. -/
@[simp, grind =] theorem fst_one [One R] [One S] : (1 : KrasnerProd R S).fst = 1 := rfl

/-- Second coordinate of `1 : KrasnerProd R S`. -/
@[simp, grind =] theorem snd_one [One R] [One S] : (1 : KrasnerProd R S).snd = 1 := rfl

/-- First coordinate of `-x` in `KrasnerProd R S`. -/
@[simp, grind =] theorem fst_neg [Neg R] [Neg S] (x : KrasnerProd R S) : (-x).fst = -x.fst := rfl

/-- Second coordinate of `-x` in `KrasnerProd R S`. -/
@[simp, grind =] theorem snd_neg [Neg R] [Neg S] (x : KrasnerProd R S) : (-x).snd = -x.snd := rfl

/-- First coordinate of `x * y` in `KrasnerProd R S`. -/
@[simp, grind =] theorem fst_mul [Mul R] [Mul S] (x y : KrasnerProd R S) :
    (x * y).fst = x.fst * y.fst := rfl

/-- Second coordinate of `x * y` in `KrasnerProd R S`. -/
@[simp, grind =] theorem snd_mul [Mul R] [Mul S] (x y : KrasnerProd R S) :
    (x * y).snd = x.snd * y.snd := rfl

/-- Constructor form of `0 : KrasnerProd R S`. -/
@[simp, grind =] theorem mk_zero [Zero R] [Zero S] : (⟨0, 0⟩ : KrasnerProd R S) = 0 := rfl

/-- Constructor form of `1 : KrasnerProd R S`. -/
@[simp, grind =] theorem mk_one [One R] [One S] : (⟨1, 1⟩ : KrasnerProd R S) = 1 := rfl

/-- Constructor form of `-⟨a, b⟩` in `KrasnerProd R S`. -/
@[simp, grind =] theorem mk_neg [Neg R] [Neg S] (a : R) (b : S) :
    (⟨-a, -b⟩ : KrasnerProd R S) = -⟨a, b⟩ := rfl

/-- Constructor form of `⟨a, b⟩ * ⟨c, d⟩` in `KrasnerProd R S`. -/
@[simp, grind =] theorem mk_mul [Mul R] [Mul S] (a c : R) (b d : S) :
    (⟨a * c, b * d⟩ : KrasnerProd R S) = ⟨a, b⟩ * ⟨c, d⟩ := rfl

/-- Definitional formula for hyperaddition on `KrasnerProd R S`. -/
lemma hadd_def [HyperAdd R] [HyperAdd S] (p q : KrasnerProd R S) :
    HyperAdd.hadd p q =
      {r | r.fst ∈ HyperAdd.hadd p.fst q.fst ∧ r.snd ∈ HyperAdd.hadd p.snd q.snd} := rfl

/-- Membership characterization for hyperaddition in `KrasnerProd R S`. -/
@[simp, grind =] theorem mem_hadd_iff [HyperAdd R] [HyperAdd S] (p q r : KrasnerProd R S) :
    r ∈ HyperAdd.hadd p q ↔
      r.fst ∈ HyperAdd.hadd p.fst q.fst ∧ r.snd ∈ HyperAdd.hadd p.snd q.snd :=
  Iff.rfl

/-- Explicit indexed-union characterization of hyperaddition on constructor pairs in
`KrasnerProd R S`. -/
@[simp, grind =] theorem hadd_mk_eq_biUnion [HyperAdd R] [HyperAdd S] (a c : R) (b d : S) :
    HyperAdd.hadd (⟨a, b⟩ : KrasnerProd R S) ⟨c, d⟩ =
      ⋃ i ∈ HyperAdd.hadd a c, ⋃ j ∈ HyperAdd.hadd b d, {⟨i, j⟩} := by
  ext r
  simp only [mem_hadd_iff, Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r.fst, h1, r.snd, h2, rfl⟩,
    fun ⟨i, hi, j, hj, hr⟩ ↦ hr ▸ ⟨hi, hj⟩⟩

end Ops

/-! ### Section 4: Multiplicative, Polygroup, Canonical Hypergroup, and Krasner Instances -/

section Multiplicative
variable {R S : Type*}

/-- Componentwise `Semigroup` instance on `KrasnerProd R S`. -/
instance instSemigroup [Semigroup R] [Semigroup S] : Semigroup (KrasnerProd R S) where
  mul_assoc a b c := KrasnerProd.ext (mul_assoc a.fst b.fst c.fst) (mul_assoc a.snd b.snd c.snd)

/-- Componentwise `CommSemigroup` instance on `KrasnerProd R S`. -/
instance instCommSemigroup [CommSemigroup R] [CommSemigroup S] :
    CommSemigroup (KrasnerProd R S) where
  mul_comm a b := KrasnerProd.ext (mul_comm a.fst b.fst) (mul_comm a.snd b.snd)

/-- Componentwise `MulZeroClass` instance on `KrasnerProd R S`. -/
instance instMulZeroClass [MulZeroClass R] [MulZeroClass S] : MulZeroClass (KrasnerProd R S) where
  zero_mul a := KrasnerProd.ext (zero_mul a.fst) (zero_mul a.snd)
  mul_zero a := KrasnerProd.ext (mul_zero a.fst) (mul_zero a.snd)

/-- Componentwise `SemigroupWithZero` instance on `KrasnerProd R S`. -/
instance instSemigroupWithZero [SemigroupWithZero R] [SemigroupWithZero S] :
    SemigroupWithZero (KrasnerProd R S) :=
  { instSemigroup, instMulZeroClass with }

/-- Componentwise `MulZeroOneClass` instance on `KrasnerProd R S`. -/
instance instMulZeroOneClass [MulZeroOneClass R] [MulZeroOneClass S] :
    MulZeroOneClass (KrasnerProd R S) where
  one_mul a := KrasnerProd.ext (one_mul a.fst) (one_mul a.snd)
  mul_one a := KrasnerProd.ext (mul_one a.fst) (mul_one a.snd)
  __ := instMulZeroClass

/-- Componentwise `Monoid` instance on `KrasnerProd R S`. -/
instance instMonoid [Monoid R] [Monoid S] : Monoid (KrasnerProd R S) where
  one_mul a := KrasnerProd.ext (one_mul a.fst) (one_mul a.snd)
  mul_one a := KrasnerProd.ext (mul_one a.fst) (mul_one a.snd)
  npow n a := ⟨a.fst ^ n, a.snd ^ n⟩
  npow_zero a := KrasnerProd.ext (pow_zero a.fst) (pow_zero a.snd)
  npow_succ n a := KrasnerProd.ext (pow_succ a.fst n) (pow_succ a.snd n)

/-- First coordinate of `x ^ n` in `KrasnerProd R S`. -/
@[simp, grind =] theorem fst_pow [Monoid R] [Monoid S] (x : KrasnerProd R S) (n : ℕ) :
    (x ^ n).fst = x.fst ^ n := rfl

/-- Second coordinate of `x ^ n` in `KrasnerProd R S`. -/
@[simp, grind =] theorem snd_pow [Monoid R] [Monoid S] (x : KrasnerProd R S) (n : ℕ) :
    (x ^ n).snd = x.snd ^ n := rfl

/-- Componentwise `CommMonoid` instance on `KrasnerProd R S`. -/
instance instCommMonoid [CommMonoid R] [CommMonoid S] : CommMonoid (KrasnerProd R S) :=
  { instMonoid, instCommSemigroup with }

/-- Componentwise `MonoidWithZero` instance on `KrasnerProd R S`. -/
instance instMonoidWithZero [MonoidWithZero R] [MonoidWithZero S] :
    MonoidWithZero (KrasnerProd R S) :=
  { instMonoid, instMulZeroClass with }

/-- Componentwise `CommMonoidWithZero` instance on `KrasnerProd R S`. -/
instance instCommMonoidWithZero [CommMonoidWithZero R] [CommMonoidWithZero S] :
    CommMonoidWithZero (KrasnerProd R S) :=
  { instCommMonoid, instMulZeroClass with }

end Multiplicative

section Hyperstructure
variable {R S : Type*}

/-- Cartesian product of two `Polygroup`s is a `Polygroup`. -/
instance instPolygroup [Polygroup R] [Polygroup S] : Polygroup (KrasnerProd R S) where
  hadd_nonempty p q := by
    obtain ⟨r₁, hr₁⟩ := Polygroup.hadd_nonempty p.fst q.fst
    obtain ⟨r₂, hr₂⟩ := Polygroup.hadd_nonempty p.snd q.snd
    exact ⟨⟨r₁, r₂⟩, hr₁, hr₂⟩
  hadd_assoc a b c := by
    ext z
    simp only [mem_haddRight_iff, mem_haddLeft_iff, mem_hadd_iff]
    constructor
    · rintro ⟨u, ⟨hu₁, hu₂⟩, hz₁, hz₂⟩
      have hfst : z.fst ∈ haddRight (HyperAdd.hadd a.fst b.fst) c.fst :=
        mem_haddRight_iff.mpr ⟨u.fst, hu₁, hz₁⟩
      have hsnd : z.snd ∈ haddRight (HyperAdd.hadd a.snd b.snd) c.snd :=
        mem_haddRight_iff.mpr ⟨u.snd, hu₂, hz₂⟩
      rw [Polygroup.hadd_assoc] at hfst hsnd
      rcases mem_haddLeft_iff.mp hfst with ⟨v₁, hv₁, hzv₁⟩
      rcases mem_haddLeft_iff.mp hsnd with ⟨v₂, hv₂, hzv₂⟩
      exact ⟨⟨v₁, v₂⟩, ⟨hv₁, hv₂⟩, hzv₁, hzv₂⟩
    · rintro ⟨v, ⟨hv₁, hv₂⟩, hz₁, hz₂⟩
      have hfst : z.fst ∈ haddLeft a.fst (HyperAdd.hadd b.fst c.fst) :=
        mem_haddLeft_iff.mpr ⟨v.fst, hv₁, hz₁⟩
      have hsnd : z.snd ∈ haddLeft a.snd (HyperAdd.hadd b.snd c.snd) :=
        mem_haddLeft_iff.mpr ⟨v.snd, hv₂, hz₂⟩
      rw [← Polygroup.hadd_assoc] at hfst hsnd
      rcases mem_haddRight_iff.mp hfst with ⟨u₁, hu₁, hzu₁⟩
      rcases mem_haddRight_iff.mp hsnd with ⟨u₂, hu₂, hzu₂⟩
      exact ⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, hzu₁, hzu₂⟩
  zero_hadd x := by ext z; simp [KrasnerProd.ext_iff]
  hadd_zero x := by ext z; simp [KrasnerProd.ext_iff]
  mem_hadd_rev {x y z} hz := by
    rw [mem_hadd_iff] at hz
    have h1 := Polygroup.mem_hadd_rev hz.1
    have h2 := Polygroup.mem_hadd_rev hz.2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- Cartesian product of two `AddCanonicalHypergroup`s is an `AddCanonicalHypergroup`. -/
instance instAddCanonicalHypergroup [AddCanonicalHypergroup R] [AddCanonicalHypergroup S] :
    AddCanonicalHypergroup (KrasnerProd R S) where
  hadd_comm x y := by
    ext z
    simp only [mem_hadd_iff]
    rw [AddCanonicalHypergroup.hadd_comm x.fst y.fst,
      AddCanonicalHypergroup.hadd_comm x.snd y.snd]

/-- Cartesian product of two `NonUnitalKrasnerHyperring`s is a `NonUnitalKrasnerHyperring`. -/
instance instNonUnitalKrasnerHyperring [NonUnitalKrasnerHyperring R] [NonUnitalKrasnerHyperring S] :
    NonUnitalKrasnerHyperring (KrasnerProd R S) where
  mul_hadd x y z := by
    ext w
    simp only [Set.mem_image, mem_hadd_iff, fst_mul, snd_mul]
    constructor
    · rintro ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
      rw [← NonUnitalKrasnerHyperring.mul_hadd, ← NonUnitalKrasnerHyperring.mul_hadd]
      exact ⟨⟨u.fst, hu₁, rfl⟩, ⟨u.snd, hu₂, rfl⟩⟩
    · rintro ⟨hw₁, hw₂⟩
      rw [← NonUnitalKrasnerHyperring.mul_hadd] at hw₁ hw₂
      rcases hw₁ with ⟨u₁, hu₁, hw₁⟩
      rcases hw₂ with ⟨u₂, hu₂, hw₂⟩
      exact ⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, KrasnerProd.ext hw₁ hw₂⟩
  hadd_mul x y z := by
    ext w
    simp only [Set.mem_image, mem_hadd_iff, fst_mul, snd_mul]
    constructor
    · rintro ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
      rw [← NonUnitalKrasnerHyperring.hadd_mul, ← NonUnitalKrasnerHyperring.hadd_mul]
      exact ⟨⟨u.fst, hu₁, rfl⟩, ⟨u.snd, hu₂, rfl⟩⟩
    · rintro ⟨hw₁, hw₂⟩
      rw [← NonUnitalKrasnerHyperring.hadd_mul] at hw₁ hw₂
      rcases hw₁ with ⟨u₁, hu₁, hw₁⟩
      rcases hw₂ with ⟨u₂, hu₂, hw₂⟩
      exact ⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, KrasnerProd.ext hw₁ hw₂⟩

/-- Cartesian product of two unital `KrasnerHyperring`s is a unital `KrasnerHyperring`. -/
instance instKrasnerHyperring [KrasnerHyperring R] [KrasnerHyperring S] :
    KrasnerHyperring (KrasnerProd R S) :=
  { instNonUnitalKrasnerHyperring, instMonoidWithZero with }

/-- Cartesian product of two `CommKrasnerHyperring`s is a `CommKrasnerHyperring`. -/
instance instCommKrasnerHyperring [CommKrasnerHyperring R] [CommKrasnerHyperring S] :
    CommKrasnerHyperring (KrasnerProd R S) :=
  { instKrasnerHyperring, instCommMonoidWithZero with }

end Hyperstructure

/-! ### Section 5: Bundled Coordinate Projection Homomorphisms -/

section Projections
variable {R S : Type*}

/-- First coordinate projection sends hyperaddition `x + y` onto `x.fst + y.fst` whenever
hyperaddition on `S` is total (`AddMartyHypergroup S`). -/
theorem image_fst_hadd [HyperAdd R] [AddMartyHypergroup S] (x y : KrasnerProd R S) :
    KrasnerProd.fst '' HyperAdd.hadd x y = HyperAdd.hadd x.fst y.fst := by
  ext z
  simp only [Set.mem_image, mem_hadd_iff]
  refine ⟨fun ⟨r, hr, hrz⟩ ↦ hrz ▸ hr.1, fun hz ↦ ?_⟩
  obtain ⟨w, hw⟩ := AddMartyHypergroup.hadd_nonempty x.snd y.snd
  exact ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩

/-- First coordinate projection `KrasnerProd R S → R` as a good `HypergroupHom` whenever
hyperaddition on `S` is total (`AddMartyHypergroup S`). -/
def fstAddHom [HyperAdd R] [Zero R] [AddMartyHypergroup S] [Zero S] :
    HypergroupHom (KrasnerProd R S) R where
  toFun := KrasnerProd.fst
  map_zero' := rfl
  image_hadd' := image_fst_hadd

/-- Definitional unfolding of `KrasnerProd.fstAddHom`. -/
lemma fstAddHom_def [HyperAdd R] [Zero R] [AddMartyHypergroup S] [Zero S] :
    (fstAddHom : HypergroupHom (KrasnerProd R S) R) =
      ⟨KrasnerProd.fst, rfl, image_fst_hadd⟩ := rfl

/-- Evaluation of `KrasnerProd.fstAddHom`. -/
@[simp, grind =] theorem fstAddHom_apply [HyperAdd R] [Zero R] [AddMartyHypergroup S] [Zero S]
    (p : KrasnerProd R S) : fstAddHom p = p.fst := rfl

/-- `KrasnerProd.fstAddHom` is surjective. -/
theorem fstAddHom_surjective [HyperAdd R] [Zero R] [AddMartyHypergroup S] [Zero S] :
    Function.Surjective (fstAddHom : KrasnerProd R S → R) :=
  fun r ↦ ⟨⟨r, 0⟩, rfl⟩

/-- Second coordinate projection sends hyperaddition `x + y` onto `x.snd + y.snd` whenever
hyperaddition on `R` is total (`AddMartyHypergroup R`). -/
theorem image_snd_hadd [AddMartyHypergroup R] [HyperAdd S] (x y : KrasnerProd R S) :
    KrasnerProd.snd '' HyperAdd.hadd x y = HyperAdd.hadd x.snd y.snd := by
  ext z
  simp only [Set.mem_image, mem_hadd_iff]
  refine ⟨fun ⟨r, hr, hrz⟩ ↦ hrz ▸ hr.2, fun hz ↦ ?_⟩
  obtain ⟨w, hw⟩ := AddMartyHypergroup.hadd_nonempty x.fst y.fst
  exact ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩

/-- Second coordinate projection `KrasnerProd R S → S` as a good `HypergroupHom` whenever
hyperaddition on `R` is total (`AddMartyHypergroup R`). -/
def sndAddHom [AddMartyHypergroup R] [Zero R] [HyperAdd S] [Zero S] :
    HypergroupHom (KrasnerProd R S) S where
  toFun := KrasnerProd.snd
  map_zero' := rfl
  image_hadd' := image_snd_hadd

/-- Definitional unfolding of `KrasnerProd.sndAddHom`. -/
lemma sndAddHom_def [AddMartyHypergroup R] [Zero R] [HyperAdd S] [Zero S] :
    (sndAddHom : HypergroupHom (KrasnerProd R S) S) =
      ⟨KrasnerProd.snd, rfl, image_snd_hadd⟩ := rfl

/-- Evaluation of `KrasnerProd.sndAddHom`. -/
@[simp, grind =] theorem sndAddHom_apply [AddMartyHypergroup R] [Zero R] [HyperAdd S] [Zero S]
    (p : KrasnerProd R S) : sndAddHom p = p.snd := rfl

/-- `KrasnerProd.sndAddHom` is surjective. -/
theorem sndAddHom_surjective [AddMartyHypergroup R] [Zero R] [HyperAdd S] [Zero S] :
    Function.Surjective (sndAddHom : KrasnerProd R S → S) :=
  fun s ↦ ⟨⟨0, s⟩, rfl⟩

/-- First coordinate projection `KrasnerProd R S → R` as a good `KrasnerHom` whenever
hyperaddition on `S` is total (`AddMartyHypergroup S`). -/
def fstHom [HyperAdd R] [Zero R] [Mul R] [AddMartyHypergroup S] [Zero S] [Mul S] :
    KrasnerHom (KrasnerProd R S) R where
  toHypergroupHom := fstAddHom
  map_mul' _ _ := rfl

/-- Definitional unfolding of `KrasnerProd.fstHom`. -/
lemma fstHom_def [HyperAdd R] [Zero R] [Mul R] [AddMartyHypergroup S] [Zero S] [Mul S] :
    (fstHom : KrasnerHom (KrasnerProd R S) R) = ⟨fstAddHom, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of `KrasnerProd.fstHom`. -/
@[simp, grind =] theorem fstHom_apply [HyperAdd R] [Zero R] [Mul R] [AddMartyHypergroup S]
    [Zero S] [Mul S] (p : KrasnerProd R S) : fstHom p = p.fst := rfl

/-- `KrasnerProd.fstHom` preserves `1`. -/
theorem fstHom_one [HyperAdd R] [Zero R] [Mul R] [One R] [AddMartyHypergroup S] [Zero S] [Mul S]
    [One S] : fstHom (1 : KrasnerProd R S) = 1 := rfl

/-- `KrasnerProd.fstHom` is surjective. -/
theorem fstHom_surjective [HyperAdd R] [Zero R] [Mul R] [AddMartyHypergroup S] [Zero S] [Mul S] :
    Function.Surjective (fstHom : KrasnerProd R S → R) :=
  fun r ↦ ⟨⟨r, 0⟩, rfl⟩

/-- Second coordinate projection `KrasnerProd R S → S` as a good `KrasnerHom` whenever
hyperaddition on `R` is total (`AddMartyHypergroup R`). -/
def sndHom [AddMartyHypergroup R] [Zero R] [Mul R] [HyperAdd S] [Zero S] [Mul S] :
    KrasnerHom (KrasnerProd R S) S where
  toHypergroupHom := sndAddHom
  map_mul' _ _ := rfl

/-- Definitional unfolding of `KrasnerProd.sndHom`. -/
lemma sndHom_def [AddMartyHypergroup R] [Zero R] [Mul R] [HyperAdd S] [Zero S] [Mul S] :
    (sndHom : KrasnerHom (KrasnerProd R S) S) = ⟨sndAddHom, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of `KrasnerProd.sndHom`. -/
@[simp, grind =] theorem sndHom_apply [AddMartyHypergroup R] [Zero R] [Mul R] [HyperAdd S]
    [Zero S] [Mul S] (p : KrasnerProd R S) : sndHom p = p.snd := rfl

/-- `KrasnerProd.sndHom` preserves `1`. -/
theorem sndHom_one [AddMartyHypergroup R] [Zero R] [Mul R] [One R] [HyperAdd S] [Zero S] [Mul S]
    [One S] : sndHom (1 : KrasnerProd R S) = 1 := rfl

/-- `KrasnerProd.sndHom` is surjective. -/
theorem sndHom_surjective [AddMartyHypergroup R] [Zero R] [Mul R] [HyperAdd S] [Zero S] [Mul S] :
    Function.Surjective (sndHom : KrasnerProd R S → S) :=
  fun s ↦ ⟨⟨0, s⟩, rfl⟩

end Projections

/-! ### Section 6: Zero-Divisor Obstruction and Non-Hyperfield Theorems -/

section Obstruction
variable {R S : Type*}

/-- Canonical zero-divisor product `⟨1, 0⟩ * ⟨0, 1⟩ = 0` in `KrasnerProd R S`. -/
theorem mul_one_zero_zero_one [MulZeroClass R] [One R] [MulZeroClass S] [One S] :
    (⟨1, 0⟩ : KrasnerProd R S) * ⟨0, 1⟩ = 0 := by
  ext <;> simp

/-- When `R` is nontrivial, `⟨1, 0⟩ ≠ 0` in `KrasnerProd R S`. -/
theorem one_zero_ne_zero [MulZeroOneClass R] [Zero S] [Nontrivial R] :
    (⟨1, 0⟩ : KrasnerProd R S) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg fst h)

/-- When `S` is nontrivial, `⟨0, 1⟩ ≠ 0` in `KrasnerProd R S`. -/
theorem zero_one_ne_zero [Zero R] [MulZeroOneClass S] [Nontrivial S] :
    (⟨0, 1⟩ : KrasnerProd R S) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg snd h)

/-- Any product of two nontrivial `MulZeroOneClass` carriers (in particular, two nontrivial
Krasner hyperrings) possesses nonzero elements multiplying to `0`. -/
theorem exists_mul_eq_zero [MulZeroOneClass R] [MulZeroOneClass S] [Nontrivial R] [Nontrivial S] :
    ∃ x y : KrasnerProd R S, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 :=
  ⟨⟨1, 0⟩, ⟨0, 1⟩, one_zero_ne_zero, zero_one_ne_zero, mul_one_zero_zero_one⟩

/-- Any product of two nontrivial `MulZeroOneClass` carriers fails `NoZeroDivisors`. -/
theorem not_noZeroDivisors [MulZeroOneClass R] [MulZeroOneClass S] [Nontrivial R] [Nontrivial S] :
    ¬ NoZeroDivisors (KrasnerProd R S) := by
  intro h
  have hz := h.eq_zero_or_eq_zero_of_mul_eq_zero (mul_one_zero_zero_one (R := R) (S := S))
  exact hz.elim one_zero_ne_zero zero_one_ne_zero

/-- The nonzero subset `{p : KrasnerProd R S | p ≠ 0}` is not closed under multiplication whenever
`R` and `S` are nontrivial `MulZeroOneClass` carriers. -/
theorem not_mul_closed_ne_zero [MulZeroOneClass R] [MulZeroOneClass S]
    [Nontrivial R] [Nontrivial S] :
    ¬ ∀ x ∈ ({p : KrasnerProd R S | p ≠ 0} : Set (KrasnerProd R S)),
      ∀ y ∈ ({p : KrasnerProd R S | p ≠ 0} : Set (KrasnerProd R S)),
        x * y ∈ ({p : KrasnerProd R S | p ≠ 0} : Set (KrasnerProd R S)) := by
  intro h
  have hmem := h ⟨1, 0⟩ one_zero_ne_zero ⟨0, 1⟩ zero_one_ne_zero
  rw [mul_one_zero_zero_one] at hmem
  exact hmem rfl

/-- The element `⟨1, 0⟩ : KrasnerProd R S` admits no right multiplicative inverse whenever `S` is
nontrivial. -/
theorem not_exists_mul_inv_one_zero [MulZeroOneClass R] [MulZeroOneClass S] [Nontrivial S] :
    ¬ ∃ y : KrasnerProd R S, (⟨1, 0⟩ : KrasnerProd R S) * y = 1 := by
  rintro ⟨y, hy⟩
  have hsnd : (0 : S) * y.snd = 1 := congrArg snd hy
  rw [zero_mul] at hsnd
  exact zero_ne_one hsnd

private lemma false_of_groupWithZero_eq [MulZeroOneClass R] [MulZeroOneClass S]
    [Nontrivial R] [Nontrivial S] (h : GroupWithZero (KrasnerProd R S))
    (hmul : h.toMulZeroClass.toMul = instMul)
    (hzero : h.toMulZeroClass.toZero = instZero)
    (hone : h.toMulOneClass.toOne = instOne) : False := by
  have hne : (⟨1, 0⟩ : KrasnerProd R S) ≠ (@Zero.zero _ h.toMulZeroClass.toZero) := by
    rw [hzero]
    exact one_zero_ne_zero
  have hinv : (@Mul.mul _ h.toMulZeroClass.toMul) (⟨1, 0⟩ : KrasnerProd R S)
      (@Inv.inv _ h.toDivInvMonoid.toInv ⟨1, 0⟩) = (@One.one _ h.toMulOneClass.toOne) :=
    @mul_inv_cancel₀ _ h ⟨1, 0⟩ hne
  rw [hmul, hone] at hinv
  exact not_exists_mul_inv_one_zero ⟨@Inv.inv _ h.toDivInvMonoid.toInv ⟨1, 0⟩, hinv⟩

/-- The product multiplication on `KrasnerProd R S` cannot be extended to a `CommGroupWithZero`
whenever `R` and `S` are nontrivial `CommMonoidWithZero` carriers. -/
theorem not_exists_commGroupWithZero [CommMonoidWithZero R] [CommMonoidWithZero S]
    [Nontrivial R] [Nontrivial S] :
    ¬ ∃ h : CommGroupWithZero (KrasnerProd R S),
      h.toCommMonoidWithZero = instCommMonoidWithZero := by
  rintro ⟨h, hh⟩
  exact false_of_groupWithZero_eq h.toGroupWithZero
    (congrArg (fun m : CommMonoidWithZero (KrasnerProd R S) ↦ m.toMulZeroClass.toMul) hh)
    (congrArg (fun m : CommMonoidWithZero (KrasnerProd R S) ↦ m.toMulZeroClass.toZero) hh)
    (congrArg (fun m : CommMonoidWithZero (KrasnerProd R S) ↦ m.toMulOneClass.toOne) hh)

/-- Any `KrasnerHyperfield` structure on `KrasnerProd R S` whose `mul`, `zero`, and `one` agree
with the componentwise product operations yields `False` whenever `R` and `S` are nontrivial. -/
theorem false_of_krasnerHyperfield [MulZeroOneClass R] [MulZeroOneClass S]
    [Nontrivial R] [Nontrivial S] (h : KrasnerHyperfield (KrasnerProd R S))
    (hmul : h.toMulZeroClass.toMul = instMul)
    (hzero : h.toMulZeroClass.toZero = instZero)
    (hone : h.toMulOneClass.toOne = instOne) : False :=
  false_of_groupWithZero_eq h.toGroupWithZero hmul hzero hone

/-- Any `KrasnerHyperfield` structure on `KrasnerProd R S` whose `CommKrasnerHyperring` instance
agrees with the product `CommKrasnerHyperring` yields `False` whenever `R` and `S` are
nontrivial. -/
theorem not_krasnerHyperfield [CommKrasnerHyperring R] [CommKrasnerHyperring S]
    [Nontrivial R] [Nontrivial S] (h : KrasnerHyperfield (KrasnerProd R S))
    (hcr : h.toCommKrasnerHyperring = instCommKrasnerHyperring) : False :=
  false_of_krasnerHyperfield h
    (congrArg (fun c : CommKrasnerHyperring (KrasnerProd R S) ↦ c.toMulZeroClass.toMul) hcr)
    (congrArg (fun c : CommKrasnerHyperring (KrasnerProd R S) ↦ c.toMulZeroClass.toZero) hcr)
    (congrArg (fun c : CommKrasnerHyperring (KrasnerProd R S) ↦ c.toMulOneClass.toOne) hcr)

/-- No `KrasnerHyperfield` structure on `KrasnerProd R S` can extend the canonical product
`CommKrasnerHyperring` structure when `R` and `S` are nontrivial. -/
theorem isEmpty_krasnerHyperfield [CommKrasnerHyperring R] [CommKrasnerHyperring S]
    [Nontrivial R] [Nontrivial S] :
    IsEmpty {h : KrasnerHyperfield (KrasnerProd R S) //
      h.toCommKrasnerHyperring = instCommKrasnerHyperring} :=
  ⟨fun ⟨h, hh⟩ ↦ not_krasnerHyperfield h hh⟩

end Obstruction
end KrasnerProd

/-! ### Section 7: Concrete Finite 6-Element Witness (`ZMod 2 × ZMod 3`) -/

section Witness

/-- The concrete product `KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))` has
cardinality `6`. -/
theorem krasnerProd_discreteHyper_zmod_two_three_card :
    Fintype.card (KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))) = 6 := by
  rw [KrasnerProd.card_eq_mul, DiscreteHyper.card_eq, DiscreteHyper.card_eq, ZMod.card, ZMod.card]

/-- Explicit zero-divisor multiplication `⟨1, 0⟩ * ⟨0, 1⟩ = 0` in the `6`-element commutative
Krasner hyperring `KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))`. -/
theorem krasnerProd_discreteHyper_zmod_two_three_mul_eq_zero :
    (⟨1, 0⟩ : KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))) * ⟨0, 1⟩ = 0 :=
  KrasnerProd.mul_one_zero_zero_one

/-- Nontrivial finite witness: there exists a `6`-element commutative Krasner hyperring failing
`NoZeroDivisors` and admitting no `KrasnerHyperfield` extension, with explicit nonzero zero
divisors `x * y = 0`. -/
theorem exists_finite_commKrasnerHyperring_zeroDivisors :
    ∃ (R : Type) (_ : Fintype R) (hR : CommKrasnerHyperring R),
      Fintype.card R = 6 ∧ ¬ NoZeroDivisors R ∧
        IsEmpty {h : KrasnerHyperfield R // h.toCommKrasnerHyperring = hR} ∧
        ∃ x y : R, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 := by
  let P := KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))
  have h10 : (⟨1, 0⟩ : P) ≠ 0 := KrasnerProd.one_zero_ne_zero
  have h01 : (⟨0, 1⟩ : P) ≠ 0 := KrasnerProd.zero_one_ne_zero
  exact ⟨P, inferInstance, inferInstance, krasnerProd_discreteHyper_zmod_two_three_card,
    KrasnerProd.not_noZeroDivisors, KrasnerProd.isEmpty_krasnerHyperfield, ⟨1, 0⟩, ⟨0, 1⟩,
    h10, h01, krasnerProd_discreteHyper_zmod_two_three_mul_eq_zero⟩

end Witness

end
