module

public import PaperLib.Algebra.NonAssoc.Malcev.Sagle
public import PaperLib.Algebra.NonAssociative.Alternative

/-!
# Malcev–Bruck–Kleinfeld Commutator Algebras and Concrete Witnesses

Alternative commutator algebras and concrete witnesses separating Lie, Malcev, and general
anticommutative algebras over arbitrary commutative rings:

1. **Malcev–Bruck–Kleinfeld commutator theorem**: on any non-unital alternative ring `A` of
   arbitrary characteristic, Kleinfeld's identities
   `[x * x, y, z] = x * [x, y, z] + [x, y, z] * x` and
   `[x, y, x * z - z * x] = [x, y, z] * x - x * [x, y, z]`, the Bruck–Kleinfeld formula
   `malcevJacobian x y z = (6 : ℕ) • associator x y z` on `AltMalcev A`, and characteristic-free
   `MalcevRing (AltMalcev A)`, `MalcevAlgebra R (AltMalcev A)`, `SatisfiesSagle (AltMalcev A)`, and
   `sagleInnerDer` derivation membership.
2. **Characteristic-6 collapse**: collapse of `AltMalcev A` to a `LieRing` whenever
   `(6 : ℕ) • u = 0` for all `u : A`, specializing to `CharP B 2`, `CharP B 3`, and `CharP B 6`.
3. **Split octonion Malcev witness and four-dimensional non-Malcev witness**: non-Lie Malcev
   witness on `AltMalcev (TauCeti.Octonion R)` whenever `(6 : R) ≠ 0` (including `ℤ` and `ℚ`), and
   a four-dimensional anticommutative `R`-algebra `NonMalcevWitness R` (`⁅x, x⁆ = 0`) violating
   both Malcev's identity and Sagle's identity over every nontrivial commutative ring `R`.

## Main declarations

- `associator_mul_self_left`, `associator_mul_self_right_inner`, `associator_commutator_right`
- `AltMalcev`, `AltMalcev.malcevJacobian_eq_six_nsmul_associator`, `AltMalcev.instMalcevRing`,
  `AltMalcev.instMalcevAlgebra`, `AltMalcev.satisfiesSagle`,
  `AltMalcev.sagleInnerDer_mem_derivationLieAlgebra`
- `AltMalcev.toLieRingOfSixNsmulEqZero`, `AltMalcev.toLieRingOfCharTwo`,
  `AltMalcev.toLieRingOfCharThree`, `AltMalcev.toLieRingOfCharSix`
- `TauCeti.Octonion.instMalcevAlgebra`, `TauCeti.Octonion.exists_malcevJacobian_ne_zero`,
  `TauCeti.Octonion.not_leibniz_lie`, `TauCeti.Octonion.exists_malcevJacobian_ne_zero_int`,
  `TauCeti.Octonion.exists_malcevJacobian_ne_zero_rat`
- `NonMalcevWitness`, `NonMalcevWitness.lie_self`, `NonMalcevWitness.malcevJacobian_basisVec_ne`,
  `NonMalcevWitness.not_malcev_jacobi`, `NonMalcevWitness.not_satisfiesSagle`

## References

* Nassim Athmouni, *Explicit Baker--Campbell--Hausdorff Radii in Special Banach--Malcev Algebras
  of Shifts*, arXiv:2511.06357 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

/-! ### 1. Malcev–Bruck–Kleinfeld commutator theorem for alternative rings -/

section BruckKleinfeld

variable {A : Type*} [NonUnitalNonAssocRing A]

private lemma commutator_jacobian_eq_associator_sum (x y z : A) :
    ((x * y - y * x) * z - z * (x * y - y * x)) +
      ((y * z - z * y) * x - x * (y * z - z * y)) +
      ((z * x - x * z) * y - y * (z * x - x * z)) =
      associator x y z + associator y z x + associator z x y -
        associator y x z - associator x z y - associator z y x := by
  simp only [associator_apply, sub_mul, mul_sub]; abel

section IsAlternative

variable [IsAlternative A]

/-- **Kleinfeld's square-associator formula** in any non-unital alternative ring (characteristic-
free): `[x * x, y, z] = x * [x, y, z] + [x, y, z] * x`. -/
theorem associator_mul_self_left (x y z : A) :
    associator (x * x) y z = x * associator x y z + associator x y z * x := by
  have h : x * associator x y z = associator (x * x) y z - associator x y z * x := by
    calc
      x * associator x y z = associator x y (z * x) := (associator_mul_right_self x y z).symm
      _ = associator y (z * x) x := (associator_cycle_left x y (z * x)).symm
      _ = associator y z (x * x) - associator y z x * x := associator_mul_middle_right x y z
      _ = associator (x * x) y z - associator x y z * x := by
        rw [associator_cycle_right y z (x * x), associator_cycle_left x y z]
  rw [h]; abel

/-- Right-hand counterpart `[x, y, x * z] = [x, y, z] * x` in any non-unital alternative ring. -/
theorem associator_mul_self_right_inner (x y z : A) :
    associator x y (x * z) = associator x y z * x := by
  rw [associator_mul_right_eq_mul_middle, associator_mul_middle_left, associator_mul_self_left]
  abel

/-- **Kleinfeld's commutator-associator identity** in any non-unital alternative ring
(characteristic-free): `[x, y, x * z - z * x] = [x, y, z] * x - x * [x, y, z]`. -/
theorem associator_commutator_right (x y z : A) :
    associator x y (x * z - z * x) = associator x y z * x - x * associator x y z := by
  have hsub : associator x y (x * z - z * x) =
      associator x y (x * z) - associator x y (z * x) := by
    simp only [associator_apply, mul_sub]; abel
  rw [hsub, associator_mul_self_right_inner, associator_mul_right_self]

end IsAlternative

end BruckKleinfeld

/-- Type wrapper equipping a non-unital nonassociative ring `A` (in particular an alternative ring
or `R`-algebra) with its commutator bracket `⁅x, y⁆ = x * y - y * x` as a Malcev ring / algebra. -/
def AltMalcev (A : Type v) : Type v := A

namespace AltMalcev

/-- Wraps an element of `A` into `AltMalcev A`. -/
def of {A : Type v} (x : A) : AltMalcev A := x

/-- Extracts the underlying element of `A` from `AltMalcev A`. -/
def toRing {A : Type v} (x : AltMalcev A) : A := x

/-- Unwrapping after wrapping in `AltMalcev A` is the identity. -/
@[simp] theorem toRing_of {A : Type v} (x : A) : toRing (of x) = x := rfl

/-- Wrapping after unwrapping in `AltMalcev A` is the identity. -/
@[simp] theorem of_toRing {A : Type v} (x : AltMalcev A) : of (toRing x) = x := rfl

/-- `Nonempty` instance on `AltMalcev A`. -/
instance instNonempty {A : Type v} [Nonempty A] : Nonempty (AltMalcev A) := ‹Nonempty A›

/-- `Nontrivial` instance on `AltMalcev A`. -/
instance instNontrivial {A : Type v} [Nontrivial A] : Nontrivial (AltMalcev A) := ‹Nontrivial A›

/-- `Inhabited` instance on `AltMalcev A`. -/
instance instInhabited {A : Type v} [Inhabited A] : Inhabited (AltMalcev A) := ‹Inhabited A›

/-- Underlying `AddCommGroup` structure on `AltMalcev A`. -/
instance instAddCommGroup {A : Type v} [AddCommGroup A] : AddCommGroup (AltMalcev A) :=
  inferInstanceAs (AddCommGroup A)

/-- Commutator bracket `⁅x, y⁆ = x * y - y * x` on `AltMalcev A`. -/
instance instBracket {A : Type v} [NonUnitalNonAssocRing A] :
    Bracket (AltMalcev A) (AltMalcev A) where
  bracket x y := of (toRing x * toRing y - toRing y * toRing x)

/-- Explicit formula for the commutator bracket on `AltMalcev A`. -/
@[simp, grind =] theorem lie_def {A : Type v} [NonUnitalNonAssocRing A] (x y : AltMalcev A) :
    ⁅x, y⁆ = of (toRing x * toRing y - toRing y * toRing x) := rfl

/-- Wrapping `0` into `AltMalcev A`. -/
@[simp] theorem of_zero {A : Type v} [AddCommGroup A] : of (0 : A) = 0 := rfl

/-- Unwrapping `0` from `AltMalcev A`. -/
@[simp] theorem toRing_zero {A : Type v} [AddCommGroup A] : toRing (0 : AltMalcev A) = 0 := rfl

/-- Wrapping addition into `AltMalcev A`. -/
@[simp] theorem of_add {A : Type v} [AddCommGroup A] (x y : A) : of (x + y) = of x + of y := rfl

/-- Unwrapping addition from `AltMalcev A`. -/
@[simp] theorem toRing_add {A : Type v} [AddCommGroup A] (x y : AltMalcev A) :
    toRing (x + y) = toRing x + toRing y := rfl

/-- Wrapping negation into `AltMalcev A`. -/
@[simp] theorem of_neg {A : Type v} [AddCommGroup A] (x : A) : of (-x) = -of x := rfl

/-- Unwrapping negation from `AltMalcev A`. -/
@[simp] theorem toRing_neg {A : Type v} [AddCommGroup A] (x : AltMalcev A) :
    toRing (-x) = -toRing x := rfl

/-- Wrapping subtraction into `AltMalcev A`. -/
@[simp] theorem of_sub {A : Type v} [AddCommGroup A] (x y : A) : of (x - y) = of x - of y := rfl

/-- Unwrapping subtraction from `AltMalcev A`. -/
@[simp] theorem toRing_sub {A : Type v} [AddCommGroup A] (x y : AltMalcev A) :
    toRing (x - y) = toRing x - toRing y := rfl

/-- Unwrapping natural-number scalar multiplication from `AltMalcev A`. -/
@[simp] theorem toRing_nsmul {A : Type v} [AddCommGroup A] (n : ℕ) (x : AltMalcev A) :
    toRing (n • x) = n • toRing x := rfl

/-- Wrapping natural-number scalar multiplication into `AltMalcev A`. -/
@[simp] theorem of_nsmul {A : Type v} [AddCommGroup A] (n : ℕ) (x : A) :
    of (n • x) = n • of x := rfl

/-- Underlying `Module R` structure on `AltMalcev A`. -/
instance instModule {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (AltMalcev A) := inferInstanceAs (Module R A)

/-- Wrapping scalar multiplication into `AltMalcev A`. -/
@[simp] theorem of_smul {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A]
    (r : R) (x : A) : of (r • x) = r • of x := rfl

/-- Unwrapping scalar multiplication from `AltMalcev A`. -/
@[simp] theorem toRing_smul {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A]
    (r : R) (x : AltMalcev A) : toRing (r • x) = r • toRing x := rfl

/-- `IsAddTorsionFree` transfers to `AltMalcev A`. -/
instance instIsAddTorsionFree {A : Type v} [AddCommGroup A] [IsAddTorsionFree A] :
    IsAddTorsionFree (AltMalcev A) := inferInstanceAs (IsAddTorsionFree A)

section Alternative

variable {A : Type v} [NonUnitalNonAssocRing A] [IsAlternative A]

/-- **Bruck–Kleinfeld Jacobian formula**: in any non-unital alternative ring `A` of arbitrary
characteristic, the commutator Jacobian on `AltMalcev A` satisfies
`malcevJacobian x y z = (6 : ℕ) • of (associator x.toRing y.toRing z.toRing)`. -/
theorem malcevJacobian_eq_six_nsmul_associator (x y z : AltMalcev A) :
    malcevJacobian x y z = (6 : ℕ) • of (associator (toRing x) (toRing y) (toRing z)) := by
  change of (((toRing x * toRing y - toRing y * toRing x) * toRing z -
      toRing z * (toRing x * toRing y - toRing y * toRing x)) +
    ((toRing y * toRing z - toRing z * toRing y) * toRing x -
      toRing x * (toRing y * toRing z - toRing z * toRing y)) +
    ((toRing z * toRing x - toRing x * toRing z) * toRing y -
      toRing y * (toRing z * toRing x - toRing x * toRing z))) =
    of ((6 : ℕ) • associator (toRing x) (toRing y) (toRing z))
  congr 1
  rw [commutator_jacobian_eq_associator_sum,
    associator_cycle_left (toRing x) (toRing y) (toRing z),
    associator_cycle_right (toRing x) (toRing y) (toRing z),
    associator_swap_left (toRing x) (toRing y) (toRing z),
    associator_swap_right (toRing x) (toRing y) (toRing z),
    associator_swap_outer (toRing x) (toRing y) (toRing z)]
  abel

/-- **Characteristic-free Malcev commutator theorem** (Malcev–Bruck–Kleinfeld): for any non-unital
alternative ring `A` of arbitrary characteristic, `AltMalcev A` is a `MalcevRing`. -/
instance instMalcevRing : MalcevRing (AltMalcev A) where
  add_lie x y z := by
    change of ((toRing x + toRing y) * toRing z - toRing z * (toRing x + toRing y)) =
      of ((toRing x * toRing z - toRing z * toRing x) +
        (toRing y * toRing z - toRing z * toRing y))
    congr 1; simp only [add_mul, mul_add]; abel
  lie_add x y z := by
    change of (toRing x * (toRing y + toRing z) - (toRing y + toRing z) * toRing x) =
      of ((toRing x * toRing y - toRing y * toRing x) +
        (toRing x * toRing z - toRing z * toRing x))
    congr 1; simp only [add_mul, mul_add]; abel
  lie_self x := by change of (toRing x * toRing x - toRing x * toRing x) = 0; rw [sub_self, of_zero]
  malcev_jacobi x y z := by
    rw [malcevJacobian_eq_six_nsmul_associator, malcevJacobian_eq_six_nsmul_associator,
      lie_def, lie_def, toRing_of, toRing_nsmul, toRing_of]
    change of ((6 : ℕ) • associator (toRing x) (toRing y)
        (toRing x * toRing z - toRing z * toRing x)) =
      of (((6 : ℕ) • associator (toRing x) (toRing y) (toRing z)) * toRing x -
        toRing x * ((6 : ℕ) • associator (toRing x) (toRing y) (toRing z)))
    congr 1
    rw [associator_commutator_right, nsmul_sub]
    have hL : ∀ (n : ℕ) (u v : A), (n • u) * v = n • (u * v) := fun n u v ↦
      (AddMonoidHom.mulRight v).map_nsmul n u
    have hR : ∀ (n : ℕ) (u v : A), u * (n • v) = n • (u * v) := fun n u v ↦
      (AddMonoidHom.mulLeft u).map_nsmul n v
    rw [hL, hR]

/-- Every non-unital alternative `R`-algebra `A` gives rise to a `MalcevAlgebra R (AltMalcev A)`
under the commutator bracket, without characteristic assumptions. -/
instance instMalcevAlgebra {R : Type u} [CommRing R] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : MalcevAlgebra R (AltMalcev A) where
  smul_lie r x y := by
    change of ((r • toRing x) * toRing y - toRing y * (r • toRing x)) =
      of (r • (toRing x * toRing y - toRing y * toRing x))
    congr 1; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  lie_smul r x y := by
    change of (toRing x * (r • toRing y) - (r • toRing y) * toRing x) =
      of (r • (toRing x * toRing y - toRing y * toRing x))
    congr 1; rw [mul_smul_comm, smul_mul_assoc, smul_sub]

private def altSaglePiece {B : Type*} [NonUnitalNonAssocRing B] (x y z t : B) : B :=
  (2 : ℤ) • (x * (associator y z t + associator y t z)) -
    (associator x y z + associator y x z) * t +
    (2 : ℤ) • ((associator x y z + associator x z y) * t) -
    (2 : ℤ) • (associator (x * y) z t + associator (x * y) t z) -
    (associator x (y * z) t + associator (y * z) x t) +
    (2 : ℤ) • (associator x (y * z) t + associator x t (y * z)) -
    (2 : ℤ) • (associator x y (z * t) + associator y x (z * t)) +
    x * (associator y t z + associator t y z) +
    (associator x y t + associator y x t) * z +
    (2 : ℤ) • ((associator x y t + associator x t y) * z) +
    (3 : ℤ) • (associator x (y * t) z + associator (y * t) x z) -
    (3 : ℤ) • (associator x y (t * z) + associator y x (t * z)) -
    (associator x z y + associator z x y) * t +
    (associator (x * z) y t + associator y (x * z) t) -
    (2 : ℤ) • (associator (x * z) y t + associator (x * z) t y) -
    (associator x (z * y) t + associator (z * y) x t) +
    (2 : ℤ) • (associator x (z * y) t + associator x t (z * y))

private lemma altSaglePiece_eq_zero (x y z t : A) : altSaglePiece x y z t = 0 := by
  simp only [altSaglePiece, associator_add_swap_left, associator_add_swap_right,
    mul_zero, zero_mul, smul_zero, add_zero, sub_zero]

private lemma toRing_sagleDefect_eq_altSaglePiece_sum {B : Type*} [NonUnitalNonAssocRing B]
    (x y z t : AltMalcev B) :
    toRing (sagleDefect x y z t) =
      altSaglePiece (toRing x) (toRing y) (toRing z) (toRing t) +
        altSaglePiece (toRing y) (toRing z) (toRing t) (toRing x) +
        altSaglePiece (toRing z) (toRing t) (toRing x) (toRing y) +
        altSaglePiece (toRing t) (toRing x) (toRing y) (toRing z) := by
  simp only [sagleDefect_apply, lie_def, toRing_sub, toRing_add, toRing_of,
    altSaglePiece, associator_apply, mul_add, add_mul, mul_sub, sub_mul, zsmul_add, zsmul_sub]
  abel

/-- **Characteristic-free Sagle identity for alternative commutator rings**: for any non-unital
alternative ring `A` (including in characteristic `2`), `AltMalcev A` satisfies Sagle's
four-variable identity `SatisfiesSagle (AltMalcev A)`. -/
theorem satisfiesSagle : SatisfiesSagle (AltMalcev A) := fun x y z t ↦ by
  change of (toRing (sagleDefect x y z t)) = 0
  rw [toRing_sagleDefect_eq_altSaglePiece_sum, altSaglePiece_eq_zero, altSaglePiece_eq_zero,
    altSaglePiece_eq_zero, altSaglePiece_eq_zero, add_zero, add_zero, add_zero, of_zero]

/-- For any non-unital alternative `R`-algebra `A` of arbitrary characteristic, every Sagle inner
operator `sagleInnerDer R a b` belongs to the derivation Lie algebra
`TauCeti.derivationLieAlgebra R (MalcevBracketRing (AltMalcev A))`. -/
theorem sagleInnerDer_mem_derivationLieAlgebra (R : Type u) [CommRing R] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (a b : AltMalcev A) :
    sagleInnerDer R a b ∈ TauCeti.derivationLieAlgebra R (MalcevBracketRing (AltMalcev A)) :=
  sagleInnerDer_mem_derivationLieAlgebra_of_sagle R satisfiesSagle a b

/-- **Characteristic-6 collapse**: if `A` is a non-unital alternative ring satisfying
`(6 : ℕ) • u = 0` for all `u : A`, then `AltMalcev A` is a `LieRing`. -/
@[instance_reducible]
def toLieRingOfSixNsmulEqZero (h6 : ∀ u : A, (6 : ℕ) • u = 0) : LieRing (AltMalcev A) :=
  MalcevRing.toLieRingOfJacobianEqZero fun x y z ↦ by
    rw [malcevJacobian_eq_six_nsmul_associator, ← of_nsmul, h6, of_zero]

/-- In particular, any unital alternative ring `B` of characteristic `2` (`[CharP B 2]`) becomes a
`LieRing` under its commutator bracket. -/
@[instance_reducible]
def toLieRingOfCharTwo {B : Type v} [NonAssocRing B] [IsAlternative B] [CharP B 2] :
    LieRing (AltMalcev B) :=
  toLieRingOfSixNsmulEqZero fun u ↦ by
    have h6 : ((6 : ℕ) : B) = 0 := by
      change ((2 * 3 : ℕ) : B) = 0; rw [Nat.cast_mul, CharP.cast_eq_zero B 2, zero_mul]
    rw [nsmul_eq_mul, h6, zero_mul]

/-- Any unital alternative ring `B` of characteristic `3` (`[CharP B 3]`) becomes a `LieRing`
under its commutator bracket. -/
@[instance_reducible]
def toLieRingOfCharThree {B : Type v} [NonAssocRing B] [IsAlternative B] [CharP B 3] :
    LieRing (AltMalcev B) :=
  toLieRingOfSixNsmulEqZero fun u ↦ by
    have h6 : ((6 : ℕ) : B) = 0 := by
      change ((3 * 2 : ℕ) : B) = 0; rw [Nat.cast_mul, CharP.cast_eq_zero B 3, zero_mul]
    rw [nsmul_eq_mul, h6, zero_mul]

/-- Any unital alternative ring `B` of characteristic `6` (`[CharP B 6]`) becomes a `LieRing`
under its commutator bracket. -/
@[instance_reducible]
def toLieRingOfCharSix {B : Type v} [NonAssocRing B] [IsAlternative B] [CharP B 6] :
    LieRing (AltMalcev B) :=
  toLieRingOfSixNsmulEqZero fun u ↦ by rw [nsmul_eq_mul, CharP.cast_eq_zero B 6, zero_mul]

end Alternative

end AltMalcev

/-! ### 2. Split octonion Malcev witness and four-dimensional non-Malcev witness -/

section OctonionWitness

namespace TauCeti.Octonion

/-- Over any commutative ring `R`, Zorn's split octonions `TauCeti.Octonion R` form a Malcev
`R`-algebra `AltMalcev (TauCeti.Octonion R)` under the commutator bracket. -/
instance instMalcevAlgebra (R : Type u) [CommRing R] :
    MalcevAlgebra R (AltMalcev (TauCeti.Octonion R)) := AltMalcev.instMalcevAlgebra

/-- Over any commutative ring `R` in which `(6 : R) ≠ 0`, `AltMalcev (TauCeti.Octonion R)` has a
nonvanishing Jacobian triple `∃ x y z, malcevJacobian x y z ≠ 0`, so its commutator Malcev algebra
does not satisfy the Jacobi identity. -/
theorem exists_malcevJacobian_ne_zero {R : Type u} [CommRing R]
    (h6 : (6 : R) ≠ 0) :
    ∃ x y z : AltMalcev (TauCeti.Octonion R), malcevJacobian x y z ≠ 0 := by
  let x : AltMalcev (TauCeti.Octonion R) := AltMalcev.of ⟨0, 0, ![1, 0, 0], 0⟩
  let y : AltMalcev (TauCeti.Octonion R) := AltMalcev.of ⟨0, 0, 0, ![1, 0, 0]⟩
  let z : AltMalcev (TauCeti.Octonion R) := AltMalcev.of ⟨0, 0, ![0, 1, 0], 0⟩
  refine ⟨x, y, z, fun hJ ↦ h6 ?_⟩
  rw [AltMalcev.malcevJacobian_eq_six_nsmul_associator, ← AltMalcev.of_nsmul,
    ← Nat.cast_smul_eq_nsmul R 6] at hJ
  have hassoc : (associator (AltMalcev.toRing x) (AltMalcev.toRing y) (AltMalcev.toRing z)).v 1 =
      (1 : R) := by
    simp only [x, y, z, AltMalcev.toRing_of, associator_apply, TauCeti.Octonion.sub_v,
      TauCeti.Octonion.mul_v, TauCeti.Octonion.mul_a, TauCeti.Octonion.mul_b,
      TauCeti.Octonion.mul_w, mul_zero, Matrix.dotProduct_cons, Matrix.head_cons, Matrix.tail_cons,
      Matrix.dotProduct_of_isEmpty, mul_one, add_zero, zero_add, one_smul, zero_smul, smul_zero,
      Pi.zero_apply, LinearMap.zero_apply, map_zero, sub_zero, Pi.sub_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]
  have hv := congrArg (fun w : TauCeti.Octonion R ↦ w.v 1) (congrArg AltMalcev.toRing hJ)
  simpa only [AltMalcev.toRing_of, AltMalcev.toRing_zero, TauCeti.Octonion.smul_v,
    TauCeti.Octonion.zero_v, Pi.smul_apply, Pi.zero_apply, hassoc, smul_eq_mul, mul_one,
    Nat.cast_ofNat] using hv

/-- Over any commutative ring `R` with `(6 : R) ≠ 0`, `AltMalcev (TauCeti.Octonion R)` fails the
left Leibniz / Jacobi identity. -/
theorem not_leibniz_lie {R : Type u} [CommRing R] (h6 : (6 : R) ≠ 0) :
    ¬ ∀ x y z : AltMalcev (TauCeti.Octonion R), ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  rw [MalcevRing.leibniz_lie_iff_malcevJacobian_eq_zero]
  obtain ⟨x, y, z, hne⟩ := exists_malcevJacobian_ne_zero h6
  exact fun hall ↦ hne (hall x y z)

/-- Over `ℤ`, Zorn's split octonion commutator algebra `AltMalcev (TauCeti.Octonion ℤ)` is a
non-Lie Malcev ring (`∃ x y z, malcevJacobian x y z ≠ 0`). -/
theorem exists_malcevJacobian_ne_zero_int :
    ∃ x y z : AltMalcev (TauCeti.Octonion ℤ), malcevJacobian x y z ≠ 0 :=
  exists_malcevJacobian_ne_zero (by decide : (6 : ℤ) ≠ 0)

/-- Over `ℚ`, Zorn's split octonion commutator algebra `AltMalcev (TauCeti.Octonion ℚ)` is a
non-Lie Malcev `ℚ`-algebra (`∃ x y z, malcevJacobian x y z ≠ 0`). -/
theorem exists_malcevJacobian_ne_zero_rat :
    ∃ x y z : AltMalcev (TauCeti.Octonion ℚ), malcevJacobian x y z ≠ 0 :=
  exists_malcevJacobian_ne_zero (by norm_num : (6 : ℚ) ≠ 0)

end TauCeti.Octonion

end OctonionWitness

section NonMalcevWitness

/-- Four-coordinate `R`-module `Fin 4 → R` equipped with the unique skew-symmetric `R`-bilinear
bracket satisfying `⁅e₀, e₂⁆ = e₂`, `⁅e₁, e₂⁆ = e₃`, and `0` on all other unordered basis pairs,
serving as a canonical anticommutative algebra that is not a Malcev ring over any nontrivial
commutative ring `R`. -/
@[ext] structure NonMalcevWitness (R : Type u) where
  /-- Coordinate function `Fin 4 → R` of an element of `NonMalcevWitness R`. -/
  coord : Fin 4 → R

namespace NonMalcevWitness

variable {R : Type u}

/-- Zero element of `NonMalcevWitness R`. -/
instance instZero [Zero R] : Zero (NonMalcevWitness R) := ⟨⟨0⟩⟩

/-- Coordinate `i` of `0` in `NonMalcevWitness R`. -/
@[simp, grind =] theorem zero_coord [Zero R] (i : Fin 4) : (0 : NonMalcevWitness R).coord i = 0 :=
  rfl

/-- Default inhabited witness `0` on `NonMalcevWitness R`. -/
instance instInhabited [Zero R] : Inhabited (NonMalcevWitness R) := ⟨0⟩

/-- Coordinatewise addition on `NonMalcevWitness R`. -/
instance instAdd [Add R] : Add (NonMalcevWitness R) := ⟨fun x y ↦ ⟨x.coord + y.coord⟩⟩

/-- Coordinate `i` of a sum in `NonMalcevWitness R`. -/
@[simp, grind =] theorem add_coord [Add R] (x y : NonMalcevWitness R) (i : Fin 4) :
    (x + y).coord i = x.coord i + y.coord i := rfl

/-- Coordinatewise negation on `NonMalcevWitness R`. -/
instance instNeg [Neg R] : Neg (NonMalcevWitness R) := ⟨fun x ↦ ⟨-x.coord⟩⟩

/-- Coordinate `i` of a negation in `NonMalcevWitness R`. -/
@[simp, grind =] theorem neg_coord [Neg R] (x : NonMalcevWitness R) (i : Fin 4) :
    (-x).coord i = -x.coord i := rfl

/-- Coordinatewise subtraction on `NonMalcevWitness R`. -/
instance instSub [Sub R] : Sub (NonMalcevWitness R) := ⟨fun x y ↦ ⟨x.coord - y.coord⟩⟩

/-- Coordinate `i` of a difference in `NonMalcevWitness R`. -/
@[simp, grind =] theorem sub_coord [Sub R] (x y : NonMalcevWitness R) (i : Fin 4) :
    (x - y).coord i = x.coord i - y.coord i := rfl

/-- Coordinatewise scalar action on `NonMalcevWitness R`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (NonMalcevWitness R) := ⟨fun s x ↦ ⟨s • x.coord⟩⟩

/-- Coordinate `i` of a scalar multiple in `NonMalcevWitness R`. -/
@[simp, grind =] theorem smul_coord {S : Type*} [SMul S R] (s : S) (x : NonMalcevWitness R)
    (i : Fin 4) : (s • x).coord i = s • x.coord i := rfl

/-- Coordinatewise `AddCommGroup` structure on `NonMalcevWitness R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (NonMalcevWitness R) :=
  Function.Injective.addCommGroup NonMalcevWitness.coord
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg NonMalcevWitness.mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Coordinatewise `Module R` structure on `NonMalcevWitness R`. -/
instance instModule [CommRing R] : Module R (NonMalcevWitness R) :=
  Function.Injective.module R ⟨⟨NonMalcevWitness.coord, rfl⟩, fun _ _ ↦ rfl⟩
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg NonMalcevWitness.mk h) fun _ _ ↦ rfl

/-- `NonMalcevWitness R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Zero R] [Nontrivial R] : Nontrivial (NonMalcevWitness R) := by
  obtain ⟨r, hr⟩ := exists_ne (0 : R)
  exact ⟨⟨fun _ ↦ r⟩, 0, fun h ↦ hr (congrArg (fun x ↦ x.coord 0) h)⟩

/-- Skew-symmetric `R`-bilinear bracket on `NonMalcevWitness R` given in coordinates by
`![0, 0, x₀ y₂ - x₂ y₀, x₁ y₂ - x₂ y₁]`, realizing `[e₀, e₂] = e₂` and `[e₁, e₂] = e₃`. -/
instance instBracket [CommRing R] : Bracket (NonMalcevWitness R) (NonMalcevWitness R) where
  bracket x y := ⟨![0, 0, x.coord 0 * y.coord 2 - x.coord 2 * y.coord 0,
    x.coord 1 * y.coord 2 - x.coord 2 * y.coord 1]⟩

/-- Coordinate `0` of a bracket in `NonMalcevWitness R`. -/
@[simp, grind =] theorem lie_coord_zero [CommRing R] (x y : NonMalcevWitness R) :
    ⁅x, y⁆.coord 0 = 0 := rfl

/-- Coordinate `1` of a bracket in `NonMalcevWitness R`. -/
@[simp, grind =] theorem lie_coord_one [CommRing R] (x y : NonMalcevWitness R) :
    ⁅x, y⁆.coord 1 = 0 := rfl

/-- Coordinate `2` of a bracket in `NonMalcevWitness R`. -/
@[simp, grind =] theorem lie_coord_two [CommRing R] (x y : NonMalcevWitness R) :
    ⁅x, y⁆.coord 2 = x.coord 0 * y.coord 2 - x.coord 2 * y.coord 0 := rfl

/-- Coordinate `3` of a bracket in `NonMalcevWitness R`. -/
@[simp, grind =] theorem lie_coord_three [CommRing R] (x y : NonMalcevWitness R) :
    ⁅x, y⁆.coord 3 = x.coord 1 * y.coord 2 - x.coord 2 * y.coord 1 := rfl

/-- Standard `i`-th basis vector `eᵢ` of `NonMalcevWitness R`. -/
def basisVec (R : Type u) [Zero R] [One R] (i : Fin 4) : NonMalcevWitness R :=
  ⟨fun j ↦ if j = i then 1 else 0⟩

/-- Coordinate `j` of the `i`-th basis vector `basisVec R i` in `NonMalcevWitness R`. -/
@[simp, grind =] theorem basisVec_coord (R : Type u) [Zero R] [One R] (i j : Fin 4) :
    (basisVec R i).coord j = if j = i then 1 else 0 := rfl

/-- Left additivity of the bracket on `NonMalcevWitness R`. -/
theorem add_lie [CommRing R] (x y z : NonMalcevWitness R) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right additivity of the bracket on `NonMalcevWitness R`. -/
theorem lie_add [CommRing R] (x y z : NonMalcevWitness R) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left `R`-linearity of the bracket on `NonMalcevWitness R`. -/
theorem smul_lie [CommRing R] (r : R) (x y : NonMalcevWitness R) : ⁅r • x, y⁆ = r • ⁅x, y⁆ := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right `R`-linearity of the bracket on `NonMalcevWitness R`. -/
theorem lie_smul [CommRing R] (r : R) (x y : NonMalcevWitness R) : ⁅x, r • y⁆ = r • ⁅x, y⁆ := by
  ext i; fin_cases i <;> simp <;> ring

/-- Every element of `NonMalcevWitness R` satisfies `⁅x, x⁆ = 0` (even in characteristic `2`). -/
@[simp, grind =] theorem lie_self [CommRing R] (x : NonMalcevWitness R) : ⁅x, x⁆ = 0 := by
  ext i; fin_cases i <;> simp <;> ring

/-- Defining basis bracket `⁅e₀, e₂⁆ = e₂` on `NonMalcevWitness R`. -/
@[simp] theorem lie_basisVec_zero_two [CommRing R] :
    ⁅basisVec R 0, basisVec R 2⁆ = basisVec R 2 := by ext i; fin_cases i <;> simp

/-- Defining basis bracket `⁅e₁, e₂⁆ = e₃` on `NonMalcevWitness R`. -/
@[simp] theorem lie_basisVec_one_two [CommRing R] :
    ⁅basisVec R 1, basisVec R 2⁆ = basisVec R 3 := by ext i; fin_cases i <;> simp

/-- On `NonMalcevWitness R`, `malcevJacobian e₀ e₁ e₂ = e₃`. -/
theorem malcevJacobian_basisVec [CommRing R] :
    malcevJacobian (basisVec R 0) (basisVec R 1) (basisVec R 2) = basisVec R 3 := by
  ext i; fin_cases i <;> simp [malcevJacobian_apply]

/-- Over any nontrivial commutative ring `R`, `NonMalcevWitness R` violates Malcev's identity at
`(e₀, e₁, e₂)`: `malcevJacobian e₀ e₁ ⁅e₀, e₂⁆ ≠ ⁅malcevJacobian e₀ e₁ e₂, e₀⁆`. -/
theorem malcevJacobian_basisVec_ne [CommRing R] [Nontrivial R] :
    malcevJacobian (basisVec R 0) (basisVec R 1) ⁅basisVec R 0, basisVec R 2⁆ ≠
      ⁅malcevJacobian (basisVec R 0) (basisVec R 1) (basisVec R 2), basisVec R 0⁆ := by
  rw [lie_basisVec_zero_two, malcevJacobian_basisVec]; intro h
  have h3 := congrArg (fun w : NonMalcevWitness R ↦ w.coord 3) h
  simp only [basisVec_coord, ↓reduceIte, Fin.isValue, Fin.reduceEq, lie_coord_three, mul_zero,
    sub_self] at h3
  exact one_ne_zero h3

/-- Over any nontrivial commutative ring `R`, `NonMalcevWitness R` cannot carry a `MalcevRing`
structure extending its `AddCommGroup` and `Bracket` operations. -/
theorem not_malcev_jacobi [CommRing R] [Nontrivial R] :
    ¬ ∀ x y z : NonMalcevWitness R, malcevJacobian x y ⁅x, z⁆ = ⁅malcevJacobian x y z, x⁆ :=
  fun h ↦ malcevJacobian_basisVec_ne (h (basisVec R 0) (basisVec R 1) (basisVec R 2))

/-- Over any nontrivial commutative ring `R`, `NonMalcevWitness R` also violates Sagle's
four-variable identity (`¬ SatisfiesSagle (NonMalcevWitness R)`). -/
theorem not_satisfiesSagle [CommRing R] [Nontrivial R] :
    ¬ SatisfiesSagle (NonMalcevWitness R) :=
  fun hs ↦ not_malcev_jacobi (MalcevRing.ofSagle add_lie lie_add lie_self hs).malcev_jacobi

end NonMalcevWitness

end NonMalcevWitness

end
