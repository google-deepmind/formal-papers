module

public import PaperLib.Algebra.NonAssociative.Alternative

import PaperLib.Algebra.NonAssociative.Jordan.Basic

/-!
# Iterated Powers, Power-Associativity Classes, and Alternative / Jordan Power-Associativity

Foundational theory of single-element powers in nonassociative magmas and rings:

1. **Iterated right-nested powers and magma-level classes**: right-nested positive powers
   `rightMulPow` ($x^{\langle n + 1 \rangle}$), unital powers `unitalMulPow` ($x^{[m]}$), and the
   classes `IsThirdPowerAssociative`, `IsFourthPowerAssociative`, and `IsPowerAssociative`,
   together with permanence under `Semigroup`, `CommMagma`, `IsFlexible`, `Prod`, `MulHomClass`
   pullback, `MulEquiv`, `MulMemClass`, and `MulOpposite`.
2. **Alternative rings and commutative Jordan algebras**: unconditional power-associativity of all
   (not necessarily unital) alternative rings in arbitrary characteristic, and commutativity of the
   power multiplication operators $L_{x^{\langle n + 1 \rangle}}$ plus power-associativity for every
   commutative Jordan `R`-algebra with `Invertible (2 : R)`.

## Main declarations

- `rightMulPow`, `unitalMulPow`: right-nested positive powers $x^{\langle n + 1 \rangle}$ on any
  magma and unital powers $x^{[m]}$ on any magma with `One`.
- `IsThirdPowerAssociative`, `IsFourthPowerAssociative`, `IsPowerAssociative`: magma-level
  typeclasses for $(x \cdot x) \cdot x = x \cdot (x \cdot x)$,
  $(x \cdot x) \cdot (x \cdot x) = x \cdot (x \cdot (x \cdot x))$, and
  $x^{\langle a + 1 \rangle} \cdot x^{\langle b + 1 \rangle} = x^{\langle a + b + 2 \rangle}$,
  with permanence across `Semigroup`, `CommMagma`, `Prod`, `MulMemClass`, `MulEquiv`, and
  `MulOpposite`.
- `associator_rightMulPow_eq_zero`, `IsAlternative.instIsPowerAssociative`: every (not necessarily
  unital) alternative ring of arbitrary characteristic is power-associative.
- `CommJordan.mulLeft_rightMulPow_mem_adjoin`, `CommJordan.commute_mulLeft_rightMulPow`,
  `CommJordan.isPowerAssociative`: in any commutative Jordan `R`-algebra with `Invertible (2 : R)`,
  all left multiplications by powers of a single element commute and the algebra is
  power-associative.

## References

* Cristina Flaut, Andreea Baias, *Remarks regarding some special matrices*, arXiv:2411.03856
  (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Iterated right-nested powers and power-associativity classes -/

section Magma

variable {A B : Type*} [Mul A] [Mul B]

/-- The $(n + 1)$-st right-nested power $x^{\langle n + 1 \rangle}$ in a magma, defined by
`rightMulPow x 0 = x` and `rightMulPow x (n + 1) = x * rightMulPow x n`. -/
def rightMulPow (x : A) : ℕ → A
  | 0 => x
  | n + 1 => x * rightMulPow x n

/-- Definitional recursion formula for `rightMulPow`. -/
theorem rightMulPow_def (x : A) (n : ℕ) :
    rightMulPow x n = Nat.rec x (fun _ ih ↦ x * ih) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (x * ·) ih

/-- Base case of right-nested powers: `rightMulPow x 0 = x`. -/
@[simp, grind =]
theorem rightMulPow_zero (x : A) : rightMulPow x 0 = x := (rfl)

/-- Recursive step of right-nested powers: `rightMulPow x (n + 1) = x * rightMulPow x n`. -/
@[simp, grind =]
theorem rightMulPow_succ (x : A) (n : ℕ) :
    rightMulPow x (n + 1) = x * rightMulPow x n := (rfl)

/-- Second right-nested power `x^{⟨2⟩} = x * x`. -/
theorem rightMulPow_one (x : A) : rightMulPow x 1 = x * x := (rfl)

/-- Third right-nested power `x^{⟨3⟩} = x * (x * x)`. -/
theorem rightMulPow_two (x : A) : rightMulPow x 2 = x * (x * x) := (rfl)

/-- Fourth right-nested power `x^{⟨4⟩} = x * (x * (x * x))`. -/
theorem rightMulPow_three (x : A) : rightMulPow x 3 = x * (x * (x * x)) := (rfl)

/-- Unital right-nested power $x^{[m]}$ on a magma with `One`, defined by `unitalMulPow x 0 = 1`
and `unitalMulPow x (n + 1) = rightMulPow x n`. -/
def unitalMulPow [One A] (x : A) : ℕ → A
  | 0 => 1
  | n + 1 => rightMulPow x n

/-- Definitional case split of `unitalMulPow`. -/
theorem unitalMulPow_def [One A] (x : A) :
    ∀ m : ℕ, unitalMulPow x m = match m with | 0 => 1 | n + 1 => rightMulPow x n
  | 0 => rfl
  | _ + 1 => rfl

/-- Zeroth unital right-nested power: `unitalMulPow x 0 = 1`. -/
@[simp, grind =]
theorem unitalMulPow_zero [One A] (x : A) : unitalMulPow x 0 = 1 := (rfl)

/-- Positive unital right-nested power: `unitalMulPow x (n + 1) = rightMulPow x n`. -/
@[simp, grind =]
theorem unitalMulPow_succ [One A] (x : A) (n : ℕ) :
    unitalMulPow x (n + 1) = rightMulPow x n := (rfl)

/-- First positive unital right-nested power `x^{[1]} = x`. -/
theorem unitalMulPow_one [One A] (x : A) : unitalMulPow x 1 = x := (rfl)

end Magma

/-- A magma `A` is *third-power associative* if `(x * x) * x = x * (x * x)` for all `x : A`. -/
class IsThirdPowerAssociative (A : Type*) [Mul A] : Prop where
  /-- Every element associates with its square: `(x * x) * x = x * (x * x)`. -/
  mul_self_assoc : ∀ x : A, (x * x) * x = x * (x * x)

/-- A magma `A` is *fourth-power associative* if it is third-power associative and satisfies
`(x * x) * (x * x) = x * (x * (x * x))` for all `x : A`. -/
class IsFourthPowerAssociative (A : Type*) [Mul A] : Prop extends IsThirdPowerAssociative A where
  /-- Squares associate with cubes: `(x * x) * (x * x) = x * (x * (x * x))`. -/
  sq_mul_sq : ∀ x : A, (x * x) * (x * x) = x * (x * (x * x))

/-- A magma `A` is *power-associative* if
`rightMulPow x a * rightMulPow x b = rightMulPow x (a + b + 1)` for all `x : A` and `a, b : ℕ`,
that is, $x^{\langle a + 1 \rangle} \cdot x^{\langle b + 1 \rangle} =
x^{\langle a + b + 2 \rangle}$. -/
class IsPowerAssociative (A : Type*) [Mul A] : Prop where
  /-- Any two positive right-nested powers of a single element multiply by adding exponents. -/
  rightMulPow_mul : ∀ (x : A) (a b : ℕ),
    rightMulPow x a * rightMulPow x b = rightMulPow x (a + b + 1)

section MagmaLaws

variable {A B : Type*} [Mul A] [Mul B]

/-- Characterization of `IsThirdPowerAssociative A` by `(x * x) * x = x * (x * x)`. -/
@[grind =]
theorem isThirdPowerAssociative_iff :
    IsThirdPowerAssociative A ↔ ∀ x : A, (x * x) * x = x * (x * x) :=
  ⟨fun h ↦ h.mul_self_assoc, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsFourthPowerAssociative A` by the third- and fourth-power laws. -/
@[grind =]
theorem isFourthPowerAssociative_iff :
    IsFourthPowerAssociative A ↔
      (∀ x : A, (x * x) * x = x * (x * x)) ∧
        (∀ x : A, (x * x) * (x * x) = x * (x * (x * x))) :=
  ⟨fun h ↦ ⟨h.mul_self_assoc, h.sq_mul_sq⟩,
    fun ⟨h3, h4⟩ ↦ { mul_self_assoc := h3, sq_mul_sq := h4 }⟩

/-- Characterization of `IsPowerAssociative A` by `rightMulPow` exponent addition. -/
@[grind =]
theorem isPowerAssociative_iff :
    IsPowerAssociative A ↔
      ∀ (x : A) (a b : ℕ), rightMulPow x a * rightMulPow x b = rightMulPow x (a + b + 1) :=
  ⟨fun h ↦ h.rightMulPow_mul, fun h ↦ ⟨h⟩⟩

namespace IsPowerAssociative

/-- Every power-associative magma is fourth-power associative (and hence third-power
associative). -/
instance (priority := 100) toIsFourthPowerAssociative
    [IsPowerAssociative A] : IsFourthPowerAssociative A where
  mul_self_assoc x := by simpa [rightMulPow_two] using IsPowerAssociative.rightMulPow_mul x 1 0
  sq_mul_sq x := by simpa [rightMulPow_three] using IsPowerAssociative.rightMulPow_mul x 1 1

end IsPowerAssociative

/-- In a power-associative magma, positive powers of a single element commute. -/
theorem rightMulPow_mul_comm [IsPowerAssociative A] (x : A) (a b : ℕ) :
    rightMulPow x a * rightMulPow x b = rightMulPow x b * rightMulPow x a := by
  rw [IsPowerAssociative.rightMulPow_mul, IsPowerAssociative.rightMulPow_mul, Nat.add_comm a b]

/-- In a power-associative magma, positive powers of a single element associate. -/
theorem rightMulPow_mul_assoc [IsPowerAssociative A] (x : A) (a b c : ℕ) :
    rightMulPow x a * rightMulPow x b * rightMulPow x c =
      rightMulPow x a * (rightMulPow x b * rightMulPow x c) := by
  rw [IsPowerAssociative.rightMulPow_mul, IsPowerAssociative.rightMulPow_mul,
    IsPowerAssociative.rightMulPow_mul, IsPowerAssociative.rightMulPow_mul]
  exact congrArg (rightMulPow x) (by omega)

/-- In a magma with a two-sided multiplicative identity `1`, power-associativity is equivalent to
`unitalMulPow x m * unitalMulPow x n = unitalMulPow x (m + n)` for all `m, n : ℕ`. -/
theorem isPowerAssociative_iff_unitalMulPow_mul {M : Type*} [MulOneClass M] :
    IsPowerAssociative M ↔
      ∀ (x : M) (m n : ℕ), unitalMulPow x m * unitalMulPow x n = unitalMulPow x (m + n) := by
  refine ⟨fun h x m n ↦ ?_, fun h ↦ ⟨fun x a b ↦ ?_⟩⟩
  · cases m with
    | zero => simp
    | succ a =>
      cases n with
      | zero => simp
      | succ b =>
        have heq : a + 1 + (b + 1) = a + b + 1 + 1 := by omega
        rw [heq, unitalMulPow_succ, unitalMulPow_succ, unitalMulPow_succ]
        exact h.rightMulPow_mul x a b
  · have heq : a + 1 + (b + 1) = a + b + 1 + 1 := by omega
    have h1 := h x (a + 1) (b + 1)
    rw [heq, unitalMulPow_succ, unitalMulPow_succ, unitalMulPow_succ] at h1
    exact h1

/-- In a power-associative `MulOneClass`, `unitalMulPow` converts addition of exponents into
multiplication. -/
theorem unitalMulPow_add {M : Type*} [MulOneClass M] [IsPowerAssociative M] (x : M) (m n : ℕ) :
    unitalMulPow x (m + n) = unitalMulPow x m * unitalMulPow x n :=
  (isPowerAssociative_iff_unitalMulPow_mul.mp ‹_› x m n).symm

/-- On any monoid, `unitalMulPow x m` agrees with the canonical monoid power `x ^ m`. -/
@[simp]
theorem unitalMulPow_eq_pow {M : Type*} [Monoid M] (x : M) (m : ℕ) :
    unitalMulPow x m = x ^ m := by
  cases m with
  | zero => simp
  | succ n =>
    rw [unitalMulPow_succ]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [rightMulPow_succ, ih, pow_succ' x (k + 1)]

namespace IsFlexible

/-- Every flexible magma is third-power associative. -/
instance (priority := 100) toIsThirdPowerAssociative [IsFlexible A] :
    IsThirdPowerAssociative A where
  mul_self_assoc x := IsFlexible.flexible x x

end IsFlexible

namespace CommMagma

/-- Every commutative magma is third-power associative. -/
instance (priority := 100) instIsThirdPowerAssociative {C : Type*} [CommMagma C] :
    IsThirdPowerAssociative C where
  mul_self_assoc x := mul_comm (x * x) x

end CommMagma

namespace Semigroup

/-- Every associative semigroup is power-associative. -/
instance (priority := 100) instIsPowerAssociative {S : Type*} [Semigroup S] :
    IsPowerAssociative S where
  rightMulPow_mul x a b := by
    induction a with
    | zero => simp
    | succ a ih =>
      have heq : a + b + 1 + 1 = a + 1 + b + 1 := by omega
      rw [rightMulPow_succ, mul_assoc, ih, ← rightMulPow_succ, heq]

end Semigroup

namespace Prod

/-- Direct products of third-power associative magmas are third-power associative. -/
instance instIsThirdPowerAssociative
    [IsThirdPowerAssociative A] [IsThirdPowerAssociative B] :
    IsThirdPowerAssociative (A × B) where
  mul_self_assoc x := Prod.ext (IsThirdPowerAssociative.mul_self_assoc x.1)
    (IsThirdPowerAssociative.mul_self_assoc x.2)

/-- Direct products of fourth-power associative magmas are fourth-power associative. -/
instance instIsFourthPowerAssociative
    [IsFourthPowerAssociative A] [IsFourthPowerAssociative B] :
    IsFourthPowerAssociative (A × B) where
  sq_mul_sq x := Prod.ext (IsFourthPowerAssociative.sq_mul_sq x.1)
    (IsFourthPowerAssociative.sq_mul_sq x.2)

/-- Direct products of power-associative magmas are power-associative. -/
instance instIsPowerAssociative [IsPowerAssociative A] [IsPowerAssociative B] :
    IsPowerAssociative (A × B) where
  rightMulPow_mul x a b := by
    have hfst : ∀ n, (rightMulPow x n).1 = rightMulPow x.1 n := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (x.1 * ·) ih
    have hsnd : ∀ n, (rightMulPow x n).2 = rightMulPow x.2 n := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (x.2 * ·) ih
    exact Prod.ext
      (by simp only [Prod.fst_mul, hfst, IsPowerAssociative.rightMulPow_mul])
      (by simp only [Prod.snd_mul, hsnd, IsPowerAssociative.rightMulPow_mul])

end Prod

/-- Any multiplicative map preserves `rightMulPow`. -/
theorem map_rightMulPow {F : Type*} [FunLike F A B] [MulHomClass F A B]
    (f : F) (x : A) (n : ℕ) : f (rightMulPow x n) = rightMulPow (f x) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [map_mul, ih]

/-- Power-associativity pulls back along injective multiplicative maps. -/
theorem Function.Injective.isPowerAssociative {F : Type*} [FunLike F A B] [MulHomClass F A B]
    (f : F) (hf : Function.Injective f) [IsPowerAssociative B] : IsPowerAssociative A where
  rightMulPow_mul x a b := hf <| by
    simp only [map_mul, map_rightMulPow, IsPowerAssociative.rightMulPow_mul]

/-- Power-associativity transfers across multiplicative equivalences. -/
theorem MulEquiv.isPowerAssociative_iff (e : A ≃* B) :
    IsPowerAssociative A ↔ IsPowerAssociative B :=
  ⟨fun _ ↦ e.symm.injective.isPowerAssociative e.symm, fun _ ↦ e.injective.isPowerAssociative e⟩

namespace MulMemClass

/-- Every `Subsemigroup` (or submagma via `MulMemClass`) of a power-associative magma is
power-associative. -/
instance instIsPowerAssociative {S : Type*} [SetLike S A] [MulMemClass S A]
    [IsPowerAssociative A] (s : S) : IsPowerAssociative s :=
  Subtype.val_injective.isPowerAssociative (MulMemClass.subtype s)

end MulMemClass

namespace MulOpposite

/-- In the opposite magma of a power-associative magma, right-nested powers agree with the
underlying powers via `MulOpposite.op`. -/
theorem unop_rightMulPow [IsPowerAssociative A] (x : Aᵐᵒᵖ) (n : ℕ) :
    MulOpposite.unop (rightMulPow x n) = rightMulPow (MulOpposite.unop x) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomm := rightMulPow_mul_comm (MulOpposite.unop x) n 0
    rw [rightMulPow_zero] at hcomm
    rw [rightMulPow_succ, MulOpposite.unop_mul, ih, hcomm, rightMulPow_succ]

/-- The opposite magma of a power-associative magma is power-associative. -/
instance instIsPowerAssociative [IsPowerAssociative A] :
    IsPowerAssociative Aᵐᵒᵖ where
  rightMulPow_mul x a b := MulOpposite.unop_injective <| by
    rw [MulOpposite.unop_mul, MulOpposite.unop_rightMulPow, MulOpposite.unop_rightMulPow,
      MulOpposite.unop_rightMulPow, IsPowerAssociative.rightMulPow_mul, Nat.add_comm b a]

/-- The opposite magma `Aᵐᵒᵖ` is power-associative if and only if `A` is power-associative. -/
@[simp]
theorem isPowerAssociative_iff : IsPowerAssociative Aᵐᵒᵖ ↔ IsPowerAssociative A := by
  refine ⟨fun h ↦ ⟨fun x a b ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hop1 : ∀ n, MulOpposite.unop (rightMulPow (MulOpposite.op x) n) = rightMulPow x n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcomm : rightMulPow (MulOpposite.op x) n * MulOpposite.op x =
          MulOpposite.op x * rightMulPow (MulOpposite.op x) n := by
        simpa using rightMulPow_mul_comm (MulOpposite.op x) n 0
      calc
        MulOpposite.unop (rightMulPow (MulOpposite.op x) (n + 1))
            = MulOpposite.unop (rightMulPow (MulOpposite.op x) n * MulOpposite.op x) := by
              rw [rightMulPow_succ, hcomm]
        _ = x * MulOpposite.unop (rightMulPow (MulOpposite.op x) n) := rfl
        _ = rightMulPow x (n + 1) := by rw [ih, rightMulPow_succ]
  have hop := congrArg MulOpposite.unop (h.rightMulPow_mul (MulOpposite.op x) b a)
  simpa only [MulOpposite.unop_mul, hop1, Nat.add_comm b a] using hop

end MulOpposite

end MagmaLaws

/-! ### 2. Power-associativity of alternative rings and commutative Jordan algebras -/

section AlternativeAndJordan

/-- In any (not necessarily unital) alternative ring of arbitrary characteristic, the associator
`[x, x^{⟨a+1⟩}, x^{⟨b+1⟩}]` vanishes for all `a, b : ℕ`. -/
theorem associator_rightMulPow_eq_zero {A : Type*} [NonUnitalNonAssocRing A] [IsAlternative A]
    (x : A) (a b : ℕ) : associator x (rightMulPow x a) (rightMulPow x b) = 0 := by
  induction a generalizing b with
  | zero => simp [associator_self_left]
  | succ a ih =>
    rw [rightMulPow_succ,
      ← associator_mul_right_eq_mul_middle x (rightMulPow x a) (rightMulPow x b),
      ← rightMulPow_succ]
    exact ih (b + 1)

namespace IsAlternative

/-- Every (not necessarily unital) alternative ring of arbitrary characteristic is
power-associative. -/
instance (priority := 100) instIsPowerAssociative {A : Type*}
    [NonUnitalNonAssocRing A] [IsAlternative A] : IsPowerAssociative A where
  rightMulPow_mul x a b := by
    induction a with
    | zero => simp
    | succ a ih =>
      have hassoc := sub_eq_zero.mp (associator_rightMulPow_eq_zero x a b)
      have heq : a + b + 1 + 1 = a + 1 + b + 1 := by omega
      rw [rightMulPow_succ, hassoc, ih, ← rightMulPow_succ, heq]

end IsAlternative

namespace CommJordan

/-- In any commutative Jordan `R`-algebra with `Invertible (2 : R)`, left multiplication by every
positive power `rightMulPow x n` lies in the unital `R`-subalgebra of `Module.End R J` generated by
`LinearMap.mulLeft R x` and `LinearMap.mulLeft R (x * x)`. -/
theorem mulLeft_rightMulPow_mem_adjoin (R : Type*) {J : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing J] [Module R J] [SMulCommClass R J J]
    [IsCommJordan J] [Invertible (2 : R)] (x : J) (n : ℕ) :
    LinearMap.mulLeft R (rightMulPow x n) ∈
      Algebra.adjoin R ({LinearMap.mulLeft R x, LinearMap.mulLeft R (x * x)} :
        Set (Module.End R J)) := by
  let S := Algebra.adjoin R
    ({LinearMap.mulLeft R x, LinearMap.mulLeft R (x * x)} : Set (Module.End R J))
  have hx1 : LinearMap.mulLeft R x ∈ S := Algebra.subset_adjoin (by simp)
  have hx2 : LinearMap.mulLeft R (x * x) ∈ S := Algebra.subset_adjoin (by simp)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simpa using hx1
    | 1 => simpa using hx2
    | m + 2 =>
      have hm : LinearMap.mulLeft R (rightMulPow x m) ∈ S := ih m (by omega)
      have hm1 : LinearMap.mulLeft R (rightMulPow x (m + 1)) ∈ S := ih (m + 1) (by omega)
      have hrec : LinearMap.mulLeft R (rightMulPow x (m + 2)) =
          LinearMap.mulLeft R (rightMulPow x (m + 1)) * LinearMap.mulLeft R x +
            LinearMap.mulLeft R (x * x) * LinearMap.mulLeft R (rightMulPow x m) +
            LinearMap.mulLeft R (rightMulPow x (m + 1)) * LinearMap.mulLeft R x -
            LinearMap.mulLeft R x *
              (LinearMap.mulLeft R x * LinearMap.mulLeft R (rightMulPow x m)) -
            LinearMap.mulLeft R (rightMulPow x m) *
              (LinearMap.mulLeft R x * LinearMap.mulLeft R x) := by
        ext u
        have h5 := CommJordan.mul_mul_mul_apply R x (rightMulPow x m) x u
        have hlhs : x * rightMulPow x m * x * u = rightMulPow x (m + 2) * u := by
          rw [mul_comm (x * rightMulPow x m) x, ← rightMulPow_succ, ← rightMulPow_succ]
        have hr3 : rightMulPow x m * x * (x * u) = x * rightMulPow x m * (x * u) := by
          rw [mul_comm (rightMulPow x m) x]
        rw [hlhs, hr3] at h5
        simpa [LinearMap.add_apply, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
          LinearMap.mulLeft_apply, rightMulPow_succ] using h5
      rw [hrec]
      exact S.sub_mem
        (S.sub_mem
          (S.add_mem (S.add_mem (S.mul_mem hm1 hx1) (S.mul_mem hx2 hm)) (S.mul_mem hm1 hx1))
          (S.mul_mem hx1 (S.mul_mem hx1 hm)))
        (S.mul_mem hm (S.mul_mem hx1 hx1))

/-- In any commutative Jordan `R`-algebra with `Invertible (2 : R)`, the multiplication operators
`L_{x^{⟨a+1⟩}}` and `L_{x^{⟨b+1⟩}}` commute for all `x : J` and `a, b : ℕ`. -/
theorem commute_mulLeft_rightMulPow (R : Type*) {J : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing J] [Module R J] [SMulCommClass R J J]
    [IsCommJordan J] [Invertible (2 : R)] (x : J) (a b : ℕ) :
    Commute (LinearMap.mulLeft R (rightMulPow x a)) (LinearMap.mulLeft R (rightMulPow x b)) := by
  let gens : Set (Module.End R J) := {LinearMap.mulLeft R x, LinearMap.mulLeft R (x * x)}
  have h12 : LinearMap.mulLeft R x * LinearMap.mulLeft R (x * x) =
      LinearMap.mulLeft R (x * x) * LinearMap.mulLeft R x := by
    ext y
    simp only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply]
    rw [← mul_comm (x * y) (x * x), IsCommJordan.lmul_comm_rmul_rmul x y, mul_comm y (x * x)]
  have hadj_le_cent : Algebra.adjoin R gens ≤ Subalgebra.centralizer R gens :=
    Algebra.adjoin_le_iff.mpr fun u hu ↦ Set.mem_centralizer_iff.mpr fun v hv ↦ by
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact h12.symm
      · exact h12
      · rfl
  have hadj_le_cent2 : Algebra.adjoin R gens ≤
      Subalgebra.centralizer R (Algebra.adjoin R gens : Set (Module.End R J)) :=
    Algebra.adjoin_le_iff.mpr fun u hu ↦ Set.mem_centralizer_iff.mpr fun v hv ↦
      (Set.mem_centralizer_iff.mp (hadj_le_cent hv) u hu).symm
  exact (Set.mem_centralizer_iff.mp
    (hadj_le_cent2 (mulLeft_rightMulPow_mem_adjoin R x b))
    (LinearMap.mulLeft R (rightMulPow x a))
    (mulLeft_rightMulPow_mem_adjoin R x a))

/-- Every commutative Jordan `R`-algebra with `Invertible (2 : R)` (without unitality or
assumptions on `3` or `5`) is power-associative. -/
theorem isPowerAssociative (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
    [Module R J] [SMulCommClass R J J]
    [IsCommJordan J] [Invertible (2 : R)] : IsPowerAssociative J where
  rightMulPow_mul x a b := by
    induction a generalizing b with
    | zero => simp
    | succ a ih =>
      have hcomm := LinearMap.ext_iff.mp (commute_mulLeft_rightMulPow R x b a) x
      simp only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] at hcomm
      have heq : a + (b + 1) + 1 = a + 1 + b + 1 := by omega
      calc
        rightMulPow x (a + 1) * rightMulPow x b
            = rightMulPow x b * (rightMulPow x a * x) := by
              rw [rightMulPow_succ, mul_comm x (rightMulPow x a), mul_comm _ (rightMulPow x b)]
        _ = rightMulPow x a * (rightMulPow x b * x) := hcomm
        _ = rightMulPow x a * rightMulPow x (b + 1) := by
              rw [mul_comm (rightMulPow x b) x, ← rightMulPow_succ]
        _ = rightMulPow x (a + 1 + b + 1) := by
              rw [ih (b + 1), heq]

end CommJordan

end AlternativeAndJordan
