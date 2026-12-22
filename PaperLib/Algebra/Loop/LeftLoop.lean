module

public import PaperLib.Algebra.YangBaxter.LeftQuasigroup
public import Mathlib.Algebra.Group.PUnit

/-!
# Left Loops: Unital Left Quasigroups

Foundational theory of left loops (`LeftLoop`), defined as left quasigroups equipped with a
two-sided identity element (`[LeftQuasigroup Q]`, `[MulOneClass Q]`):

1. **Definition and bridges (`LeftLoop`, `Loop.toLeftLoop`, `Prod.instLeftLoop`)**:
   A left loop is a unital magma `(Q, *, 1)` that is also a left quasigroup (`x * (x \ y) = y` and
   `x \ (x * y) = y`). Every two-sided `Loop` (and hence every `Group` via `Group.toLoop`, as
   well as `PUnit`, `Loop.CommLoop6`, `Loop.LeftBolLoop8`, and `Loop.OctonionUnitLoop`)
   canonically inherits a `LeftLoop` structure without `MulOneClass` diamonds, and binary
   products inherit `Prod.instLeftLoop`.
2. **Basic cancellation and homomorphism API (`LeftLoop.one_ldiv`, `LeftLoop.ldiv_self`,
   `LeftLoop.eq_of_ldiv_eq_one`, `LeftLoop.mul_left_injective`, `LeftLoop.mul_left_bijective`,
   `LeftLoop.map_ldiv`)**:
   left division by `1` is the identity, `x \ x = 1`, left multiplication is bijective, and every
   `MulOneClass` homomorphism between left loops preserves left division.

## Main declarations

- `LeftLoop`, `LeftLoop.ext`, `LeftLoop.ofLeftQuasigroup`, `Loop.toLeftLoop`, `Prod.instLeftLoop`:
  left loop class, extensionality, and canonical bridges from `Loop` and products.
- `LeftLoop.one_ldiv`, `LeftLoop.ldiv_self`, `LeftLoop.eq_of_ldiv_eq_one`,
  `LeftLoop.mul_left_injective`, `LeftLoop.mul_left_surjective`, `LeftLoop.mul_left_bijective`,
  `LeftLoop.map_ldiv`: elementary identities, bijectivity of left translations, and preservation by
  `MulOneClass` homomorphisms.

## References

* Xabier García-Martínez, Andrea Montoli, Diana Rodelo, Tim Van der Linden, *A comparison
  between weakly protomodular and protomodular objects in unital categories*, arXiv:2409.19076
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

/-- A left loop is a left quasigroup equipped with a two-sided identity element `1`, unifying
`LeftQuasigroup` and `MulOneClass`. -/
class LeftLoop (Q : Type u) extends LeftQuasigroup Q, MulOneClass Q

/-- Every two-sided loop `Q` is canonically a left loop. -/
instance (priority := 100) Loop.toLeftLoop {Q : Type u} [Loop Q] : LeftLoop Q :=
  { Quasigroup.toLeftQuasigroup, Loop.toMulOneClass with }

/-- Direct product of two left loops, with coordinatewise operations and identity `(1, 1)`. -/
instance Prod.instLeftLoop {Q₁ : Type u} {Q₂ : Type v} [LeftLoop Q₁] [LeftLoop Q₂] :
    LeftLoop (Q₁ × Q₂) :=
  { Prod.instLeftQuasigroup, Prod.instMulOneClass with }

namespace LeftLoop

/-- Packages a compatible `LeftQuasigroup` and `MulOneClass` on `Q` (with matching multiplication)
into a `LeftLoop Q`. -/
@[instance_reducible] def ofLeftQuasigroup {Q : Type u} [MulOneClass Q]
    (hLQ : LeftQuasigroup Q) (hmul : hLQ.toMul = MulOneClass.toMul := by rfl) : LeftLoop Q where
  toMulOneClass := inferInstance
  ldiv := hLQ.ldiv
  mul_ldiv_cancel x y := by
    change @HMul.hMul Q Q Q (@instHMul Q MulOneClass.toMul) x (hLQ.ldiv x y) = y
    rw [← hmul]
    exact hLQ.mul_ldiv_cancel x y
  ldiv_mul_cancel x y := by
    change hLQ.ldiv x (@HMul.hMul Q Q Q (@instHMul Q MulOneClass.toMul) x y) = y
    rw [← hmul]
    exact hLQ.ldiv_mul_cancel x y

/-- Two `LeftLoop` structures on `Q` coincide if and only if their multiplications agree. -/
@[ext] theorem ext {Q : Type u} {l₁ l₂ : LeftLoop Q}
    (hmul : ∀ x y : Q, @HMul.hMul Q Q Q (@instHMul Q l₁.toMul) x y =
      @HMul.hMul Q Q Q (@instHMul Q l₂.toMul) x y) : l₁ = l₂ := by
  have hLQ : l₁.toLeftQuasigroup = l₂.toLeftQuasigroup := LeftQuasigroup.ext hmul
  have hone : l₁.one = l₂.one := by
    calc
      l₁.one = @HMul.hMul Q Q Q (@instHMul Q l₂.toMul) l₁.one l₂.one := (l₂.mul_one l₁.one).symm
      _ = @HMul.hMul Q Q Q (@instHMul Q l₁.toMul) l₁.one l₂.one := (hmul l₁.one l₂.one).symm
      _ = l₂.one := l₁.one_mul l₂.one
  cases l₁ with
  | @mk lq₁ o₁ om₁ mo₁ =>
    cases l₂ with
    | @mk lq₂ o₂ om₂ mo₂ =>
      cases hLQ
      cases o₁
      cases o₂
      change _ = _ at hone
      subst hone
      rfl

section Basic

variable {Q : Type u} [LeftLoop Q]

/-- Dividing by the identity on the left in a left loop is the identity map: `1 \ x = x`. -/
@[simp, grind =] theorem one_ldiv (x : Q) : LeftQuasigroup.ldiv (1 : Q) x = x :=
  LeftQuasigroup.ldiv_eq_iff.mpr (one_mul x)

/-- Dividing an element by itself on the left in a left loop yields `1`. -/
@[simp, grind =] theorem ldiv_self (x : Q) : LeftQuasigroup.ldiv x x = 1 :=
  LeftQuasigroup.ldiv_eq_iff.mpr (mul_one x)

/-- In any left loop, `x \ y = 1` implies `x = y`. -/
theorem eq_of_ldiv_eq_one {x y : Q} (h : LeftQuasigroup.ldiv x y = 1) : x = y := by
  calc
    x = x * 1 := (mul_one x).symm
    _ = x * LeftQuasigroup.ldiv x y := by rw [h]
    _ = y := LeftQuasigroup.mul_ldiv_cancel x y

/-- Left multiplication by any element `x : Q` in a left loop is injective. -/
theorem mul_left_injective (x : Q) : Function.Injective (x * ·) :=
  fun _ _ h ↦ LeftQuasigroup.mul_left_cancel h

/-- Left multiplication by any element `x : Q` in a left loop is surjective. -/
theorem mul_left_surjective (x : Q) : Function.Surjective (x * ·) :=
  fun y ↦ ⟨LeftQuasigroup.ldiv x y, LeftQuasigroup.mul_ldiv_cancel x y⟩

/-- Left multiplication by any element `x : Q` in a left loop is bijective. -/
theorem mul_left_bijective (x : Q) : Function.Bijective (x * ·) :=
  ⟨mul_left_injective x, mul_left_surjective x⟩

/-- Every `MulOneClass` homomorphism between left loops preserves left division. -/
@[simp, grind =] theorem map_ldiv {Q₂ : Type v} [LeftLoop Q₂] (f : Q →* Q₂) (x y : Q) :
    f (LeftQuasigroup.ldiv x y) = LeftQuasigroup.ldiv (f x) (f y) := by
  apply mul_left_injective (f x)
  change f x * f (LeftQuasigroup.ldiv x y) = f x * LeftQuasigroup.ldiv (f x) (f y)
  rw [← map_mul, LeftQuasigroup.mul_ldiv_cancel, LeftQuasigroup.mul_ldiv_cancel]

end Basic

end LeftLoop
