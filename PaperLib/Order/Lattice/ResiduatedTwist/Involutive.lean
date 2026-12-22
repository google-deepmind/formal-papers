module

public import PaperLib.Order.Lattice.InvolutionLattice
public import PaperLib.Order.Lattice.ResiduatedTwist.Basic

/-!
# Involutive Residuated Semigroups, Cyclic Dualizing Constants, and Dual Addition

This module develops involutive residuated lattice-ordered semigroups, cyclic involutive
residuated
lattices, cyclic dualizing constants, odd involutive residuated lattices, double-division
localization, dual addition, and bundled morphisms:

1. **Cyclic and dualizing elements (`ResiduatedLattice`)**: `IsCyclicElement`,
   `IsDualizingElement`, automatic cyclicity in commutative models, Galois closure laws, and
   $a \cdot b \sqcup b \cdot a \le f \iff a \cdot b \le f \iff b \cdot a \le f$.
2. **Involutive residuated semigroups (`Order.InvolutiveResiduatedSemigroup`)**: De Morgan
   involution
   determining $x \backslash y = {\sim}({\sim}y \cdot x)$ and $y / x = {\sim}(x \cdot {\sim}y)$,
   contraposition, and multiplication recovery.
3. **Involutive residuated lattices (`Order.InvolutiveResiduatedLattice`)**: derivation of
   ${\sim}x = x
   \backslash {\sim}1 = {\sim}1 / x$, antitonicity, De Morgan laws (`toInvolutionLattice`),
   interdefinability (`toInvolutiveResiduatedSemigroup`), and `invEquivCyclicDualizing`
   (`ofCyclicDualizing`).
4. **Odd involutive residuated lattices (`Order.InvolutiveResiduatedLattice.IsOdd`)**:
   constructors
   `ofOdd` and `ofCommOdd` for ${\sim}1 = 1$, plus integer separating witnesses (`IntRL`).
5. **Involutive double-division localization (`Order.ResiduatedLatticeSemigroup.DoubleDivImage`)**:
   closure of $p \backslash S / p$ under ${\sim}$ and
   `Order.ResiduatedLatticeSemigroup.DoubleDivImage.instInvolutiveResiduatedLattice`.
6. **Dual addition (`Order.InvolutiveResiduatedLattice.dualAdd`)**: $a \oplus b = {\sim}({\sim}b
   \cdot {\sim}a)$, associativity, unit ${\sim}1$, monotonicity, meet distributivity, and residuals.
7. **Bundled morphisms**: `Order.ResiduatedLatticeHom`, `Order.ResiduatedLatticeEquiv`,
   `Order.InvolutiveResiduatedLatticeHom` (`ofMulInv`, `ofMapInvOne`), and
   `Order.InvolutiveResiduatedLatticeEquiv` (`ofMulInvEquiv`).

## Implementation notes

`Order.InvolutiveResiduatedLattice` extends `ResiduatedLattice A` directly with `inv_inv` and
contraposition `ldiv_inv_eq_rdiv_inv` (deriving antitonicity, De Morgan laws, and residual
interdefinability as theorems), rather than synthesizing a computed `ResiduatedLattice` from
`InvolutionLattice` and `Monoid`. This keeps primitive `ldiv` and `rdiv` definitionally equal to
the ambient operations across `DoubleDivImage`, `ConucleusImage`, `Twist`, `CommResiduatedLattice`,
and `ResiduatedLattice.IntRL` with zero typeclass diamonds.

## Main declarations

- `ResiduatedLattice.IsCyclicElement`, `ResiduatedLattice.IsDualizingElement`,
  `ResiduatedLattice.IsComm.isCyclicElement`, `ResiduatedLattice.IsCyclicElement.le_ldiv_ldiv`,
  `ResiduatedLattice.IsCyclicElement.ldiv_ldiv_ldiv`,
  `ResiduatedLattice.IsCyclicElement.mul_sup_mul_le_iff_mul_le`.
- `Order.InvolutiveResiduatedSemigroup`, `Order.InvolutiveResiduatedLattice`,
  `Order.InvolutiveResiduatedLattice.toInvolutionLattice`,
  `Order.InvolutiveResiduatedLattice.toInvolutiveResiduatedSemigroup`,
  `Order.InvolutiveResiduatedLattice.ofCyclicDualizing`,
  `Order.InvolutiveResiduatedLattice.invEquivCyclicDualizing`.
- `Order.InvolutiveResiduatedLattice.IsOdd`, `Order.InvolutiveResiduatedLattice.ofOdd`,
  `Order.InvolutiveResiduatedLattice.ofCommOdd`,
  `Order.ResiduatedLatticeSemigroup.DoubleDivImage.inv_mem`,
  `Order.ResiduatedLatticeSemigroup.DoubleDivImage.instInvolutiveResiduatedLattice`,
  `Order.InvolutiveResiduatedLattice.dualAdd`.
- `Order.ResiduatedLatticeHom`, `Order.ResiduatedLatticeEquiv`,
  `Order.InvolutiveResiduatedLatticeHom`,
  `Order.InvolutiveResiduatedLatticeHom.ofMulInv`, `Order.InvolutiveResiduatedLatticeEquiv`,
  `Order.InvolutiveResiduatedLatticeEquiv.ofMulInvEquiv`.

## References

* Manuela Busaniche, Nikolaos Galatos, Miguel Andrés Marcos, *Twist structures and Nelson
  conuclei*, arXiv:2107.14198 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Order

section CyclicDualizingElements

namespace ResiduatedLattice

/-- An element $f \in A$ is cyclic if $x \backslash f = f / x$ for all $x \in A$. -/
def IsCyclicElement {A : Type*} [ResiduatedLatticeOps A] (f : A) : Prop :=
  ∀ x : A, ldiv x f = rdiv f x

lemma isCyclicElement_def {A : Type*} [ResiduatedLatticeOps A] (f : A) :
    IsCyclicElement f = (∀ x : A, ldiv x f = rdiv f x) := rfl

@[simp, grind =] lemma isCyclicElement_iff {A : Type*} [ResiduatedLatticeOps A] {f : A} :
    IsCyclicElement f ↔ ∀ x : A, ldiv x f = rdiv f x := Iff.rfl

/-- An element $f \in A$ is dualizing if $f / (x \backslash f) = x = (f / x) \backslash f$ for all
$x \in A$. -/
def IsDualizingElement {A : Type*} [ResiduatedLatticeOps A] (f : A) : Prop :=
  ∀ x : A, rdiv f (ldiv x f) = x ∧ ldiv (rdiv f x) f = x

lemma isDualizingElement_def {A : Type*} [ResiduatedLatticeOps A] (f : A) :
    IsDualizingElement f = (∀ x : A, rdiv f (ldiv x f) = x ∧ ldiv (rdiv f x) f = x) := rfl

@[simp, grind =] lemma isDualizingElement_iff {A : Type*} [ResiduatedLatticeOps A] {f : A} :
    IsDualizingElement f ↔ ∀ x : A, rdiv f (ldiv x f) = x ∧ ldiv (rdiv f x) f = x := Iff.rfl

/-- In a commutative residuated lattice, every element $f \in A$ is cyclic. -/
theorem IsComm.isCyclicElement {A : Type*} [ResiduatedLattice A] (hcomm : IsComm A) (f : A) :
    IsCyclicElement f := fun x ↦ hcomm.ldiv_eq_rdiv x f


namespace IsCyclicElement

lemma ldiv_eq_rdiv {A : Type*} [ResiduatedLatticeOps A] {f : A} (hf : IsCyclicElement f) (x : A) :
    ldiv x f = rdiv f x := hf x

section Residuated
variable {A : Type*} [ResiduatedLattice A] {f : A}

/-- For a cyclic element $f$, $a \cdot b \le f$ holds if and only if $b \cdot a \le f$. -/
theorem mul_le_iff_mul_comm_le (hf : IsCyclicElement f) {a b : A} : a * b ≤ f ↔ b * a ≤ f := by
  rw [mul_le_iff_le_ldiv, hf a, le_rdiv_iff]

/-- For a cyclic element $f$, $a \cdot b \sqcup b \cdot a \le f$ holds iff $a \cdot b \le f$. -/
theorem mul_sup_mul_le_iff_mul_le (hf : IsCyclicElement f) {a b : A} :
    a * b ⊔ b * a ≤ f ↔ a * b ≤ f := by
  rw [sup_le_iff, and_iff_left_iff_imp]; exact hf.mul_le_iff_mul_comm_le.mp

/-- For a cyclic element $f$, $a \cdot b \sqcup b \cdot a \le f$ holds iff $b \cdot a \le f$. -/
theorem mul_sup_mul_le_iff_mul_comm_le (hf : IsCyclicElement f) {a b : A} :
    a * b ⊔ b * a ≤ f ↔ b * a ≤ f := by
  rw [hf.mul_sup_mul_le_iff_mul_le, hf.mul_le_iff_mul_comm_le]

/-- Galois closure unit for a cyclic element $f$: $x \le (x \backslash f) \backslash f$. -/
theorem le_ldiv_ldiv (hf : IsCyclicElement f) (x : A) : x ≤ ldiv (ldiv x f) f := by
  rw [le_ldiv_iff, hf.mul_le_iff_mul_comm_le]; exact mul_ldiv_le x f

/-- Dual Galois closure unit for a cyclic element $f$: $x \le f / (f / x)$. -/
theorem le_rdiv_rdiv (hf : IsCyclicElement f) (x : A) : x ≤ rdiv f (rdiv f x) := by
  rw [← hf (rdiv f x), ← hf x]; exact hf.le_ldiv_ldiv x

/-- Triple left-division stabilization: $(((x \backslash f) \backslash f) \backslash f) = x
\backslash f$. -/
theorem ldiv_ldiv_ldiv (hf : IsCyclicElement f) (x : A) :
    ldiv (ldiv (ldiv x f) f) f = ldiv x f :=
  le_antisymm (ldiv_anti_left (hf.le_ldiv_ldiv x) f) (hf.le_ldiv_ldiv (ldiv x f))

/-- For cyclic $f$, `IsDualizingElement f` reduces to $\forall x,\; (x \backslash f) \backslash f
= x$. -/
theorem isDualizingElement_iff_ldiv_ldiv (hf : IsCyclicElement f) :
    IsDualizingElement f ↔ ∀ x : A, ldiv (ldiv x f) f = x := by
  rw [isDualizingElement_iff]
  exact forall_congr' fun x ↦ by rw [← hf (ldiv x f), ← hf x, and_self]
end Residuated
end IsCyclicElement

namespace IsDualizingElement
variable {A : Type*} [ResiduatedLatticeOps A] {f : A}
lemma rdiv_ldiv (hd : IsDualizingElement f) (x : A) : rdiv f (ldiv x f) = x := (hd x).1

lemma ldiv_rdiv (hd : IsDualizingElement f) (x : A) : ldiv (rdiv f x) f = x := (hd x).2
end IsDualizingElement

end ResiduatedLattice

namespace CommResiduatedLattice
lemma isCyclicElement {A : Type*} [CommResiduatedLattice A] (f : A) :
    ResiduatedLattice.IsCyclicElement f := fun _ ↦ rfl
end CommResiduatedLattice

end CyclicDualizingElements

section InvolutiveResiduatedSemigroups
namespace Order

/-- An involutive residuated lattice-ordered semigroup is a residuated lattice-ordered semigroup
$S$ equipped with an order-reversing involution ${\sim}$ (`InvolutionLattice S`) determining
left and right division via $x \backslash y = {\sim}({\sim}y \cdot x)$ and
$y / x = {\sim}(x \cdot {\sim}y)$. -/
@[ext]
class InvolutiveResiduatedSemigroup (S : Type*)
    extends ResiduatedLatticeSemigroup S, InvolutionLattice S where
  /-- Left division via involution and multiplication:
  $x \backslash y = {\sim}({\sim}y \cdot x)$. -/
  ldiv_eq_inv_mul : ∀ x y : S,
    ResiduatedSemigroup.ldiv x y = InvolutionLattice.inv (InvolutionLattice.inv y * x)
  /-- Right division via involution and multiplication:
  $y / x = {\sim}(x \cdot {\sim}y)$. -/
  rdiv_eq_inv_mul : ∀ x y : S,
    ResiduatedSemigroup.rdiv y x = InvolutionLattice.inv (x * InvolutionLattice.inv y)

namespace InvolutiveResiduatedSemigroup
variable {S : Type*} [InvolutiveResiduatedSemigroup S]

@[grind =] lemma inv_eq_inv (x : S) :
    InvolutiveResiduatedSemigroup.inv x = InvolutionLattice.inv x := rfl

/-- Left division into an involuted element: $x \backslash {\sim}y = {\sim}(y \cdot x)$. -/
theorem ldiv_inv_eq_inv_mul (x y : S) :
    ResiduatedSemigroup.ldiv x (InvolutionLattice.inv y) = InvolutionLattice.inv (y * x) := by
  rw [ldiv_eq_inv_mul, inv_eq_inv, inv_eq_inv, InvolutionLattice.inv_inv]

/-- Right division of an involuted element: ${\sim}x / y = {\sim}(y \cdot x)$. -/
theorem rdiv_inv_eq_inv_mul (x y : S) :
    ResiduatedSemigroup.rdiv (InvolutionLattice.inv x) y = InvolutionLattice.inv (y * x) := by
  rw [rdiv_eq_inv_mul, inv_eq_inv, inv_eq_inv, InvolutionLattice.inv_inv]

/-- Contraposition in an involutive residuated semigroup: $x \backslash {\sim}y = {\sim}x / y$. -/
theorem ldiv_inv_eq_rdiv_inv (x y : S) :
    ResiduatedSemigroup.ldiv x (InvolutionLattice.inv y) =
      ResiduatedSemigroup.rdiv (InvolutionLattice.inv x) y := by
  rw [ldiv_inv_eq_inv_mul, rdiv_inv_eq_inv_mul]

/-- Contraposition between left and right residuals: $a \backslash b = {\sim}a / {\sim}b$. -/
theorem ldiv_eq_rdiv_inv (a b : S) :
    ResiduatedSemigroup.ldiv a b =
      ResiduatedSemigroup.rdiv (InvolutionLattice.inv a) (InvolutionLattice.inv b) := by
  rw [← InvolutionLattice.inv_inv b, ldiv_inv_eq_rdiv_inv, InvolutionLattice.inv_inv]

/-- Multiplication recovery from left division: $x \cdot y = {\sim}(y \backslash {\sim}x)$. -/
theorem mul_eq_inv_ldiv (x y : S) :
    x * y = InvolutionLattice.inv (ResiduatedSemigroup.ldiv y (InvolutionLattice.inv x)) := by
  rw [ldiv_inv_eq_inv_mul, InvolutionLattice.inv_inv]

/-- Multiplication recovery from right division: $x \cdot y = {\sim}({\sim}y / x)$. -/
theorem mul_eq_inv_rdiv (x y : S) :
    x * y = InvolutionLattice.inv (ResiduatedSemigroup.rdiv (InvolutionLattice.inv y) x) := by
  rw [rdiv_inv_eq_inv_mul, InvolutionLattice.inv_inv]

end InvolutiveResiduatedSemigroup
end Order
end InvolutiveResiduatedSemigroups

section InvolutiveResiduatedLattices
namespace Order

/-- A (cyclic) involutive residuated lattice is a residuated lattice $A$ expanded by a unary
operation ${\sim} : A \to A$ satisfying double negation ${\sim}{\sim}x = x$ and contraposition
$x \backslash {\sim}y = {\sim}x / y$ for all $x, y \in A$. -/
@[ext]
class InvolutiveResiduatedLattice (A : Type*) extends ResiduatedLattice A where
  /-- The unary involution ${\sim}x$ on an involutive residuated lattice. -/
  inv : A → A
  /-- Double-negation law: ${\sim}{\sim}x = x$. -/
  inv_inv : ∀ x : A, inv (inv x) = x
  /-- Contraposition law: $x \backslash {\sim}y = {\sim}x / y$. -/
  ldiv_inv_eq_rdiv_inv : ∀ x y : A, ldiv x (inv y) = rdiv (inv x) y

attribute [simp, grind =] InvolutiveResiduatedLattice.inv_inv

/-- Every involutive residuated lattice-ordered semigroup possessing a two-sided multiplicative
identity `one` forms an `InvolutiveResiduatedLattice`. -/
@[instance_reducible]
def InvolutiveResiduatedSemigroup.toInvolutiveResiduatedLatticeOfUnit {S : Type*}
    [InvolutiveResiduatedSemigroup S] (one : S)
    (hone_mul : ∀ x : S, one * x = x) (hmul_one : ∀ x : S, x * one = x) :
    InvolutiveResiduatedLattice S :=
  { one := one, one_mul := hone_mul, mul_one := hmul_one,
    ldiv := ResiduatedSemigroup.ldiv, rdiv := ResiduatedSemigroup.rdiv,
    mul_le_iff_le_rdiv := ResiduatedSemigroup.mul_le_iff_le_rdiv,
    mul_le_iff_le_ldiv := ResiduatedSemigroup.mul_le_iff_le_ldiv,
    inv := InvolutionLattice.inv, inv_inv := InvolutionLattice.inv_inv,
    ldiv_inv_eq_rdiv_inv := InvolutiveResiduatedSemigroup.ldiv_inv_eq_rdiv_inv }

end Order

namespace Order.InvolutiveResiduatedLattice

section Calculus
variable {A : Type*} [InvolutiveResiduatedLattice A]

lemma inv_involutive : Function.Involutive (inv : A → A) := inv_inv

lemma inv_bijective : Function.Bijective (inv : A → A) := inv_involutive.bijective

@[simp, grind =] lemma inv_inj {x y : A} : inv x = inv y ↔ x = y :=
  inv_involutive.injective.eq_iff

/-- Left-residual representation of the involution: ${\sim}x = x \backslash {\sim}1$. -/
theorem inv_eq_ldiv_inv_one (x : A) : inv x = ldiv x (inv 1) :=
  (ResiduatedLattice.rdiv_one_right (inv x)).symm.trans (ldiv_inv_eq_rdiv_inv x 1).symm

/-- Right-residual representation of the involution: ${\sim}x = {\sim}1 / x$. -/
theorem inv_eq_rdiv_inv_one (x : A) : inv x = rdiv (inv 1) x :=
  (ResiduatedLattice.ldiv_one_left (inv x)).symm.trans (ldiv_inv_eq_rdiv_inv 1 x)

/-- The involution of an involutive residuated lattice reverses the lattice order. -/
theorem inv_antitone : Antitone (inv : A → A) := fun x y hxy ↦ by
  rw [inv_eq_ldiv_inv_one x, inv_eq_ldiv_inv_one y]
  exact ResiduatedLattice.ldiv_anti_left hxy (inv 1)

/-- Order-reversal equivalence for `inv`: ${\sim}x \le {\sim}y \iff y \le x$. -/
@[simp, grind =] theorem inv_le_inv_iff {x y : A} : inv x ≤ inv y ↔ y ≤ x :=
  ⟨fun h ↦ by simpa only [inv_inv] using inv_antitone h, fun h ↦ inv_antitone h⟩

lemma inv_le_iff_le_inv {x y : A} : inv x ≤ y ↔ inv y ≤ x :=
  ⟨fun h ↦ by simpa only [inv_inv] using inv_antitone h,
   fun h ↦ by simpa only [inv_inv] using inv_antitone h⟩

lemma le_inv_iff_inv_le {x y : A} : x ≤ inv y ↔ y ≤ inv x :=
  ⟨fun h ↦ by simpa only [inv_inv] using inv_antitone h,
   fun h ↦ by simpa only [inv_inv] using inv_antitone h⟩

/-- Every involutive residuated lattice is canonically an `InvolutionLattice` (`rfl`). -/
instance (priority := 100) toInvolutionLattice : InvolutionLattice A where
  inv := inv
  inv_antitone _ _ h := inv_antitone h
  inv_inv := inv_inv

@[simp, grind =] lemma involutionLattice_inv_eq (x : A) :
    InvolutionLattice.inv x = InvolutiveResiduatedLattice.inv x := rfl

/-- De Morgan join law: ${\sim}(x \sqcup y) = {\sim}x \sqcap {\sim}y$. -/
@[simp, grind =] theorem inv_sup (x y : A) : inv (x ⊔ y) = inv x ⊓ inv y :=
  InvolutionLattice.inv_sup x y

/-- De Morgan meet law: ${\sim}(x \sqcap y) = {\sim}x \sqcup {\sim}y$. -/
@[simp, grind =] theorem inv_inf (x y : A) : inv (x ⊓ y) = inv x ⊔ inv y :=
  InvolutionLattice.inv_inf x y

/-- Interdefinability of left division: $x \backslash y = {\sim}({\sim}y \cdot x)$. -/
theorem ldiv_eq_inv_mul (x y : A) : ldiv x y = inv (inv y * x) := by
  calc ldiv x y = ldiv x (ldiv (inv y) (inv 1)) := by rw [← inv_eq_ldiv_inv_one, inv_inv]
    _ = ldiv (inv y * x) (inv 1) := ResiduatedLattice.ldiv_ldiv (inv y) x (inv 1)
    _ = inv (inv y * x) := (inv_eq_ldiv_inv_one (inv y * x)).symm

/-- Interdefinability of right division: $y / x = {\sim}(x \cdot {\sim}y)$. -/
theorem rdiv_eq_inv_mul (x y : A) : rdiv y x = inv (x * inv y) := by
  calc rdiv y x = rdiv (rdiv (inv 1) (inv y)) x := by rw [← inv_eq_rdiv_inv_one, inv_inv]
    _ = rdiv (inv 1) (x * inv y) := ResiduatedLattice.rdiv_rdiv x (inv y) (inv 1)
    _ = inv (x * inv y) := (inv_eq_rdiv_inv_one (x * inv y)).symm

/-- Interdefinability of multiplication from left division:
$x \cdot y = {\sim}(y \backslash {\sim}x)$. -/
theorem mul_eq_inv_ldiv (x y : A) : x * y = inv (ldiv y (inv x)) := by
  rw [ldiv_eq_inv_mul, inv_inv, inv_inv]

/-- Interdefinability of multiplication from right division:
$x \cdot y = {\sim}({\sim}y / x)$. -/
theorem mul_eq_inv_rdiv (x y : A) : x * y = inv (rdiv (inv y) x) := by
  rw [rdiv_eq_inv_mul, inv_inv, inv_inv]

/-- Contraposition identity: $a \backslash b = {\sim}a / {\sim}b$. -/
theorem ldiv_eq_rdiv_inv (a b : A) : ldiv a b = rdiv (inv a) (inv b) := by
  rw [← inv_inv b, ldiv_inv_eq_rdiv_inv, inv_inv]

/-- Dual contraposition identity: $b / a = {\sim}b \backslash {\sim}a$. -/
theorem rdiv_eq_ldiv_inv (a b : A) : rdiv b a = ldiv (inv b) (inv a) := by
  rw [ldiv_eq_rdiv_inv (inv b) (inv a), inv_inv, inv_inv]

/-- Every unital `InvolutiveResiduatedLattice` is canonically an `InvolutiveResiduatedSemigroup`. -/
instance (priority := 100) toInvolutiveResiduatedSemigroup : InvolutiveResiduatedSemigroup A where
  ldiv_eq_inv_mul := ldiv_eq_inv_mul
  rdiv_eq_inv_mul := rdiv_eq_inv_mul

/-- In any involutive residuated lattice, $f = {\sim}1$ is a cyclic element. -/
theorem isCyclicElement_inv_one : ResiduatedLattice.IsCyclicElement (inv (1 : A)) :=
  fun x ↦ (inv_eq_ldiv_inv_one x).symm.trans (inv_eq_rdiv_inv_one x)

/-- In any involutive residuated lattice, $f = {\sim}1$ is a dualizing element. -/
theorem isDualizingElement_inv_one : ResiduatedLattice.IsDualizingElement (inv (1 : A)) :=
  fun x ↦ ⟨by rw [← inv_eq_ldiv_inv_one, ← inv_eq_rdiv_inv_one, inv_inv],
    by rw [← inv_eq_rdiv_inv_one, ← inv_eq_ldiv_inv_one, inv_inv]⟩
end Calculus

section ConstructorsAndDuality
variable {A : Type*} [ResiduatedLattice A]

/-- Construct an `InvolutiveResiduatedLattice` on a residuated lattice $A$ from a cyclic dualizing
element $f \in A$ via ${\sim}x := x \backslash f$. -/
@[instance_reducible]
def ofCyclicDualizing (f : A) (hcyc : ResiduatedLattice.IsCyclicElement f)
    (hdual : ResiduatedLattice.IsDualizingElement f) : InvolutiveResiduatedLattice A where
  inv x := ldiv x f
  inv_inv x := by rw [hcyc x, hdual.ldiv_rdiv]
  ldiv_inv_eq_rdiv_inv x y := by
    calc ldiv x (ldiv y f) = ldiv (y * x) f := ResiduatedLattice.ldiv_ldiv y x f
      _ = rdiv f (y * x) := hcyc (y * x)
      _ = rdiv (rdiv f x) y := (ResiduatedLattice.rdiv_rdiv y x f).symm
      _ = rdiv (ldiv x f) y := by rw [← hcyc x]

lemma ofCyclicDualizing_def (f : A) (hcyc : ResiduatedLattice.IsCyclicElement f)
    (hdual : ResiduatedLattice.IsDualizingElement f) :
    (@inv A (ofCyclicDualizing f hcyc hdual)) = fun x ↦ ldiv x f := rfl

@[simp] lemma inv_ofCyclicDualizing (f : A) (hcyc : ResiduatedLattice.IsCyclicElement f)
    (hdual : ResiduatedLattice.IsDualizingElement f) (x : A) :
    @inv A (ofCyclicDualizing f hcyc hdual) x = ldiv x f := rfl

/-- In `InvolutiveResiduatedLattice.ofCyclicDualizing f hcyc hdual`, ${\sim}1 = f$. -/
theorem inv_one_ofCyclicDualizing (f : A) (hcyc : ResiduatedLattice.IsCyclicElement f)
    (hdual : ResiduatedLattice.IsDualizingElement f) :
    @inv A (ofCyclicDualizing f hcyc hdual) 1 = f := ResiduatedLattice.ldiv_one_left f

variable (A) in
/-- Term-equivalence bijection on a fixed residuated lattice $A$ between involutive residuated
lattice expansions ${\sim} : A \to A$ and cyclic dualizing constants $f \in A$. -/
def invEquivCyclicDualizing :
    {inv : A → A // (∀ x : A, inv (inv x) = x) ∧ ∀ x y : A, ldiv x (inv y) = rdiv (inv x) y} ≃
      {f : A // ResiduatedLattice.IsCyclicElement f ∧ ResiduatedLattice.IsDualizingElement f} where
  toFun s :=
    let inst : InvolutiveResiduatedLattice A := ⟨s.val, s.property.1, s.property.2⟩
    ⟨s.val 1, @isCyclicElement_inv_one A inst, @isDualizingElement_inv_one A inst⟩
  invFun p :=
    let inst := ofCyclicDualizing p.val p.property.1 p.property.2
    ⟨fun x ↦ ldiv x p.val, @InvolutiveResiduatedLattice.inv_inv A inst,
      @InvolutiveResiduatedLattice.ldiv_inv_eq_rdiv_inv A inst⟩
  left_inv s :=
    let inst : InvolutiveResiduatedLattice A := ⟨s.val, s.property.1, s.property.2⟩
    Subtype.ext (funext fun x ↦ (@inv_eq_ldiv_inv_one A inst x).symm)
  right_inv p := Subtype.ext (ResiduatedLattice.ldiv_one_left p.val)

@[simp, grind =] lemma invEquivCyclicDualizing_apply_coe
    (s : {inv : A → A //
      (∀ x : A, inv (inv x) = x) ∧ ∀ x y : A, ldiv x (inv y) = rdiv (inv x) y}) :
    (invEquivCyclicDualizing A s).val = s.val 1 := rfl

@[simp, grind =] lemma invEquivCyclicDualizing_symm_apply_coe
    (p : {f : A // ResiduatedLattice.IsCyclicElement f ∧ ResiduatedLattice.IsDualizingElement f})
    (x : A) : ((invEquivCyclicDualizing A).symm p).val x = ldiv x p.val := rfl

end ConstructorsAndDuality
end Order.InvolutiveResiduatedLattice
end InvolutiveResiduatedLattices

section OddInvolutiveResiduatedLattices

namespace Order.InvolutiveResiduatedLattice

/-- An involutive residuated lattice $A$ is odd if ${\sim}1 = 1$. -/
def IsOdd (A : Type*) [InvolutiveResiduatedLattice A] : Prop := inv (1 : A) = 1

lemma isOdd_def (A : Type*) [InvolutiveResiduatedLattice A] : IsOdd A = (inv (1 : A) = 1) := rfl

@[simp, grind =] lemma isOdd_iff {A : Type*} [InvolutiveResiduatedLattice A] :
    IsOdd A ↔ inv (1 : A) = 1 := Iff.rfl

namespace IsOdd
variable {A : Type*} [InvolutiveResiduatedLattice A]
/-- In an odd involutive residuated lattice, ${\sim}x = x \backslash 1$. -/
theorem inv_eq_ldiv_one (h : IsOdd A) (x : A) : inv x = ldiv x 1 := by
  rw [inv_eq_ldiv_inv_one, h]

/-- In an odd involutive residuated lattice, ${\sim}x = 1 / x$. -/
theorem inv_eq_rdiv_one (h : IsOdd A) (x : A) : inv x = rdiv 1 x := by
  rw [inv_eq_rdiv_inv_one, h]

/-- In an odd involutive residuated lattice, $x \backslash 1 = 1 / x$ for all $x \in A$. -/
theorem ldiv_one_eq_rdiv_one (h : IsOdd A) (x : A) : ldiv x 1 = rdiv 1 x :=
  (h.inv_eq_ldiv_one x).symm.trans (h.inv_eq_rdiv_one x)

/-- In an odd involutive residuated lattice, $(x \backslash 1) \backslash 1 = x$. -/
theorem ldiv_ldiv_one (h : IsOdd A) (x : A) : ldiv (ldiv x 1) 1 = x := by
  rw [← h.inv_eq_ldiv_one, ← h.inv_eq_ldiv_one, inv_inv]
end IsOdd

/-- Construct an odd `InvolutiveResiduatedLattice` from a `ResiduatedLattice` satisfying
$x \backslash 1 = 1 / x$ and $(x \backslash 1) \backslash 1 = x$ for all $x \in A$. -/
@[instance_reducible]
def ofOdd {A : Type*} [ResiduatedLattice A]
    (h : ∀ x : A, ldiv x 1 = rdiv 1 x ∧ ldiv (ldiv x 1) 1 = x) : InvolutiveResiduatedLattice A :=
  ofCyclicDualizing 1 (fun x ↦ (h x).1) fun x ↦
    ⟨by rw [← (h (ldiv x 1)).1, (h x).2], by rw [← (h x).1, (h x).2]⟩

lemma ofOdd_def {A : Type*} [ResiduatedLattice A]
    (h : ∀ x : A, ldiv x 1 = rdiv 1 x ∧ ldiv (ldiv x 1) 1 = x) :
    (@inv A (ofOdd h)) = fun x ↦ ldiv x 1 := rfl

@[simp] lemma inv_ofOdd {A : Type*} [ResiduatedLattice A]
    (h : ∀ x : A, ldiv x 1 = rdiv 1 x ∧ ldiv (ldiv x 1) 1 = x) (x : A) :
    @inv A (ofOdd h) x = ldiv x 1 := rfl

/-- The involutive residuated lattice constructed by `ofOdd` satisfies `IsOdd`. -/
theorem isOdd_ofOdd {A : Type*} [ResiduatedLattice A]
    (h : ∀ x : A, ldiv x 1 = rdiv 1 x ∧ ldiv (ldiv x 1) 1 = x) : @IsOdd A (ofOdd h) :=
  ResiduatedLattice.ldiv_one_left 1

/-- Construct an odd `InvolutiveResiduatedLattice` from a `CommResiduatedLattice` satisfying
$(x \Rightarrow 1) \Rightarrow 1 = x$ for all $x \in A$. -/
@[instance_reducible]
def ofCommOdd {A : Type*} [CommResiduatedLattice A]
    (h : ∀ x : A, (x ⇨ 1) ⇨ 1 = x) : InvolutiveResiduatedLattice A :=
  ofOdd fun x ↦ ⟨rfl, h x⟩

lemma ofCommOdd_def {A : Type*} [CommResiduatedLattice A] (h : ∀ x : A, (x ⇨ 1) ⇨ 1 = x) :
    (@inv A (ofCommOdd h)) = fun x ↦ x ⇨ 1 := rfl

lemma inv_ofCommOdd {A : Type*} [CommResiduatedLattice A]
    (h : ∀ x : A, (x ⇨ 1) ⇨ 1 = x) (x : A) : @inv A (ofCommOdd h) x = x ⇨ 1 := rfl

/-- The involutive residuated lattice constructed by `ofCommOdd` satisfies `IsOdd`. -/
theorem isOdd_ofCommOdd {A : Type*} [CommResiduatedLattice A] (h : ∀ x : A, (x ⇨ 1) ⇨ 1 = x) :
    @IsOdd A (ofCommOdd h) := isOdd_ofOdd fun x ↦ ⟨rfl, h x⟩

end Order.InvolutiveResiduatedLattice

namespace ResiduatedLattice.IntRL
/-- `IntRL` ($\mathbb{Z}$) forms an odd involutive residuated lattice under ${\sim}x = -x$. -/
instance instInvolutiveResiduatedLattice : InvolutiveResiduatedLattice IntRL where
  inv x := ⟨-x.val⟩
  inv_inv x := ext (Int.neg_neg x.val)
  ldiv_inv_eq_rdiv_inv x y := ext (show -x.val + -y.val = -x.val - y.val by omega)

@[simp, grind =] lemma val_involutiveInv (x : IntRL) :
    (InvolutiveResiduatedLattice.inv x).val = -x.val := rfl

/-- The integer involutive residuated lattice `IntRL` is odd (${\sim}0 = 0$). -/
theorem isOdd : InvolutiveResiduatedLattice.IsOdd IntRL := rfl

/-- Every element $k \in \mathbb{Z}$ of `IntRL` is dualizing. -/
theorem isDualizingElement (f : IntRL) : ResiduatedLattice.IsDualizingElement f :=
  fun x ↦ ⟨ext (show f.val - (-x.val + f.val) = x.val by omega),
    ext (show -(f.val - x.val) + f.val = x.val by omega)⟩
end ResiduatedLattice.IntRL

namespace Order.InvolutiveResiduatedLattice
/-- Non-vacuity witness: there exists a nontrivial odd involutive residuated lattice. -/
theorem exists_isOdd :
    ∃ (A : Type) (_ : Nontrivial A) (_ : InvolutiveResiduatedLattice A), IsOdd A :=
  ⟨ResiduatedLattice.IntRL, inferInstance, inferInstance, ResiduatedLattice.IntRL.isOdd⟩

/-- Non-tautology witness: there exists a nontrivial non-odd involutive residuated lattice. -/
theorem exists_not_isOdd :
    ∃ (A : Type) (_ : Nontrivial A) (_ : InvolutiveResiduatedLattice A), ¬ IsOdd A := by
  let f : ResiduatedLattice.IntRL := ⟨1⟩
  let inst := ofCyclicDualizing f (ResiduatedLattice.IntRL.isComm.isCyclicElement f)
    (ResiduatedLattice.IntRL.isDualizingElement f)
  refine ⟨ResiduatedLattice.IntRL, inferInstance, inst, ?_⟩
  rw [@isOdd_iff _ inst, inv_one_ofCyclicDualizing]
  exact fun h ↦ absurd (congrArg ResiduatedLattice.IntRL.val h) (by decide)
end Order.InvolutiveResiduatedLattice

end OddInvolutiveResiduatedLattices

section InvolutiveDoubleDivision

namespace Order.ResiduatedLatticeSemigroup.DoubleDivImage
variable {S : Type*} [InvolutiveResiduatedSemigroup S] {p : S}

/-- For a positive idempotent $p \in S$, `DoubleDivImage p` is closed under ${\sim}$. -/
theorem inv_mem (hp : IsPositiveIdempotent p) {a : S} (ha : a * p = a ∧ p * a = a) :
    InvolutionLattice.inv a * p = InvolutionLattice.inv a ∧
      p * InvolutionLattice.inv a = InvolutionLattice.inv a := by
  have hldiv : ResiduatedSemigroup.ldiv p a = a := hp.mul_left_eq_self_iff_ldiv_eq_self.mp ha.2
  have hrdiv : ResiduatedSemigroup.rdiv a p = a := hp.mul_right_eq_self_iff_rdiv_eq_self.mp ha.1
  rw [InvolutiveResiduatedSemigroup.ldiv_eq_inv_mul, InvolutiveResiduatedSemigroup.inv_eq_inv,
    InvolutiveResiduatedSemigroup.inv_eq_inv] at hldiv
  rw [InvolutiveResiduatedSemigroup.rdiv_eq_inv_mul, InvolutiveResiduatedSemigroup.inv_eq_inv,
    InvolutiveResiduatedSemigroup.inv_eq_inv] at hrdiv
  exact ⟨by simpa only [InvolutionLattice.inv_inv] using congrArg InvolutionLattice.inv hldiv,
    by simpa only [InvolutionLattice.inv_inv] using congrArg InvolutionLattice.inv hrdiv⟩

/-- For a positive idempotent $p \in S$ in an `InvolutiveResiduatedSemigroup`, `DoubleDivImage p`
forms an `InvolutiveResiduatedLattice` with unit $p$ and operations inherited from $S$. -/
@[instance_reducible]
def instInvolutiveResiduatedLattice (hp : IsPositiveIdempotent p) :
    InvolutiveResiduatedLattice (DoubleDivImage p) :=
  { instResiduatedLattice hp with
    inv x := ⟨InvolutionLattice.inv x.val, inv_mem hp x.property⟩
    inv_inv x := ext (InvolutionLattice.inv_inv x.val)
    ldiv_inv_eq_rdiv_inv x y :=
        ext (InvolutiveResiduatedSemigroup.ldiv_inv_eq_rdiv_inv x.val y.val) }

@[simp, grind =] lemma val_inv {hp : IsPositiveIdempotent p} (x : DoubleDivImage p) :
    (@InvolutiveResiduatedLattice.inv _ (instInvolutiveResiduatedLattice hp) x).val =
      InvolutionLattice.inv x.val := rfl

end Order.ResiduatedLatticeSemigroup.DoubleDivImage
end InvolutiveDoubleDivision

section DualAddition

namespace Order.InvolutiveResiduatedLattice
variable {A : Type*} [InvolutiveResiduatedLattice A]

/-- Dual addition (multiplicative disjunction) $a \oplus b := {\sim}({\sim}b \cdot {\sim}a)$. -/
def dualAdd (a b : A) : A := inv (inv b * inv a)

lemma dualAdd_def (a b : A) : dualAdd a b = inv (inv b * inv a) := rfl

@[simp, grind =] lemma inv_dualAdd (a b : A) : inv (dualAdd a b) = inv b * inv a :=
  inv_inv (inv b * inv a)

/-- Dual addition is associative: $(a \oplus b) \oplus c = a \oplus (b \oplus c)$. -/
theorem dualAdd_assoc (a b c : A) : dualAdd (dualAdd a b) c = dualAdd a (dualAdd b c) := by
  rw [dualAdd_def (dualAdd a b) c, inv_dualAdd, ← mul_assoc, ← inv_dualAdd b c, ← dualAdd_def]

/-- Right identity law for dual addition at $f = {\sim}1$: $a \oplus {\sim}1 = a$. -/
@[simp, grind =] theorem dualAdd_inv_one_right (a : A) : dualAdd a (inv 1) = a := by
  rw [dualAdd_def, inv_inv, one_mul, inv_inv]

/-- Left identity law for dual addition at $f = {\sim}1$: ${\sim}1 \oplus a = a$. -/
@[simp, grind =] theorem inv_one_dualAdd_left (a : A) : dualAdd (inv 1) a = a := by
  rw [dualAdd_def, inv_inv, mul_one, inv_inv]

/-- Dual addition is monotone in both arguments. -/
theorem dualAdd_mono {a₁ a₂ b₁ b₂ : A} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    dualAdd a₁ b₁ ≤ dualAdd a₂ b₂ :=
  inv_antitone (ResiduatedLattice.mul_le_mul (inv_antitone hb) (inv_antitone ha))

lemma dualAdd_mono_left {a₁ a₂ : A} (h : a₁ ≤ a₂) (b : A) : dualAdd a₁ b ≤ dualAdd a₂ b :=
  dualAdd_mono h le_rfl

lemma dualAdd_mono_right (a : A) {b₁ b₂ : A} (h : b₁ ≤ b₂) : dualAdd a b₁ ≤ dualAdd a b₂ :=
  dualAdd_mono le_rfl h

/-- Dual addition distributes over binary meets on the left. -/
@[simp, grind =] theorem dualAdd_inf_left (a b c : A) :
    dualAdd (a ⊓ b) c = dualAdd a c ⊓ dualAdd b c := by
  rw [dualAdd_def, inv_inf, ResiduatedLattice.mul_sup, inv_sup, ← dualAdd_def, ← dualAdd_def]

/-- Dual addition distributes over binary meets on the right. -/
@[simp, grind =] theorem dualAdd_inf_right (a b c : A) :
    dualAdd a (b ⊓ c) = dualAdd a b ⊓ dualAdd a c := by
  rw [dualAdd_def, inv_inf, ResiduatedLattice.sup_mul, inv_sup, ← dualAdd_def, ← dualAdd_def]

/-- Left-residual representation of dual addition: $a \oplus b = ({\sim}a) \backslash b$. -/
theorem dualAdd_eq_ldiv_inv (a b : A) : dualAdd a b = ldiv (inv a) b :=
  (ldiv_eq_inv_mul (inv a) b).symm

/-- Right-residual representation of dual addition: $a \oplus b = a / ({\sim}b)$. -/
theorem dualAdd_eq_rdiv_inv (a b : A) : dualAdd a b = rdiv a (inv b) :=
  (rdiv_eq_inv_mul (inv b) a).symm

/-- Representation of dual addition via left division and ${\sim}1$:
$a \oplus b = (a \backslash {\sim}1) \backslash b$. -/
theorem dualAdd_eq_ldiv_ldiv_inv_one (a b : A) : dualAdd a b = ldiv (ldiv a (inv 1)) b := by
  rw [dualAdd_eq_ldiv_inv, ← inv_eq_ldiv_inv_one]

/-- Both left-residual representations $({\sim}a) \backslash b$ and
$(a \backslash {\sim}1) \backslash b$ equal $a \oplus b$. -/
theorem dualAdd_eq_ldiv (a b : A) :
    dualAdd a b = ldiv (inv a) b ∧ dualAdd a b = ldiv (ldiv a (inv 1)) b :=
  ⟨dualAdd_eq_ldiv_inv a b, dualAdd_eq_ldiv_ldiv_inv_one a b⟩

/-- Left dual addition with `1`: $1 \oplus b = ({\sim}1) \backslash b$. -/
theorem one_dualAdd (b : A) : dualAdd 1 b = ldiv (inv 1) b := dualAdd_eq_ldiv_inv 1 b

/-- Right dual addition with `1`: $a \oplus 1 = a / ({\sim}1)$. -/
theorem dualAdd_one (a : A) : dualAdd a 1 = rdiv a (inv 1) := dualAdd_eq_rdiv_inv a 1

/-- In a commutative involutive residuated lattice, dual addition is commutative. -/
theorem dualAdd_comm (hcomm : ResiduatedLattice.IsComm A) (a b : A) :
    dualAdd a b = dualAdd b a := by
  rw [dualAdd_def, dualAdd_def, hcomm (inv b) (inv a)]

/-- In a commutative involutive residuated lattice, $a \oplus b = b / ({\sim}a)$. -/
theorem dualAdd_eq_rdiv_inv_comm (hcomm : ResiduatedLattice.IsComm A) (a b : A) :
    dualAdd a b = rdiv b (inv a) := by rw [dualAdd_comm hcomm, dualAdd_eq_rdiv_inv]

/-- In a commutative involutive residuated lattice, $a \oplus b = ({\sim}b) \backslash a$. -/
theorem dualAdd_eq_ldiv_inv_comm (hcomm : ResiduatedLattice.IsComm A) (a b : A) :
    dualAdd a b = ldiv (inv b) a := by rw [dualAdd_comm hcomm, dualAdd_eq_ldiv_inv]

end Order.InvolutiveResiduatedLattice
end DualAddition

section BundledMorphisms
namespace Order

/-- Bundled homomorphism between algebras equipped with `ResiduatedLatticeOps`, preserving `⊔`,
`⊓`, `*`, `1`, `ldiv`, and `rdiv`. -/
structure ResiduatedLatticeHom (A B : Type*)
    [ResiduatedLatticeOps A] [ResiduatedLatticeOps B] where
  /-- Underlying function of a residuated lattice homomorphism. -/
  toFun : A → B
  /-- Preservation of binary joins `⊔`. -/
  map_sup' : ∀ x y : A, toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Preservation of binary meets `⊓`. -/
  map_inf' : ∀ x y : A, toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preservation of monoidal multiplication `*`. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  /-- Preservation of the monoidal identity `1`. -/
  map_one' : toFun 1 = 1
  /-- Preservation of left division `ldiv`. -/
  map_ldiv' : ∀ x y : A, toFun (ldiv x y) = ldiv (toFun x) (toFun y)
  /-- Preservation of right division `rdiv`. -/
  map_rdiv' : ∀ x y : A, toFun (rdiv x y) = rdiv (toFun x) (toFun y)

namespace ResiduatedLatticeHom
section Basic
variable {A B C : Type*} [ResiduatedLatticeOps A] [ResiduatedLatticeOps B] [ResiduatedLatticeOps C]

/-- `FunLike` instance coercing a `ResiduatedLatticeHom` to a function. -/
instance instFunLike : FunLike (ResiduatedLatticeHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] lemma mk_apply (f : A → B) (hsup hinf hmul hone hldiv hrdiv) (x : A) :
    (⟨f, hsup, hinf, hmul, hone, hldiv, hrdiv⟩ : ResiduatedLatticeHom A B) x = f x := rfl

@[ext] theorem ext {f g : ResiduatedLatticeHom A B} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

section Simp
variable (f : ResiduatedLatticeHom A B)
@[simp] lemma toFun_eq_coe : f.toFun = f := rfl

@[simp, grind =] theorem map_sup (x y : A) : f (x ⊔ y) = f x ⊔ f y := f.map_sup' x y

@[simp, grind =] theorem map_inf (x y : A) : f (x ⊓ y) = f x ⊓ f y := f.map_inf' x y

@[simp, grind =] theorem map_mul (x y : A) : f (x * y) = f x * f y := f.map_mul' x y

@[simp, grind =] theorem map_one : f 1 = 1 := f.map_one'

@[simp, grind =] theorem map_ldiv (x y : A) : f (ldiv x y) = ldiv (f x) (f y) := f.map_ldiv' x y

@[simp, grind =] theorem map_rdiv (x y : A) : f (rdiv x y) = rdiv (f x) (f y) := f.map_rdiv' x y

/-- Every residuated lattice homomorphism is order-preserving. -/
theorem map_le_map {x y : A} (h : x ≤ y) : f x ≤ f y :=
  inf_eq_left.mp (by rw [← f.map_inf, inf_eq_left.mpr h])

/-- Monotonicity of a bundled residuated lattice homomorphism. -/
theorem monotone : Monotone f := fun _ _ h ↦ f.map_le_map h
end Simp

variable (A) in
/-- Identity homomorphism on an algebra with `ResiduatedLatticeOps`. -/
protected def id : ResiduatedLatticeHom A A :=
  ⟨fun x ↦ x, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem id_apply (x : A) : ResiduatedLatticeHom.id A x = x := rfl

/-- Composition of bundled residuated lattice homomorphisms. -/
def comp (g : ResiduatedLatticeHom B C) (f : ResiduatedLatticeHom A B) :
    ResiduatedLatticeHom A C :=
  ⟨fun x ↦ g (f x), fun x y ↦ by rw [f.map_sup, g.map_sup],
    fun x y ↦ by rw [f.map_inf, g.map_inf], fun x y ↦ by rw [f.map_mul, g.map_mul],
    by rw [f.map_one, g.map_one], fun x y ↦ by rw [f.map_ldiv, g.map_ldiv],
    fun x y ↦ by rw [f.map_rdiv, g.map_rdiv]⟩

@[simp, grind =] theorem comp_apply (g : ResiduatedLatticeHom B C) (f : ResiduatedLatticeHom A B)
    (x : A) : g.comp f x = g (f x) := rfl

@[simp] theorem comp_id (f : ResiduatedLatticeHom A B) :
    f.comp (ResiduatedLatticeHom.id A) = f := ext fun _ ↦ rfl

@[simp] theorem id_comp (f : ResiduatedLatticeHom A B) :
    (ResiduatedLatticeHom.id B).comp f = f := ext fun _ ↦ rfl
end Basic

/-- A residuated lattice homomorphism between involutive residuated lattices preserves `inv` iff it
preserves `inv 1`. -/
theorem map_inv_iff_map_inv_one {A B : Type*} [InvolutiveResiduatedLattice A]
    [InvolutiveResiduatedLattice B] (f : ResiduatedLatticeHom A B) :
    (∀ x : A, f (InvolutiveResiduatedLattice.inv x) = InvolutiveResiduatedLattice.inv (f x)) ↔
      f (InvolutiveResiduatedLattice.inv 1) = InvolutiveResiduatedLattice.inv 1 := by
  refine ⟨fun h ↦ by simpa only [f.map_one] using h 1, fun h1 x ↦ ?_⟩
  rw [InvolutiveResiduatedLattice.inv_eq_ldiv_inv_one x, f.map_ldiv, h1,
    ← InvolutiveResiduatedLattice.inv_eq_ldiv_inv_one]
end ResiduatedLatticeHom

/-- Bundled isomorphism between algebras equipped with `ResiduatedLatticeOps`, consisting of an
equivalence `A ≃ B` preserving `⊔`, `⊓`, `*`, `1`, `ldiv`, and `rdiv`. -/
structure ResiduatedLatticeEquiv (A B : Type*)
    [ResiduatedLatticeOps A] [ResiduatedLatticeOps B] extends A ≃ B where
  /-- Preservation of binary joins `⊔`. -/
  map_sup' : ∀ x y : A, toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Preservation of binary meets `⊓`. -/
  map_inf' : ∀ x y : A, toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preservation of monoidal multiplication `*`. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  /-- Preservation of the monoidal identity `1`. -/
  map_one' : toFun 1 = 1
  /-- Preservation of left division `ldiv`. -/
  map_ldiv' : ∀ x y : A, toFun (ldiv x y) = ldiv (toFun x) (toFun y)
  /-- Preservation of right division `rdiv`. -/
  map_rdiv' : ∀ x y : A, toFun (rdiv x y) = rdiv (toFun x) (toFun y)

namespace ResiduatedLatticeEquiv
variable {A B C : Type*} [ResiduatedLatticeOps A] [ResiduatedLatticeOps B] [ResiduatedLatticeOps C]

/-- `EquivLike` instance on `ResiduatedLatticeEquiv A B`. -/
instance instEquivLike : EquivLike (ResiduatedLatticeEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.ext (congrFun h₁)

@[ext] theorem ext {e₁ e₂ : ResiduatedLatticeEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

section Simp
variable (e : ResiduatedLatticeEquiv A B)
@[simp] lemma toEquiv_apply (x : A) : e.toEquiv x = e x := rfl

/-- Underlying `ResiduatedLatticeHom` of a `ResiduatedLatticeEquiv`. -/
def toResiduatedLatticeHom : ResiduatedLatticeHom A B :=
  ⟨e, e.map_sup', e.map_inf', e.map_mul', e.map_one', e.map_ldiv', e.map_rdiv'⟩

@[simp, grind =] lemma toResiduatedLatticeHom_apply (x : A) : e.toResiduatedLatticeHom x = e x :=
  rfl

@[simp, grind =] theorem map_sup (x y : A) : e (x ⊔ y) = e x ⊔ e y := e.map_sup' x y

@[simp, grind =] theorem map_inf (x y : A) : e (x ⊓ y) = e x ⊓ e y := e.map_inf' x y

@[simp, grind =] theorem map_mul (x y : A) : e (x * y) = e x * e y := e.map_mul' x y

@[simp, grind =] theorem map_one : e 1 = 1 := e.map_one'

@[simp, grind =] theorem map_ldiv (x y : A) : e (ldiv x y) = ldiv (e x) (e y) := e.map_ldiv' x y

@[simp, grind =] theorem map_rdiv (x y : A) : e (rdiv x y) = rdiv (e x) (e y) := e.map_rdiv' x y

@[simp, grind =] theorem map_le_map_iff {x y : A} : e x ≤ e y ↔ x ≤ y :=
  ⟨fun h ↦ inf_eq_left.mp (EquivLike.injective e (by rw [e.map_inf, inf_eq_left.mpr h])),
   fun h ↦ e.toResiduatedLatticeHom.map_le_map h⟩
end Simp

variable (A) in
/-- Identity isomorphism on an algebra with `ResiduatedLatticeOps`. -/
def refl : ResiduatedLatticeEquiv A A :=
  { Equiv.refl A with
    map_sup' _ _ := rfl, map_inf' _ _ := rfl, map_mul' _ _ := rfl,
    map_one' := rfl, map_ldiv' _ _ := rfl, map_rdiv' _ _ := rfl }

@[simp, grind =] theorem refl_apply (x : A) : refl A x = x := rfl

/-- Inverse isomorphism of a `ResiduatedLatticeEquiv`. -/
def symm (e : ResiduatedLatticeEquiv A B) : ResiduatedLatticeEquiv B A :=
  have hr : ∀ z : B, e (e.toEquiv.symm.toFun z) = z := e.right_inv
  { toEquiv := e.toEquiv.symm
    map_sup' _ _ := EquivLike.injective e <| by rw [e.map_sup, hr, hr, hr]
    map_inf' _ _ := EquivLike.injective e <| by rw [e.map_inf, hr, hr, hr]
    map_mul' _ _ := EquivLike.injective e <| by rw [e.map_mul, hr, hr, hr]
    map_one' := EquivLike.injective e <| by rw [e.map_one, hr]
    map_ldiv' _ _ := EquivLike.injective e <| by rw [e.map_ldiv, hr, hr, hr]
    map_rdiv' _ _ := EquivLike.injective e <| by rw [e.map_rdiv, hr, hr, hr] }

@[simp] lemma toEquiv_symm (e : ResiduatedLatticeEquiv A B) :
    (symm e).toEquiv = e.toEquiv.symm := rfl

@[simp, grind =] theorem symm_apply_apply (e : ResiduatedLatticeEquiv A B) (x : A) :
    e.symm (e x) = x := e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : ResiduatedLatticeEquiv A B) (y : B) :
    e (e.symm y) = y := e.right_inv y

@[simp] theorem symm_symm (e : ResiduatedLatticeEquiv A B) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Transitive composition of two `ResiduatedLatticeEquiv`s. -/
def trans (e₁ : ResiduatedLatticeEquiv A B) (e₂ : ResiduatedLatticeEquiv B C) :
    ResiduatedLatticeEquiv A C :=
  let hom := e₂.toResiduatedLatticeHom.comp e₁.toResiduatedLatticeHom
  { e₁.toEquiv.trans e₂.toEquiv with
    map_sup' := hom.map_sup, map_inf' := hom.map_inf, map_mul' := hom.map_mul,
    map_one' := hom.map_one, map_ldiv' := hom.map_ldiv, map_rdiv' := hom.map_rdiv }

@[simp, grind =] theorem trans_apply (e₁ : ResiduatedLatticeEquiv A B)
    (e₂ : ResiduatedLatticeEquiv B C) (x : A) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Construct a `ResiduatedLatticeEquiv` from a bijective `ResiduatedLatticeHom`. -/
noncomputable def ofBijective (f : ResiduatedLatticeHom A B) (hf : Function.Bijective f) :
    ResiduatedLatticeEquiv A B :=
  { Equiv.ofBijective f hf with
    map_sup' := f.map_sup, map_inf' := f.map_inf, map_mul' := f.map_mul,
    map_one' := f.map_one, map_ldiv' := f.map_ldiv, map_rdiv' := f.map_rdiv }

@[simp, grind =] theorem ofBijective_apply (f : ResiduatedLatticeHom A B)
    (hf : Function.Bijective f) (x : A) : ofBijective f hf x = f x := rfl

/-- Equivalence transfer for `ResiduatedLattice.IsCyclicElement`. -/
theorem isCyclicElement_map_iff (e : ResiduatedLatticeEquiv A B) {f : A} :
    ResiduatedLattice.IsCyclicElement (e f) ↔ ResiduatedLattice.IsCyclicElement f := by
  rw [ResiduatedLattice.isCyclicElement_iff, ResiduatedLattice.isCyclicElement_iff]
  exact ⟨fun h x ↦ EquivLike.injective e (by rw [e.map_ldiv, e.map_rdiv, h (e x)]),
    fun h y ↦ by rw [← e.apply_symm_apply y, ← e.map_ldiv, ← e.map_rdiv, h]⟩

/-- Equivalence transfer for `ResiduatedLattice.IsDualizingElement`. -/
theorem isDualizingElement_map_iff (e : ResiduatedLatticeEquiv A B) {f : A} :
    ResiduatedLattice.IsDualizingElement (e f) ↔ ResiduatedLattice.IsDualizingElement f := by
  rw [ResiduatedLattice.isDualizingElement_iff, ResiduatedLattice.isDualizingElement_iff]
  refine ⟨fun h x ↦ ⟨EquivLike.injective e ?_, EquivLike.injective e ?_⟩, fun h y ↦ ⟨?_, ?_⟩⟩
  · rw [e.map_rdiv, e.map_ldiv, (h (e x)).1]
  · rw [e.map_ldiv, e.map_rdiv, (h (e x)).2]
  · rw [← e.apply_symm_apply y, ← e.map_ldiv, ← e.map_rdiv, (h (e.symm y)).1, e.apply_symm_apply]
  · rw [← e.apply_symm_apply y, ← e.map_rdiv, ← e.map_ldiv, (h (e.symm y)).2, e.apply_symm_apply]
end ResiduatedLatticeEquiv

/-- Bundled homomorphism between involutive residuated lattices, preserving `⊔`, `⊓`, `*`, `1`,
`ldiv`, `rdiv`, and `inv`. -/
structure InvolutiveResiduatedLatticeHom (A B : Type*)
    [InvolutiveResiduatedLattice A] [InvolutiveResiduatedLattice B]
    extends ResiduatedLatticeHom A B where
  /-- Preservation of the involution ${\sim}$. -/
  map_inv' : ∀ x : A,
    toFun (InvolutiveResiduatedLattice.inv x) = InvolutiveResiduatedLattice.inv (toFun x)

namespace InvolutiveResiduatedLatticeHom
variable {A B C : Type*} [InvolutiveResiduatedLattice A] [InvolutiveResiduatedLattice B]
  [InvolutiveResiduatedLattice C]

/-- `FunLike` instance on `InvolutiveResiduatedLatticeHom A B`. -/
instance instFunLike : FunLike (InvolutiveResiduatedLatticeHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact ResiduatedLatticeHom.ext (congrFun h)

@[ext] theorem ext {f g : InvolutiveResiduatedLatticeHom A B} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

section Simp
variable (f : InvolutiveResiduatedLatticeHom A B)
@[simp, grind =] lemma toResiduatedLatticeHom_apply (x : A) :
    f.toResiduatedLatticeHom x = f x := rfl

@[simp, grind =] theorem map_sup (x y : A) : f (x ⊔ y) = f x ⊔ f y := f.map_sup' x y

@[simp, grind =] theorem map_inf (x y : A) : f (x ⊓ y) = f x ⊓ f y := f.map_inf' x y

@[simp, grind =] theorem map_mul (x y : A) : f (x * y) = f x * f y := f.map_mul' x y

@[simp, grind =] theorem map_one : f 1 = 1 := f.map_one'

@[simp, grind =] theorem map_ldiv (x y : A) : f (ldiv x y) = ldiv (f x) (f y) := f.map_ldiv' x y

@[simp, grind =] theorem map_rdiv (x y : A) : f (rdiv x y) = rdiv (f x) (f y) := f.map_rdiv' x y

@[simp, grind =] theorem map_inv (x : A) :
    f (InvolutiveResiduatedLattice.inv x) = InvolutiveResiduatedLattice.inv (f x) := f.map_inv' x

@[simp, grind =] theorem map_dualAdd (x y : A) :
    f (InvolutiveResiduatedLattice.dualAdd x y) =
      InvolutiveResiduatedLattice.dualAdd (f x) (f y) := by
  rw [InvolutiveResiduatedLattice.dualAdd_def, f.map_inv, f.map_mul, f.map_inv, f.map_inv,
    ← InvolutiveResiduatedLattice.dualAdd_def]

/-- Every involutive residuated lattice homomorphism is order-preserving. -/
theorem map_le_map {x y : A} (h : x ≤ y) : f x ≤ f y := f.toResiduatedLatticeHom.map_le_map h

/-- Monotonicity of a bundled involutive residuated lattice homomorphism. -/
theorem monotone : Monotone f := f.toResiduatedLatticeHom.monotone
end Simp

variable (A) in
/-- Identity homomorphism on an involutive residuated lattice. -/
protected def id : InvolutiveResiduatedLatticeHom A A :=
  { ResiduatedLatticeHom.id A with map_inv' _ := rfl }

@[simp, grind =] theorem id_apply (x : A) : InvolutiveResiduatedLatticeHom.id A x = x := rfl

/-- Composition of bundled involutive residuated lattice homomorphisms. -/
def comp (g : InvolutiveResiduatedLatticeHom B C) (f : InvolutiveResiduatedLatticeHom A B) :
    InvolutiveResiduatedLatticeHom A C :=
  { g.toResiduatedLatticeHom.comp f.toResiduatedLatticeHom with
    map_inv' x := by
      change g (f (InvolutiveResiduatedLattice.inv x)) = InvolutiveResiduatedLattice.inv (g (f x))
      rw [f.map_inv, g.map_inv] }

@[simp, grind =] theorem comp_apply (g : InvolutiveResiduatedLatticeHom B C)
    (f : InvolutiveResiduatedLatticeHom A B) (x : A) : g.comp f x = g (f x) := rfl

@[simp] theorem comp_id (f : InvolutiveResiduatedLatticeHom A B) :
    f.comp (InvolutiveResiduatedLatticeHom.id A) = f := ext fun _ ↦ rfl

@[simp] theorem id_comp (f : InvolutiveResiduatedLatticeHom A B) :
    (InvolutiveResiduatedLatticeHom.id B).comp f = f := ext fun _ ↦ rfl

/-- Construct an `InvolutiveResiduatedLatticeHom` from preservation of `⊔`, `⊓`, `*`, `1`, and
`inv`, automatically deriving preservation of `ldiv` and `rdiv` via interdefinability. -/
def ofMulInv (toFun : A → B) (map_sup' : ∀ x y : A, toFun (x ⊔ y) = toFun x ⊔ toFun y)
    (map_inf' : ∀ x y : A, toFun (x ⊓ y) = toFun x ⊓ toFun y)
    (map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y) (map_one' : toFun 1 = 1)
    (map_inv' : ∀ x : A,
      toFun (InvolutiveResiduatedLattice.inv x) = InvolutiveResiduatedLattice.inv (toFun x)) :
    InvolutiveResiduatedLatticeHom A B :=
  { toFun := toFun, map_sup' := map_sup', map_inf' := map_inf',
    map_mul' := map_mul', map_one' := map_one', map_inv' := map_inv',
    map_ldiv' := fun x y ↦ by
      rw [InvolutiveResiduatedLattice.ldiv_eq_inv_mul, map_inv', map_mul', map_inv',
        ← InvolutiveResiduatedLattice.ldiv_eq_inv_mul],
    map_rdiv' := fun y x ↦ by
      rw [InvolutiveResiduatedLattice.rdiv_eq_inv_mul, map_inv', map_mul', map_inv',
        ← InvolutiveResiduatedLattice.rdiv_eq_inv_mul] }

@[simp, grind =] theorem ofMulInv_apply (toFun : A → B)
    (map_sup' map_inf' map_mul' map_one' map_inv') (x : A) :
    ofMulInv toFun map_sup' map_inf' map_mul' map_one' map_inv' x = toFun x := rfl

/-- Upgrade a `ResiduatedLatticeHom` to an `InvolutiveResiduatedLatticeHom` from `f (inv 1) =
inv 1`. -/
def ofMapInvOne (f : ResiduatedLatticeHom A B)
    (h1 : f (InvolutiveResiduatedLattice.inv 1) = InvolutiveResiduatedLattice.inv 1) :
    InvolutiveResiduatedLatticeHom A B :=
  { f with map_inv' := f.map_inv_iff_map_inv_one.mpr h1 }

@[simp, grind =] theorem ofMapInvOne_apply (f : ResiduatedLatticeHom A B)
    (h1 : f (InvolutiveResiduatedLattice.inv 1) = InvolutiveResiduatedLattice.inv 1) (x : A) :
    ofMapInvOne f h1 x = f x := rfl
end InvolutiveResiduatedLatticeHom

/-- Bundled isomorphism between involutive residuated lattices, consisting of a
`ResiduatedLatticeEquiv` preserving the involution `inv`. -/
structure InvolutiveResiduatedLatticeEquiv (A B : Type*)
    [InvolutiveResiduatedLattice A] [InvolutiveResiduatedLattice B]
    extends ResiduatedLatticeEquiv A B where
  /-- Preservation of the involution ${\sim}$. -/
  map_inv' : ∀ x : A,
    toFun (InvolutiveResiduatedLattice.inv x) = InvolutiveResiduatedLattice.inv (toFun x)

namespace InvolutiveResiduatedLatticeEquiv
variable {A B C : Type*} [InvolutiveResiduatedLattice A] [InvolutiveResiduatedLattice B]
  [InvolutiveResiduatedLattice C]

/-- `EquivLike` instance on `InvolutiveResiduatedLatticeEquiv A B`. -/
instance instEquivLike : EquivLike (InvolutiveResiduatedLatticeEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact ResiduatedLatticeEquiv.ext (congrFun h₁)

@[ext] theorem ext {e₁ e₂ : InvolutiveResiduatedLatticeEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

section Simp
variable (e : InvolutiveResiduatedLatticeEquiv A B)
@[simp, grind =] lemma toResiduatedLatticeEquiv_apply (x : A) :
    e.toResiduatedLatticeEquiv x = e x := rfl

/-- Underlying `InvolutiveResiduatedLatticeHom` of an `InvolutiveResiduatedLatticeEquiv`. -/
def toInvolutiveResiduatedLatticeHom : InvolutiveResiduatedLatticeHom A B :=
  { e.toResiduatedLatticeEquiv.toResiduatedLatticeHom with map_inv' := e.map_inv' }

@[simp, grind =] lemma toInvolutiveResiduatedLatticeHom_apply (x : A) :
    e.toInvolutiveResiduatedLatticeHom x = e x := rfl

@[simp, grind =] theorem map_sup (x y : A) : e (x ⊔ y) = e x ⊔ e y := e.map_sup' x y

@[simp, grind =] theorem map_inf (x y : A) : e (x ⊓ y) = e x ⊓ e y := e.map_inf' x y

@[simp, grind =] theorem map_mul (x y : A) : e (x * y) = e x * e y := e.map_mul' x y

@[simp, grind =] theorem map_one : e 1 = 1 := e.map_one'

@[simp, grind =] theorem map_ldiv (x y : A) : e (ldiv x y) = ldiv (e x) (e y) := e.map_ldiv' x y

@[simp, grind =] theorem map_rdiv (x y : A) : e (rdiv x y) = rdiv (e x) (e y) := e.map_rdiv' x y

@[simp, grind =] theorem map_inv (x : A) :
    e (InvolutiveResiduatedLattice.inv x) = InvolutiveResiduatedLattice.inv (e x) := e.map_inv' x

@[simp, grind =] theorem map_dualAdd (x y : A) :
    e (InvolutiveResiduatedLattice.dualAdd x y) =
      InvolutiveResiduatedLattice.dualAdd (e x) (e y) :=
  e.toInvolutiveResiduatedLatticeHom.map_dualAdd x y

@[simp, grind =] theorem map_le_map_iff {x y : A} : e x ≤ e y ↔ x ≤ y :=
  e.toResiduatedLatticeEquiv.map_le_map_iff
end Simp

variable (A) in
/-- Identity isomorphism on an involutive residuated lattice. -/
def refl : InvolutiveResiduatedLatticeEquiv A A :=
  { ResiduatedLatticeEquiv.refl A with map_inv' _ := rfl }

@[simp, grind =] theorem refl_apply (x : A) : refl A x = x := rfl

/-- Inverse isomorphism of an `InvolutiveResiduatedLatticeEquiv`. -/
def symm (e : InvolutiveResiduatedLatticeEquiv A B) : InvolutiveResiduatedLatticeEquiv B A :=
  have hr : ∀ z : B, e (e.toResiduatedLatticeEquiv.symm.toFun z) = z := e.right_inv
  { toResiduatedLatticeEquiv := e.toResiduatedLatticeEquiv.symm
    map_inv' _ := EquivLike.injective e <| by rw [e.map_inv, hr, hr] }

@[simp, grind =] theorem symm_apply_apply (e : InvolutiveResiduatedLatticeEquiv A B) (x : A) :
    e.symm (e x) = x := e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : InvolutiveResiduatedLatticeEquiv A B) (y : B) :
    e (e.symm y) = y := e.right_inv y

@[simp] theorem symm_symm (e : InvolutiveResiduatedLatticeEquiv A B) : e.symm.symm = e :=
  ext fun _ ↦ rfl

/-- Transitive composition of two `InvolutiveResiduatedLatticeEquiv`s. -/
def trans (e₁ : InvolutiveResiduatedLatticeEquiv A B) (e₂ : InvolutiveResiduatedLatticeEquiv B C) :
    InvolutiveResiduatedLatticeEquiv A C :=
  { e₁.toResiduatedLatticeEquiv.trans e₂.toResiduatedLatticeEquiv with
    map_inv' :=
      (e₂.toInvolutiveResiduatedLatticeHom.comp e₁.toInvolutiveResiduatedLatticeHom).map_inv }

@[simp, grind =] theorem trans_apply (e₁ : InvolutiveResiduatedLatticeEquiv A B)
    (e₂ : InvolutiveResiduatedLatticeEquiv B C) (x : A) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Construct an `InvolutiveResiduatedLatticeEquiv` from a bijective
`InvolutiveResiduatedLatticeHom`. -/
noncomputable def ofBijective (f : InvolutiveResiduatedLatticeHom A B)
    (hf : Function.Bijective f) : InvolutiveResiduatedLatticeEquiv A B :=
  { ResiduatedLatticeEquiv.ofBijective f.toResiduatedLatticeHom hf with map_inv' := f.map_inv }

@[simp, grind =] theorem ofBijective_apply (f : InvolutiveResiduatedLatticeHom A B)
    (hf : Function.Bijective f) (x : A) : ofBijective f hf x = f x := rfl

/-- Construct an `InvolutiveResiduatedLatticeEquiv` from an equivalence `A ≃ B` preserving `⊔`,
`⊓`, `*`, `1`, and `inv`, automatically deriving preservation of `ldiv` and `rdiv`. -/
def ofMulInvEquiv (e : A ≃ B) (map_sup' : ∀ x y : A, e (x ⊔ y) = e x ⊔ e y)
    (map_inf' : ∀ x y : A, e (x ⊓ y) = e x ⊓ e y) (map_mul' : ∀ x y : A, e (x * y) = e x * e y)
    (map_one' : e 1 = 1)
    (map_inv' : ∀ x : A,
      e (InvolutiveResiduatedLattice.inv x) = InvolutiveResiduatedLattice.inv (e x)) :
    InvolutiveResiduatedLatticeEquiv A B :=
  let hom := InvolutiveResiduatedLatticeHom.ofMulInv e map_sup' map_inf' map_mul' map_one' map_inv'
  { e with
    map_sup' := hom.map_sup, map_inf' := hom.map_inf, map_mul' := hom.map_mul,
    map_one' := hom.map_one, map_ldiv' := hom.map_ldiv, map_rdiv' := hom.map_rdiv,
    map_inv' := hom.map_inv }

@[simp, grind =] theorem ofMulInvEquiv_apply (e : A ≃ B)
    (map_sup' map_inf' map_mul' map_one' map_inv') (x : A) :
    ofMulInvEquiv e map_sup' map_inf' map_mul' map_one' map_inv' x = e x := rfl

@[simp, grind =] theorem ofMulInvEquiv_symm_apply (e : A ≃ B)
    (map_sup' map_inf' map_mul' map_one' map_inv') (y : B) :
    (ofMulInvEquiv e map_sup' map_inf' map_mul' map_one' map_inv').symm y = e.symm y := rfl

/-- Equivalence transfer for `InvolutiveResiduatedLattice.IsOdd`. -/
theorem isOdd_iff (e : InvolutiveResiduatedLatticeEquiv A B) :
    InvolutiveResiduatedLattice.IsOdd A ↔ InvolutiveResiduatedLattice.IsOdd B := by
  rw [InvolutiveResiduatedLattice.isOdd_iff, InvolutiveResiduatedLattice.isOdd_iff]
  exact ⟨fun h ↦ by rw [← e.map_one, ← e.map_inv, h],
    fun h ↦ EquivLike.injective e (by rw [e.map_inv, e.map_one, h])⟩
end InvolutiveResiduatedLatticeEquiv
end Order
end BundledMorphisms
