/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.PrimeFilterSeparation
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Order.BooleanAlgebra.Basic

import Mathlib.Order.Zorn

/-!
# Nonassociative Residuated Groupoids, Residuated Lattices, and Residuated Boolean Algebras

Under standard Lean axioms, this module formalizes the nonassociative residuated algebraic
hierarchy underlying the Nonassociative Lambek Calculus and its additive and classical extensions:

1. **Algebraic classes (`PaperLib.ResiduatedGroupoid`, `PaperLib.UnitalResiduatedGroupoid`,
   `PaperLib.NonAssocResiduatedLattice`, `PaperLib.ResiduatedBooleanAlgebra`)**: partially ordered
   magmas equipped with left and right residuals `ldiv` (`\`) and `rdiv` (`/`) satisfying
   `a * b ≤ c ↔ b ≤ ldiv a c ↔ a ≤ rdiv c b`, together with two-sided multiplicative units,
   bounded lattice extensions, and Boolean algebra extensions.
2. **Residuation calculus and concrete instances**: cancellation and unit inequalities, `@[gcongr]`
   monotonicity/antitonicity of `*`, `ldiv`, and `rdiv`, binary join distributivity `mul_sup` and
   `sup_mul`, `⊥`/`⊤` boundary simplifications, and canonical `ResiduatedBooleanAlgebra` instances
   on `Bool`, dependent products `∀ i, G i`, and `ULift G`.
3. **Prime filter product extension (`PaperLib.ResiduatedBooleanAlgebra.exists_prime_mul_left`,
   `PaperLib.ResiduatedBooleanAlgebra.exists_prime_mul_right`,
   `PaperLib.ResiduatedBooleanAlgebra.exists_primes_mul`)**: proves via Zorn's lemma that if `F, G`
   are order filters and `H` is a prime filter of a residuated Boolean algebra with `F * G ⊆ H`,
   then `F` and `G` extend to prime filters `F' ≥ F` and `G' ≥ G` satisfying `F' * G ⊆ H` and
   `F * G' ⊆ H`.

## Main definitions

* `PaperLib.ResiduatedGroupoid`: poset with binary multiplication `*` and left/right residuals
  `ldiv` and `rdiv`.
* `PaperLib.UnitalResiduatedGroupoid`: nonassociative residuated groupoid with two-sided unit `1`.
* `PaperLib.NonAssocResiduatedLattice`: bounded lattice expanding a `UnitalResiduatedGroupoid`.
* `PaperLib.ResiduatedBooleanAlgebra`: Boolean algebra expanding a `UnitalResiduatedGroupoid`.
* `PaperLib.ResiduatedBooleanAlgebra.instBool`, `PaperLib.ResiduatedBooleanAlgebra.instPi`,
  `PaperLib.ResiduatedBooleanAlgebra.instULift`: canonical residuated Boolean algebra instances.

## Main results

* `PaperLib.ResiduatedGroupoid.mul_ldiv_le`, `PaperLib.ResiduatedGroupoid.rdiv_mul_le`,
  `PaperLib.ResiduatedGroupoid.le_ldiv_mul`, `PaperLib.ResiduatedGroupoid.le_rdiv_mul`,
  `PaperLib.ResiduatedGroupoid.mul_le_mul'`, `PaperLib.ResiduatedGroupoid.ldiv_le_ldiv`,
  `PaperLib.ResiduatedGroupoid.rdiv_le_rdiv`: residuation adjunction laws and monotonicity.
* `PaperLib.NonAssocResiduatedLattice.mul_sup`, `PaperLib.NonAssocResiduatedLattice.sup_mul`,
  `PaperLib.NonAssocResiduatedLattice.mul_bot`, `PaperLib.NonAssocResiduatedLattice.bot_mul`:
  distributivity of multiplication over binary joins and annihilation by `⊥`.
* `PaperLib.ResiduatedBooleanAlgebra.exists_prime_mul_left`,
  `PaperLib.ResiduatedBooleanAlgebra.exists_prime_mul_right`,
  `PaperLib.ResiduatedBooleanAlgebra.exists_primes_mul`: prime filter extension for filter
  products.

## References

* J. Lambek, *On the calculus of syntactic types*, in *Structure of Language and its Mathematical
  Aspects*, Proceedings of Symposia in Applied Mathematics **12**, American Mathematical Society
  (1961), 166–178, doi:10.1090/psapm/012/9972.
* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics **151**, Elsevier
  (2007), ISBN 978-0-444-52141-5.
* N. Galatos and P. Jipsen, *Distributive residuated frames and generalized bunched implication
  algebras*, Algebra Universalis **78** (2017), 303–336, doi:10.1007/s00012-017-0456-x.
* Paweł Płaczek, *Complexity of Nonassociative Lambek Calculus with classical logic*,
  arXiv:2501.00493 (2024) (source licensed under CC BY 4.0).

## Tags

residuated groupoid, nonassociative Lambek calculus, residuated lattice, residuated Boolean algebra
-/

public section

namespace PaperLib

/-- A nonassociative residuated groupoid: a poset `(G, ≤)` equipped with a (not necessarily
associative) binary multiplication `*` and left/right residuals `ldiv` (`\`) and `rdiv` (`/`)
satisfying `a * b ≤ c ↔ b ≤ ldiv a c ↔ a ≤ rdiv c b`. -/
class ResiduatedGroupoid (G : Type*) where
  /-- Underlying `PartialOrder` structure. -/
  toPartialOrder : PartialOrder G := by infer_instance
  /-- Underlying `Mul` structure. -/
  toMul : Mul G := by infer_instance
  /-- Left residual (`a \ c`). -/
  ldiv : G → G → G
  /-- Right residual (`c / b`). -/
  rdiv : G → G → G
  /-- Left residuation law: `a * b ≤ c ↔ b ≤ a \ c`. -/
  mul_le_iff_le_ldiv : ∀ a b c : G,
    @LE.le G toPartialOrder.toLE (@HMul.hMul G G G (@instHMul G toMul) a b) c ↔
      @LE.le G toPartialOrder.toLE b (ldiv a c)
  /-- Right residuation law: `a * b ≤ c ↔ a ≤ c / b`. -/
  mul_le_iff_le_rdiv : ∀ a b c : G,
    @LE.le G toPartialOrder.toLE (@HMul.hMul G G G (@instHMul G toMul) a b) c ↔
      @LE.le G toPartialOrder.toLE a (rdiv c b)

/-- Underlying `PartialOrder` of a `ResiduatedGroupoid` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instPartialOrderOfResiduatedGroupoid
    {G : Type*} [h : ResiduatedGroupoid G] : PartialOrder G :=
  h.toPartialOrder

/-- Underlying `Mul` of a `ResiduatedGroupoid` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instMulOfResiduatedGroupoid
    {G : Type*} [h : ResiduatedGroupoid G] : Mul G :=
  h.toMul

/-- A unital residuated groupoid: a nonassociative residuated groupoid equipped with a two-sided
multiplicative unit `1`. -/
class UnitalResiduatedGroupoid (G : Type*) extends ResiduatedGroupoid G where
  /-- Underlying `One` structure. -/
  toOne : One G := by infer_instance
  /-- Left unit law `1 * a = a`. -/
  one_mul : ∀ a : G, @HMul.hMul G G G (@instHMul G toMul) (@One.one G toOne) a = a
  /-- Right unit law `a * 1 = a`. -/
  mul_one : ∀ a : G, @HMul.hMul G G G (@instHMul G toMul) a (@One.one G toOne) = a

/-- Underlying `One` of a `UnitalResiduatedGroupoid` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instOneOfUnitalResiduatedGroupoid
    {G : Type*} [h : UnitalResiduatedGroupoid G] : One G :=
  h.toOne

/-- A nonassociative residuated lattice: a unital residuated groupoid whose underlying poset is a
bounded lattice. -/
class NonAssocResiduatedLattice (G : Type*) where
  /-- Underlying `Lattice` structure. -/
  toLattice : Lattice G := by infer_instance
  /-- Underlying `BoundedOrder` structure. -/
  toBoundedOrder : @BoundedOrder G toLattice.toPartialOrder.toLE := by infer_instance
  /-- Underlying `Mul` structure. -/
  toMul : Mul G := by infer_instance
  /-- Underlying `One` structure. -/
  toOne : One G := by infer_instance
  /-- Left residual (`a \ c`). -/
  ldiv : G → G → G
  /-- Right residual (`c / b`). -/
  rdiv : G → G → G
  /-- Left residuation law: `a * b ≤ c ↔ b ≤ a \ c`. -/
  mul_le_iff_le_ldiv : ∀ a b c : G,
    @LE.le G toLattice.toPartialOrder.toLE (@HMul.hMul G G G (@instHMul G toMul) a b) c ↔
      @LE.le G toLattice.toPartialOrder.toLE b (ldiv a c)
  /-- Right residuation law: `a * b ≤ c ↔ a ≤ c / b`. -/
  mul_le_iff_le_rdiv : ∀ a b c : G,
    @LE.le G toLattice.toPartialOrder.toLE (@HMul.hMul G G G (@instHMul G toMul) a b) c ↔
      @LE.le G toLattice.toPartialOrder.toLE a (rdiv c b)
  /-- Left unit law `1 * a = a`. -/
  one_mul : ∀ a : G, @HMul.hMul G G G (@instHMul G toMul) (@One.one G toOne) a = a
  /-- Right unit law `a * 1 = a`. -/
  mul_one : ∀ a : G, @HMul.hMul G G G (@instHMul G toMul) a (@One.one G toOne) = a

/-- Forgetful `UnitalResiduatedGroupoid` instance of a `NonAssocResiduatedLattice`. -/
instance (priority := 100) NonAssocResiduatedLattice.instUnitalResiduatedGroupoid
    {G : Type*} [h : NonAssocResiduatedLattice G] : UnitalResiduatedGroupoid G where
  toPartialOrder := h.toLattice.toPartialOrder
  toMul := h.toMul
  toOne := h.toOne
  ldiv := h.ldiv
  rdiv := h.rdiv
  mul_le_iff_le_ldiv := h.mul_le_iff_le_ldiv
  mul_le_iff_le_rdiv := h.mul_le_iff_le_rdiv
  one_mul := h.one_mul
  mul_one := h.mul_one

/-- Underlying `Lattice` of a `NonAssocResiduatedLattice` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instLatticeOfNonAssocResiduatedLattice
    {G : Type*} [h : NonAssocResiduatedLattice G] : Lattice G :=
  h.toLattice

/-- Underlying `BoundedOrder` of a `NonAssocResiduatedLattice` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instBoundedOrderOfNonAssocResiduatedLattice
    {G : Type*} [h : NonAssocResiduatedLattice G] : BoundedOrder G :=
  h.toBoundedOrder

/-- A nonassociative residuated Boolean algebra: a unital residuated groupoid whose underlying
poset is a Boolean algebra. -/
class ResiduatedBooleanAlgebra (G : Type*) where
  /-- Underlying `BooleanAlgebra` structure. -/
  toBooleanAlgebra : BooleanAlgebra G := by infer_instance
  /-- Underlying `Mul` structure. -/
  toMul : Mul G := by infer_instance
  /-- Underlying `One` structure. -/
  toOne : One G := by infer_instance
  /-- Left residual (`a \ c`). -/
  ldiv : G → G → G
  /-- Right residual (`c / b`). -/
  rdiv : G → G → G
  /-- Left residuation law: `a * b ≤ c ↔ b ≤ a \ c`. -/
  mul_le_iff_le_ldiv : ∀ a b c : G,
    @LE.le G toBooleanAlgebra.toDistribLattice.toLattice.toPartialOrder.toLE
      (@HMul.hMul G G G (@instHMul G toMul) a b) c ↔
      @LE.le G toBooleanAlgebra.toDistribLattice.toLattice.toPartialOrder.toLE b (ldiv a c)
  /-- Right residuation law: `a * b ≤ c ↔ a ≤ c / b`. -/
  mul_le_iff_le_rdiv : ∀ a b c : G,
    @LE.le G toBooleanAlgebra.toDistribLattice.toLattice.toPartialOrder.toLE
      (@HMul.hMul G G G (@instHMul G toMul) a b) c ↔
      @LE.le G toBooleanAlgebra.toDistribLattice.toLattice.toPartialOrder.toLE a (rdiv c b)
  /-- Left unit law `1 * a = a`. -/
  one_mul : ∀ a : G, @HMul.hMul G G G (@instHMul G toMul) (@One.one G toOne) a = a
  /-- Right unit law `a * 1 = a`. -/
  mul_one : ∀ a : G, @HMul.hMul G G G (@instHMul G toMul) a (@One.one G toOne) = a

/-- Forgetful `NonAssocResiduatedLattice` instance of a `ResiduatedBooleanAlgebra`. -/
instance (priority := 100) ResiduatedBooleanAlgebra.instNonAssocResiduatedLattice
    {G : Type*} [h : ResiduatedBooleanAlgebra G] : NonAssocResiduatedLattice G where
  toLattice := h.toBooleanAlgebra.toDistribLattice.toLattice
  toBoundedOrder := @BooleanAlgebra.toBoundedOrder G h.toBooleanAlgebra
  toMul := h.toMul
  toOne := h.toOne
  ldiv := h.ldiv
  rdiv := h.rdiv
  mul_le_iff_le_ldiv := h.mul_le_iff_le_ldiv
  mul_le_iff_le_rdiv := h.mul_le_iff_le_rdiv
  one_mul := h.one_mul
  mul_one := h.mul_one

/-- Underlying `BooleanAlgebra` of a `ResiduatedBooleanAlgebra` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instBooleanAlgebraOfResiduatedBooleanAlgebra
    {G : Type*} [h : ResiduatedBooleanAlgebra G] : BooleanAlgebra G :=
  h.toBooleanAlgebra

namespace ResiduatedGroupoid

variable {G : Type*} [ResiduatedGroupoid G]

/-- Left residuation cancellation `a * (a \ b) ≤ b`. -/
theorem mul_ldiv_le (a b : G) : a * ldiv a b ≤ b :=
  (mul_le_iff_le_ldiv a _ b).mpr le_rfl

/-- Right residuation cancellation `(b / a) * a ≤ b`. -/
theorem rdiv_mul_le (b a : G) : rdiv b a * a ≤ b :=
  (mul_le_iff_le_rdiv _ a b).mpr le_rfl

/-- Left residuation unit inequality `b ≤ a \ (a * b)`. -/
theorem le_ldiv_mul (a b : G) : b ≤ ldiv a (a * b) :=
  (mul_le_iff_le_ldiv a b (a * b)).mp le_rfl

/-- Right residuation unit inequality `a ≤ (a * b) / b`. -/
theorem le_rdiv_mul (a b : G) : a ≤ rdiv (a * b) b :=
  (mul_le_iff_le_rdiv a b (a * b)).mp le_rfl

/-- Multiplication in a residuated groupoid is monotone in its right argument. -/
@[gcongr]
theorem mul_le_mul_left' {a b c : G} (h : b ≤ c) : a * b ≤ a * c :=
  (mul_le_iff_le_ldiv a b (a * c)).mpr (h.trans (le_ldiv_mul a c))

/-- Multiplication in a residuated groupoid is monotone in its left argument. -/
@[gcongr]
theorem mul_le_mul_right' {a b c : G} (h : a ≤ b) : a * c ≤ b * c :=
  (mul_le_iff_le_rdiv a c (b * c)).mpr (h.trans (le_rdiv_mul b c))

/-- Multiplication in a residuated groupoid is monotone in both arguments. -/
@[gcongr]
theorem mul_le_mul' {a₁ a₂ b₁ b₂ : G} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : a₁ * b₁ ≤ a₂ * b₂ :=
  (mul_le_mul_right' ha).trans (mul_le_mul_left' hb)

/-- Left residual is antitone in its first argument and monotone in its second argument. -/
@[gcongr]
theorem ldiv_le_ldiv {a₁ a₂ b₁ b₂ : G} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    ldiv a₁ b₁ ≤ ldiv a₂ b₂ :=
  (mul_le_iff_le_ldiv a₂ _ b₂).mp ((mul_le_mul_right' ha).trans ((mul_ldiv_le a₁ b₁).trans hb))

/-- Right residual is monotone in its first argument and antitone in its second argument. -/
@[gcongr]
theorem rdiv_le_rdiv {a₁ a₂ b₁ b₂ : G} (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    rdiv a₁ b₁ ≤ rdiv a₂ b₂ :=
  (mul_le_iff_le_rdiv _ b₂ a₂).mp ((mul_le_mul_left' hb).trans ((rdiv_mul_le a₁ b₁).trans ha))

end ResiduatedGroupoid

namespace UnitalResiduatedGroupoid

variable {G : Type*} [UnitalResiduatedGroupoid G]

/-- Left unit simplification `1 * a = a`. -/
@[simp, grind =]
theorem one_mul_eq (a : G) : (1 : G) * a = a :=
  UnitalResiduatedGroupoid.one_mul a

/-- Right unit simplification `a * 1 = a`. -/
@[simp, grind =]
theorem mul_one_eq (a : G) : a * (1 : G) = a :=
  UnitalResiduatedGroupoid.mul_one a

end UnitalResiduatedGroupoid

namespace NonAssocResiduatedLattice

variable {G : Type*} [NonAssocResiduatedLattice G]

/-- Multiplication distributes over binary joins on the right. -/
theorem mul_sup (a b c : G) : a * (b ⊔ c) = a * b ⊔ a * c := by
  apply le_antisymm
  · rw [ResiduatedGroupoid.mul_le_iff_le_ldiv]
    exact sup_le
      ((ResiduatedGroupoid.mul_le_iff_le_ldiv a b _).mp le_sup_left)
      ((ResiduatedGroupoid.mul_le_iff_le_ldiv a c _).mp le_sup_right)
  · exact sup_le (ResiduatedGroupoid.mul_le_mul_left' le_sup_left)
      (ResiduatedGroupoid.mul_le_mul_left' le_sup_right)

/-- Multiplication distributes over binary joins on the left. -/
theorem sup_mul (a b c : G) : (a ⊔ b) * c = a * c ⊔ b * c := by
  apply le_antisymm
  · rw [ResiduatedGroupoid.mul_le_iff_le_rdiv]
    exact sup_le
      ((ResiduatedGroupoid.mul_le_iff_le_rdiv a c _).mp le_sup_left)
      ((ResiduatedGroupoid.mul_le_iff_le_rdiv b c _).mp le_sup_right)
  · exact sup_le (ResiduatedGroupoid.mul_le_mul_right' le_sup_left)
      (ResiduatedGroupoid.mul_le_mul_right' le_sup_right)

/-- Multiplication on the right by `⊥` yields `⊥`. -/
@[simp, grind =]
theorem mul_bot (a : G) : a * ⊥ = ⊥ :=
  le_antisymm ((ResiduatedGroupoid.mul_le_iff_le_ldiv a ⊥ ⊥).mpr bot_le) bot_le

/-- Multiplication on the left by `⊥` yields `⊥`. -/
@[simp, grind =]
theorem bot_mul (a : G) : ⊥ * a = ⊥ :=
  le_antisymm ((ResiduatedGroupoid.mul_le_iff_le_rdiv ⊥ a ⊥).mpr bot_le) bot_le

/-- Left residual with codomain `⊤` is `⊤`. -/
@[simp, grind =]
theorem ldiv_top (a : G) : ResiduatedGroupoid.ldiv a ⊤ = ⊤ :=
  le_antisymm le_top ((ResiduatedGroupoid.mul_le_iff_le_ldiv a ⊤ ⊤).mp le_top)

/-- Right residual with numerator `⊤` is `⊤`. -/
@[simp, grind =]
theorem rdiv_top (a : G) : ResiduatedGroupoid.rdiv ⊤ a = ⊤ :=
  le_antisymm le_top ((ResiduatedGroupoid.mul_le_iff_le_rdiv ⊤ a ⊤).mp le_top)

/-- Left residual from `⊥` is `⊤`. -/
@[simp, grind =]
theorem bot_ldiv (a : G) : ResiduatedGroupoid.ldiv ⊥ a = ⊤ :=
  le_antisymm le_top ((ResiduatedGroupoid.mul_le_iff_le_ldiv ⊥ ⊤ a).mp (by simp))

/-- Right residual by `⊥` is `⊤`. -/
@[simp, grind =]
theorem rdiv_bot (a : G) : ResiduatedGroupoid.rdiv a ⊥ = ⊤ :=
  le_antisymm le_top ((ResiduatedGroupoid.mul_le_iff_le_rdiv ⊤ ⊥ a).mp (by simp))

end NonAssocResiduatedLattice

namespace ResiduatedBooleanAlgebra

/-- The two-element residuated Boolean algebra on `Bool`, with conjunction as product and classical
implication as both residuals. -/
instance instBool : ResiduatedBooleanAlgebra Bool where
  toBooleanAlgebra := inferInstance
  toMul := ⟨(· && ·)⟩
  toOne := ⟨true⟩
  ldiv a c := !a || c
  rdiv c b := !b || c
  mul_le_iff_le_ldiv a b c := by cases a <;> cases b <;> cases c <;> decide
  mul_le_iff_le_rdiv a b c := by cases a <;> cases b <;> cases c <;> decide
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl

@[simp]
theorem bool_mul_eq (a b : Bool) : a * b = (a && b) := rfl

@[simp]
theorem bool_one_eq : (1 : Bool) = true := rfl

@[simp]
theorem bool_ldiv_eq (a c : Bool) : ResiduatedGroupoid.ldiv a c = (!a || c) := rfl

@[simp]
theorem bool_rdiv_eq (c b : Bool) : ResiduatedGroupoid.rdiv c b = (!b || c) := rfl

/-- Pointwise residuated Boolean algebra structure on a dependent product of residuated Boolean
algebras. -/
instance instPi {ι : Type*} {G : ι → Type*} [∀ i, ResiduatedBooleanAlgebra (G i)] :
    ResiduatedBooleanAlgebra (∀ i, G i) where
  toBooleanAlgebra := inferInstance
  toMul := ⟨fun f g i ↦ f i * g i⟩
  toOne := ⟨fun _ ↦ 1⟩
  ldiv f g i := ResiduatedGroupoid.ldiv (f i) (g i)
  rdiv f g i := ResiduatedGroupoid.rdiv (f i) (g i)
  mul_le_iff_le_ldiv f g h :=
    forall_congr' fun i ↦ ResiduatedGroupoid.mul_le_iff_le_ldiv (f i) (g i) (h i)
  mul_le_iff_le_rdiv f g h :=
    forall_congr' fun i ↦ ResiduatedGroupoid.mul_le_iff_le_rdiv (f i) (g i) (h i)
  one_mul f := funext fun i ↦ UnitalResiduatedGroupoid.one_mul_eq (f i)
  mul_one f := funext fun i ↦ UnitalResiduatedGroupoid.mul_one_eq (f i)

@[simp]
theorem pi_ldiv_apply {ι : Type*} {G : ι → Type*} [∀ i, ResiduatedBooleanAlgebra (G i)]
    (f g : ∀ i, G i) (i : ι) :
    ResiduatedGroupoid.ldiv f g i = ResiduatedGroupoid.ldiv (f i) (g i) := rfl

@[simp]
theorem pi_rdiv_apply {ι : Type*} {G : ι → Type*} [∀ i, ResiduatedBooleanAlgebra (G i)]
    (f g : ∀ i, G i) (i : ι) :
    ResiduatedGroupoid.rdiv f g i = ResiduatedGroupoid.rdiv (f i) (g i) := rfl

/-- Universe-lifted `ResiduatedBooleanAlgebra` structure on `ULift.{u} G`. -/
instance instULift.{u, v} {G : Type v} [ResiduatedBooleanAlgebra G] :
    ResiduatedBooleanAlgebra (ULift.{u} G) where
  toBooleanAlgebra :=
    { le := fun a b ↦ a.down ≤ b.down
      lt := fun a b ↦ a.down < b.down
      le_refl := fun _ ↦ le_rfl
      le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
      le_antisymm := fun _ _ h₁ h₂ ↦ ULift.ext (le_antisymm h₁ h₂)
      lt_iff_le_not_ge := fun _ _ ↦ lt_iff_le_not_ge
      sup := fun a b ↦ .up (a.down ⊔ b.down)
      le_sup_left := fun _ _ ↦ le_sup_left
      le_sup_right := fun _ _ ↦ le_sup_right
      sup_le := fun _ _ _ h₁ h₂ ↦ sup_le h₁ h₂
      inf := fun a b ↦ .up (a.down ⊓ b.down)
      inf_le_left := fun _ _ ↦ inf_le_left
      inf_le_right := fun _ _ ↦ inf_le_right
      le_inf := fun _ _ _ h₁ h₂ ↦ le_inf h₁ h₂
      le_sup_inf := fun _ _ _ ↦ le_sup_inf
      top := .up ⊤
      le_top := fun a ↦ le_top (a := a.down)
      bot := .up ⊥
      bot_le := fun a ↦ bot_le (a := a.down)
      compl := fun a ↦ .up a.downᶜ
      sdiff := fun a b ↦ .up (a.down \ b.down)
      himp := fun a b ↦ .up (a.down ⇨ b.down)
      inf_compl_le_bot := fun a ↦ BooleanAlgebra.inf_compl_le_bot a.down
      top_le_sup_compl := fun a ↦ BooleanAlgebra.top_le_sup_compl a.down
      sdiff_eq := fun a b ↦ ULift.ext (sdiff_eq (x := a.down) (y := b.down))
      himp_eq := fun a b ↦ ULift.ext (himp_eq (x := a.down) (y := b.down)) }
  toMul := ⟨fun a b ↦ .up (a.down * b.down)⟩
  toOne := ⟨.up 1⟩
  ldiv a b := .up (ResiduatedGroupoid.ldiv a.down b.down)
  rdiv a b := .up (ResiduatedGroupoid.rdiv a.down b.down)
  mul_le_iff_le_ldiv a b c := ResiduatedGroupoid.mul_le_iff_le_ldiv a.down b.down c.down
  mul_le_iff_le_rdiv a b c := ResiduatedGroupoid.mul_le_iff_le_rdiv a.down b.down c.down
  one_mul a := ULift.ext (UnitalResiduatedGroupoid.one_mul_eq a.down)
  mul_one a := ULift.ext (UnitalResiduatedGroupoid.mul_one_eq a.down)

/-- Left prime filter extension for filter products: if `F, G` are order filters and `H` is a prime
filter of a residuated Boolean algebra `B` satisfying `F * G ⊆ H`, then `F` extends to a prime
filter `F' ≥ F` satisfying `F' * G ⊆ H`. -/
theorem exists_prime_mul_left {B : Type*} [ResiduatedBooleanAlgebra B]
    {F G H : Order.PFilter B} (hH : H.IsPrime) (hmul : ∀ x ∈ F, ∀ y ∈ G, x * y ∈ H) :
    ∃ F' : Order.PFilter B, F'.IsPrime ∧ F ≤ F' ∧ ∀ x ∈ F', ∀ y ∈ G, x * y ∈ H := by
  let ℰ : Set (Set B) :=
    {S | ∃ Q : Order.PFilter B, (Q : Set B) = S ∧ F ≤ Q ∧ ∀ x ∈ Q, ∀ y ∈ G, x * y ∈ H}
  have hF_mem : (F : Set B) ∈ ℰ := ⟨F, rfl, le_rfl, hmul⟩
  have hchain : ∀ C ⊆ ℰ, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ ℰ, ∀ S ∈ C, S ⊆ ub := by
    intro C hCℰ hCchain hCne
    have hfilt : ∀ S ∈ C, ∃ Q : Order.PFilter B, (Q : Set B) = S := fun S hS ↦ by
      rcases hCℰ hS with ⟨Q, hQ, _, _⟩
      exact ⟨Q, hQ⟩
    refine ⟨⋃₀ C, ⟨PFilter.ofChainUnion hCchain hCne hfilt,
      PFilter.coe_ofChainUnion hCchain hCne hfilt, ?_, ?_⟩,
      fun S hS ↦ Set.subset_sUnion_of_mem hS⟩
    · intro x hx
      rw [PFilter.mem_ofChainUnion]
      obtain ⟨S₀, hS₀⟩ := hCne
      rcases hCℰ hS₀ with ⟨Q₀, hQ₀, hFQ₀, _⟩
      exact ⟨S₀, hS₀, hQ₀ ▸ hFQ₀ hx⟩
    · intro x hx y hy
      rw [PFilter.mem_ofChainUnion] at hx
      rcases hx with ⟨S, hSC, hxS⟩
      rcases hCℰ hSC with ⟨Q, rfl, _, hQmul⟩
      exact hQmul x hxS y hy
  obtain ⟨m, _, hmmax⟩ := zorn_subset_nonempty ℰ hchain (F : Set B) hF_mem
  rcases hmmax.prop with ⟨P, rfl, hFP, hPmul⟩
  have hPproper : PFilter.IsProper P := by
    rw [PFilter.isProper_iff_bot_notMem]
    intro hbotP
    rcases G.nonempty with ⟨y, hy⟩
    have hbotH : (⊥ : B) ∈ H := by
      have hprod := hPmul ⊥ hbotP y hy
      rwa [NonAssocResiduatedLattice.bot_mul] at hprod
    exact PFilter.bot_notMem_of_isPrime hH hbotH
  refine ⟨P, PFilter.isPrime_of_mem_or_mem hPproper ?_, hFP, hPmul⟩
  intro a b hab
  by_contra hnot
  push Not at hnot
  have hPa_not : (PFilter.extend P a : Set B) ∉ ℰ := by
    intro hmem
    have heq : (P : Set B) = (PFilter.extend P a : Set B) :=
      hmmax.eq_of_subset hmem (PFilter.le_extend P a)
    exact hnot.1 ((Set.ext_iff.mp heq a).mpr (PFilter.mem_extend_self P a))
  have hPb_not : (PFilter.extend P b : Set B) ∉ ℰ := by
    intro hmem
    have heq : (P : Set B) = (PFilter.extend P b : Set B) :=
      hmmax.eq_of_subset hmem (PFilter.le_extend P b)
    exact hnot.2 ((Set.ext_iff.mp heq b).mpr (PFilter.mem_extend_self P b))
  have hna : ¬ ∀ x ∈ PFilter.extend P a, ∀ z ∈ G, x * z ∈ H := fun h ↦
    hPa_not ⟨PFilter.extend P a, rfl, hFP.trans (PFilter.le_extend P a), h⟩
  have hnb : ¬ ∀ x ∈ PFilter.extend P b, ∀ z ∈ G, x * z ∈ H := fun h ↦
    hPb_not ⟨PFilter.extend P b, rfl, hFP.trans (PFilter.le_extend P b), h⟩
  push Not at hna hnb
  rcases hna with ⟨u₁, hu₁, z₁, hz₁, hnot₁⟩
  rcases hnb with ⟨u₂, hu₂, z₂, hz₂, hnot₂⟩
  rcases PFilter.mem_extend_iff.mp hu₁ with ⟨x, hx, hxa⟩
  rcases PFilter.mem_extend_iff.mp hu₂ with ⟨y, hy, hyb⟩
  have hmemP : x ⊓ y ⊓ (a ⊔ b) ∈ P := P.inf_mem (P.inf_mem hx hy) hab
  have hmemG : z₁ ⊓ z₂ ∈ G := G.inf_mem hz₁ hz₂
  have hprodH : (x ⊓ y ⊓ (a ⊔ b)) * (z₁ ⊓ z₂) ∈ H := hPmul _ hmemP _ hmemG
  rw [inf_sup_left, NonAssocResiduatedLattice.sup_mul] at hprodH
  rcases PFilter.mem_or_mem_of_isPrime hH hprodH with hleft | hright
  · exact hnot₁ (H.mem_of_le
      (ResiduatedGroupoid.mul_le_mul' ((inf_le_inf_right a inf_le_left).trans hxa) inf_le_left)
      hleft)
  · exact hnot₂ (H.mem_of_le
      (ResiduatedGroupoid.mul_le_mul' ((inf_le_inf_right b inf_le_right).trans hyb) inf_le_right)
      hright)

/-- Right prime filter extension for filter products: if `F, G` are order filters and `H` is a
prime filter of a residuated Boolean algebra `B` satisfying `F * G ⊆ H`, then `G` extends to a
prime filter `G' ≥ G` satisfying `F * G' ⊆ H`. -/
theorem exists_prime_mul_right {B : Type*} [ResiduatedBooleanAlgebra B]
    {F G H : Order.PFilter B} (hH : H.IsPrime) (hmul : ∀ x ∈ F, ∀ y ∈ G, x * y ∈ H) :
    ∃ G' : Order.PFilter B, G'.IsPrime ∧ G ≤ G' ∧ ∀ x ∈ F, ∀ y ∈ G', x * y ∈ H := by
  let ℰ : Set (Set B) :=
    {S | ∃ Q : Order.PFilter B, (Q : Set B) = S ∧ G ≤ Q ∧ ∀ x ∈ F, ∀ y ∈ Q, x * y ∈ H}
  have hG_mem : (G : Set B) ∈ ℰ := ⟨G, rfl, le_rfl, hmul⟩
  have hchain : ∀ C ⊆ ℰ, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ ℰ, ∀ S ∈ C, S ⊆ ub := by
    intro C hCℰ hCchain hCne
    have hfilt : ∀ S ∈ C, ∃ Q : Order.PFilter B, (Q : Set B) = S := fun S hS ↦ by
      rcases hCℰ hS with ⟨Q, hQ, _, _⟩
      exact ⟨Q, hQ⟩
    refine ⟨⋃₀ C, ⟨PFilter.ofChainUnion hCchain hCne hfilt,
      PFilter.coe_ofChainUnion hCchain hCne hfilt, ?_, ?_⟩,
      fun S hS ↦ Set.subset_sUnion_of_mem hS⟩
    · intro x hx
      rw [PFilter.mem_ofChainUnion]
      obtain ⟨S₀, hS₀⟩ := hCne
      rcases hCℰ hS₀ with ⟨Q₀, hQ₀, hGQ₀, _⟩
      exact ⟨S₀, hS₀, hQ₀ ▸ hGQ₀ hx⟩
    · intro x hx y hy
      rw [PFilter.mem_ofChainUnion] at hy
      rcases hy with ⟨S, hSC, hyS⟩
      rcases hCℰ hSC with ⟨Q, rfl, _, hQmul⟩
      exact hQmul x hx y hyS
  obtain ⟨m, _, hmmax⟩ := zorn_subset_nonempty ℰ hchain (G : Set B) hG_mem
  rcases hmmax.prop with ⟨P, rfl, hGP, hPmul⟩
  have hPproper : PFilter.IsProper P := by
    rw [PFilter.isProper_iff_bot_notMem]
    intro hbotP
    rcases F.nonempty with ⟨x, hx⟩
    have hbotH : (⊥ : B) ∈ H := by
      have hprod := hPmul x hx ⊥ hbotP
      rwa [NonAssocResiduatedLattice.mul_bot] at hprod
    exact PFilter.bot_notMem_of_isPrime hH hbotH
  refine ⟨P, PFilter.isPrime_of_mem_or_mem hPproper ?_, hGP, hPmul⟩
  intro a b hab
  by_contra hnot
  push Not at hnot
  have hPa_not : (PFilter.extend P a : Set B) ∉ ℰ := by
    intro hmem
    have heq : (P : Set B) = (PFilter.extend P a : Set B) :=
      hmmax.eq_of_subset hmem (PFilter.le_extend P a)
    exact hnot.1 ((Set.ext_iff.mp heq a).mpr (PFilter.mem_extend_self P a))
  have hPb_not : (PFilter.extend P b : Set B) ∉ ℰ := by
    intro hmem
    have heq : (P : Set B) = (PFilter.extend P b : Set B) :=
      hmmax.eq_of_subset hmem (PFilter.le_extend P b)
    exact hnot.2 ((Set.ext_iff.mp heq b).mpr (PFilter.mem_extend_self P b))
  have hna : ¬ ∀ z ∈ F, ∀ x ∈ PFilter.extend P a, z * x ∈ H := fun h ↦
    hPa_not ⟨PFilter.extend P a, rfl, hGP.trans (PFilter.le_extend P a), h⟩
  have hnb : ¬ ∀ z ∈ F, ∀ x ∈ PFilter.extend P b, z * x ∈ H := fun h ↦
    hPb_not ⟨PFilter.extend P b, rfl, hGP.trans (PFilter.le_extend P b), h⟩
  push Not at hna hnb
  rcases hna with ⟨z₁, hz₁, u₁, hu₁, hnot₁⟩
  rcases hnb with ⟨z₂, hz₂, u₂, hu₂, hnot₂⟩
  rcases PFilter.mem_extend_iff.mp hu₁ with ⟨x, hx, hxa⟩
  rcases PFilter.mem_extend_iff.mp hu₂ with ⟨y, hy, hyb⟩
  have hmemP : x ⊓ y ⊓ (a ⊔ b) ∈ P := P.inf_mem (P.inf_mem hx hy) hab
  have hmemF : z₁ ⊓ z₂ ∈ F := F.inf_mem hz₁ hz₂
  have hprodH : (z₁ ⊓ z₂) * (x ⊓ y ⊓ (a ⊔ b)) ∈ H := hPmul _ hmemF _ hmemP
  rw [inf_sup_left, NonAssocResiduatedLattice.mul_sup] at hprodH
  rcases PFilter.mem_or_mem_of_isPrime hH hprodH with hleft | hright
  · exact hnot₁ (H.mem_of_le
      (ResiduatedGroupoid.mul_le_mul' inf_le_left ((inf_le_inf_right a inf_le_left).trans hxa))
      hleft)
  · exact hnot₂ (H.mem_of_le
      (ResiduatedGroupoid.mul_le_mul' inf_le_right ((inf_le_inf_right b inf_le_right).trans hyb))
      hright)

/-- Simultaneous left/right prime filter product extension: if `F, G` are order filters and `H` is
a prime filter of a residuated Boolean algebra `B` satisfying `F * G ⊆ H`, there exist prime
filters `F' ≥ F` and `G' ≥ G` satisfying `F' * G ⊆ H` and `F * G' ⊆ H`. -/
theorem exists_primes_mul {B : Type*} [ResiduatedBooleanAlgebra B]
    {F G H : Order.PFilter B} (hH : H.IsPrime) (hmul : ∀ x ∈ F, ∀ y ∈ G, x * y ∈ H) :
    ∃ F' G' : Order.PFilter B, F'.IsPrime ∧ G'.IsPrime ∧ F ≤ F' ∧ G ≤ G' ∧
      (∀ x ∈ F', ∀ y ∈ G, x * y ∈ H) ∧ (∀ x ∈ F, ∀ y ∈ G', x * y ∈ H) := by
  obtain ⟨F', hF'p, hFF', hF'mul⟩ := exists_prime_mul_left hH hmul
  obtain ⟨G', hG'p, hGG', hG'mul⟩ := exists_prime_mul_right hH hmul
  exact ⟨F', G', hF'p, hG'p, hFF', hGG', hF'mul, hG'mul⟩

end ResiduatedBooleanAlgebra

end PaperLib

end
