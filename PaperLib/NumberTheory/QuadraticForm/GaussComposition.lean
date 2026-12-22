module

public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Composition
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.PicEquivalence
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Basic

import Mathlib.Algebra.Ring.Identities
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Reflection
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Examples

/-!
# United Composition, Ambiguous Reduced Forms, and Genus Two-Torsion

Dirichlet-concordant and Dirichlet-united integral binary quadratic forms, Arndt's congruences and
ring-polymorphic bilinear united composition, the commutative group `PosDefProperClass n`, Gauss's
ambiguity boundary criterion, and Gauss's genus `2`-torsion theorem `#(ambiguousReducedForms n) =
2 ^ (#n.primeFactors - 1)` for negative fundamental discriminants `-n`.

## Main declarations

* `sq_add_mul_sq_mul_sq_add_mul_sq_sub`, `sq_add_mul_sq_mul_sq_add_mul_sq_add`: Diophantus–
  Brahmagupta product identities over any commutative ring.
* `TauCeti.BinaryQuadraticForm.IsDirichletConcordant`, `concordantComp`, `IsDirichletUnited`,
  `unitedCompAt`, `unitedMiddle`, `unitedComp`: concordant and Dirichlet-united composition.
* `TauCeti.BinaryQuadraticForm.existsUnique_unitedMiddle_modEq`, `unitedComp_comm`,
  `eval_map_unitedCompAt`, `eval_unitedCompAt`: Arndt's congruences, symmetry, and bilinear product.
* `TauCeti.IsAmbiguousBoundary`, `TauCeti.ambiguousReducedForms`,
  `TauCeti.card_ambiguousReducedForms`.
* `TauCeti.BinaryQuadraticForm.instCommGroupPosDefProperClass`, `posDefProperClassMulEquivPic`,
  `posDefProperClassTwoTorsionEquivAmbiguous`, `picTwoTorsionEquivAmbiguous`,
  `posDefProperClassTwoTorsionMulEquiv`, `picTwoTorsionMulEquiv`, and class groups at `4, 20, 84`.
-/

public section

open Finset MulAction
open scoped MatrixGroups

/-! ### Diophantus–Brahmagupta identities -/

section Brahmagupta

variable {R : Type*} [CommRing R]

/-- The minus-sign Diophantus–Brahmagupta identity `(x₁² + d y₁²)(x₂² + d y₂²) =
(x₁ x₂ - d y₁ y₂)² + d (x₁ y₂ + x₂ y₁)²` over any commutative ring. -/
theorem sq_add_mul_sq_mul_sq_add_mul_sq_sub (d x₁ y₁ x₂ y₂ : R) :
    (x₁ ^ 2 + d * y₁ ^ 2) * (x₂ ^ 2 + d * y₂ ^ 2) =
      (x₁ * x₂ - d * y₁ * y₂) ^ 2 + d * (x₁ * y₂ + x₂ * y₁) ^ 2 := by
  simpa only [add_comm (y₁ * x₂) (x₁ * y₂), mul_comm y₁ x₂] using
    sq_add_mul_sq_mul_sq_add_mul_sq (x₁ := x₁) (x₂ := y₁) (y₁ := x₂) (y₂ := y₂) (n := d)

/-- The plus-sign Diophantus–Brahmagupta identity `(x₁² + d y₁²)(x₂² + d y₂²) =
(x₁ x₂ + d y₁ y₂)² + d (x₁ y₂ - x₂ y₁)²` over any commutative ring. -/
theorem sq_add_mul_sq_mul_sq_add_mul_sq_add (d x₁ y₁ x₂ y₂ : R) :
    (x₁ ^ 2 + d * y₁ ^ 2) * (x₂ ^ 2 + d * y₂ ^ 2) =
      (x₁ * x₂ + d * y₁ * y₂) ^ 2 + d * (x₁ * y₂ - x₂ * y₁) ^ 2 := by ring

end Brahmagupta

/-! ### Concordant and Dirichlet-united forms and general united composition -/

namespace TauCeti

/-- An integral binary quadratic form `f = ⟨a, b, c⟩` satisfies Gauss's ambiguity boundary
condition if `b = 0`, `b = a`, or `a = c`. -/
def IsAmbiguousBoundary (f : BinaryQuadraticForm ℤ) : Prop :=
  f.b = 0 ∨ f.b = f.a ∨ f.a = f.c
deriving Decidable

/-- Defining formula for `IsAmbiguousBoundary`. -/
theorem isAmbiguousBoundary_def (f : BinaryQuadraticForm ℤ) :
    IsAmbiguousBoundary f = (f.b = 0 ∨ f.b = f.a ∨ f.a = f.c) := by rfl

/-- Unfolding characterization of `IsAmbiguousBoundary`. -/
@[simp, grind =] theorem isAmbiguousBoundary_iff {f : BinaryQuadraticForm ℤ} :
    IsAmbiguousBoundary f ↔ f.b = 0 ∨ f.b = f.a ∨ f.a = f.c := Iff.rfl

/-- Positive non-vacuity witness: `x² + y² = ⟨1, 0, 1⟩` satisfies `IsAmbiguousBoundary`. -/
theorem exists_isAmbiguousBoundary : ∃ f : BinaryQuadraticForm ℤ, IsAmbiguousBoundary f :=
  ⟨⟨1, 0, 1⟩, Or.inl rfl⟩

/-- Negative non-vacuity witness: `2 x² + x y + 3 y² = ⟨2, 1, 3⟩` fails `IsAmbiguousBoundary`. -/
theorem exists_not_isAmbiguousBoundary : ∃ f : BinaryQuadraticForm ℤ, ¬ IsAmbiguousBoundary f :=
  ⟨⟨2, 1, 3⟩, by decide⟩

/-- The finite set of ambiguous primitive reduced forms of discriminant `-n`: those forms in
`primitiveReducedForms n` satisfying `b = 0 ∨ b = a ∨ a = c`. -/
def ambiguousReducedForms (n : ℕ) : Finset (BinaryQuadraticForm ℤ) :=
  {f ∈ primitiveReducedForms n | IsAmbiguousBoundary f}

/-- Defining formula for `ambiguousReducedForms`. -/
theorem ambiguousReducedForms_def (n : ℕ) :
    ambiguousReducedForms n = {f ∈ primitiveReducedForms n | IsAmbiguousBoundary f} := by rfl

/-- Membership characterization of `ambiguousReducedForms`. -/
@[simp, grind =] theorem mem_ambiguousReducedForms_iff {n : ℕ} {f : BinaryQuadraticForm ℤ} :
    f ∈ ambiguousReducedForms n ↔ f ∈ primitiveReducedForms n ∧ IsAmbiguousBoundary f := mem_filter

/-- Every ambiguous reduced form of discriminant `-n` is a primitive reduced form. -/
theorem ambiguousReducedForms_subset_primitiveReducedForms (n : ℕ) :
    ambiguousReducedForms n ⊆ primitiveReducedForms n := filter_subset _ _

namespace BinaryQuadraticForm

/-- Two integral binary quadratic forms `f₁` and `f₂` are Dirichlet-concordant when their leading
coefficients are nonzero and coprime, both forms are primitive, and they share the same
discriminant and middle coefficient. -/
def IsDirichletConcordant (f₁ f₂ : BinaryQuadraticForm ℤ) : Prop :=
  f₁.a ≠ 0 ∧ f₂.a ≠ 0 ∧ f₁.IsPrimitive ∧ f₂.IsPrimitive ∧ f₁.discrim = f₂.discrim ∧
    f₁.b = f₂.b ∧ Int.gcd f₁.a f₂.a = 1

/-- Defining formula for `IsDirichletConcordant`. -/
theorem isDirichletConcordant_def (f₁ f₂ : BinaryQuadraticForm ℤ) :
    IsDirichletConcordant f₁ f₂ = (f₁.a ≠ 0 ∧ f₂.a ≠ 0 ∧ f₁.IsPrimitive ∧ f₂.IsPrimitive ∧
      f₁.discrim = f₂.discrim ∧ f₁.b = f₂.b ∧ Int.gcd f₁.a f₂.a = 1) := by rfl

/-- Unfolding characterization of `IsDirichletConcordant`. -/
@[simp, grind =] theorem isDirichletConcordant_iff {f₁ f₂ : BinaryQuadraticForm ℤ} :
    IsDirichletConcordant f₁ f₂ ↔ f₁.a ≠ 0 ∧ f₂.a ≠ 0 ∧ f₁.IsPrimitive ∧ f₂.IsPrimitive ∧
      f₁.discrim = f₂.discrim ∧ f₁.b = f₂.b ∧ Int.gcd f₁.a f₂.a = 1 := Iff.rfl

/-- Positive non-vacuity witness for `IsDirichletConcordant`: `⟨2, 0, 3⟩` and `⟨3, 0, 2⟩` of
discriminant `-24`. -/
theorem exists_isDirichletConcordant :
    ∃ f₁ f₂ : BinaryQuadraticForm ℤ, IsDirichletConcordant f₁ f₂ :=
  ⟨⟨2, 0, 3⟩, ⟨3, 0, 2⟩, by decide, by decide,
    isPrimitive_of_linearCombination_eq_one _ (-1) 0 1 (by norm_num),
    isPrimitive_of_linearCombination_eq_one _ 1 0 (-1) (by norm_num),
    by simp [discrim_def, discrim], rfl, by decide⟩

/-- Negative non-vacuity witness for `IsDirichletConcordant`. -/
theorem exists_not_isDirichletConcordant :
    ∃ f₁ f₂ : BinaryQuadraticForm ℤ, ¬ IsDirichletConcordant f₁ f₂ :=
  ⟨⟨2, 0, 3⟩, ⟨2, 0, 3⟩, fun h ↦ by have := h.2.2.2.2.2.2; norm_num at this⟩

/-- Dirichlet's concordant composition `⟨a₁ a₂, b₁, (b₁² - D(f₁)) / (4 a₁ a₂)⟩`. -/
def concordantComp (f₁ f₂ : BinaryQuadraticForm ℤ) : BinaryQuadraticForm ℤ :=
  ⟨f₁.a * f₂.a, f₁.b, (f₁.b ^ 2 - f₁.discrim) / (4 * f₁.a * f₂.a)⟩

/-- Defining formula for `concordantComp`. -/
theorem concordantComp_def (f₁ f₂ : BinaryQuadraticForm ℤ) :
    concordantComp f₁ f₂ = ⟨f₁.a * f₂.a, f₁.b, (f₁.b ^ 2 - f₁.discrim) / (4 * f₁.a * f₂.a)⟩ := by
  rfl

/-- The leading coefficient of `concordantComp f₁ f₂` is `f₁.a * f₂.a`. -/
@[simp, grind =] theorem concordantComp_a (f₁ f₂ : BinaryQuadraticForm ℤ) :
    (concordantComp f₁ f₂).a = f₁.a * f₂.a := by rfl

/-- The middle coefficient of `concordantComp f₁ f₂` is `f₁.b`. -/
@[simp, grind =] theorem concordantComp_b (f₁ f₂ : BinaryQuadraticForm ℤ) :
    (concordantComp f₁ f₂).b = f₁.b := by rfl

/-- The third coefficient of `concordantComp f₁ f₂` is
`(f₁.b ^ 2 - f₁.discrim) / (4 * f₁.a * f₂.a)`. -/
@[simp, grind =] theorem concordantComp_c (f₁ f₂ : BinaryQuadraticForm ℤ) :
    (concordantComp f₁ f₂).c = (f₁.b ^ 2 - f₁.discrim) / (4 * f₁.a * f₂.a) := by rfl

/-- Two integral binary quadratic forms `f₁` and `f₂` are Dirichlet-united when both leading
coefficients are nonzero, `D(f₁) = D(f₂)`, and `gcd(gcd(a₁, a₂), (b₁ + b₂) / 2) = 1`. -/
def IsDirichletUnited (f₁ f₂ : BinaryQuadraticForm ℤ) : Prop :=
  f₁.a ≠ 0 ∧ f₂.a ≠ 0 ∧ f₁.discrim = f₂.discrim ∧
    Int.gcd (Int.gcd f₁.a f₂.a : ℤ) ((f₁.b + f₂.b) / 2) = 1

/-- Defining formula for `IsDirichletUnited`. -/
theorem isDirichletUnited_def (f₁ f₂ : BinaryQuadraticForm ℤ) :
    IsDirichletUnited f₁ f₂ = (f₁.a ≠ 0 ∧ f₂.a ≠ 0 ∧ f₁.discrim = f₂.discrim ∧
      Int.gcd (Int.gcd f₁.a f₂.a : ℤ) ((f₁.b + f₂.b) / 2) = 1) := by rfl

/-- Unfolding characterization of `IsDirichletUnited`. -/
@[simp, grind =] theorem isDirichletUnited_iff {f₁ f₂ : BinaryQuadraticForm ℤ} :
    IsDirichletUnited f₁ f₂ ↔ f₁.a ≠ 0 ∧ f₂.a ≠ 0 ∧ f₁.discrim = f₂.discrim ∧
      Int.gcd (Int.gcd f₁.a f₂.a : ℤ) ((f₁.b + f₂.b) / 2) = 1 := Iff.rfl

/-- Every Dirichlet-concordant pair is Dirichlet-united. -/
theorem IsDirichletConcordant.isDirichletUnited {f₁ f₂ : BinaryQuadraticForm ℤ}
    (h : IsDirichletConcordant f₁ f₂) : IsDirichletUnited f₁ f₂ :=
  ⟨h.1, h.2.1, h.2.2.2.2.1, by simp [h.2.2.2.2.2.2]⟩

/-- Positive non-vacuity witness for `IsDirichletUnited`: `⟨2, 1, 3⟩` with itself. -/
theorem exists_isDirichletUnited :
    ∃ f₁ f₂ : BinaryQuadraticForm ℤ, IsDirichletUnited f₁ f₂ :=
  ⟨⟨2, 1, 3⟩, ⟨2, 1, 3⟩, by decide, by decide, rfl, by decide⟩

/-- Negative non-vacuity witness for `IsDirichletUnited`: `⟨2, 2, 3⟩` with itself. -/
theorem exists_not_isDirichletUnited :
    ∃ f₁ f₂ : BinaryQuadraticForm ℤ, ¬ IsDirichletUnited f₁ f₂ :=
  ⟨⟨2, 2, 3⟩, ⟨2, 2, 3⟩, fun h ↦ by have := h.2.2.2; norm_num at this⟩

/-- Parameterized united composition `f₁ ∘_N f₂ := ⟨a₁ a₂, N, (N² - D(f₁)) / (4 a₁ a₂)⟩` at a
chosen middle coefficient `N : ℤ`. -/
def unitedCompAt (f₁ f₂ : BinaryQuadraticForm ℤ) (N : ℤ) : BinaryQuadraticForm ℤ :=
  ⟨f₁.a * f₂.a, N, (N ^ 2 - f₁.discrim) / (4 * f₁.a * f₂.a)⟩

/-- Defining formula for `unitedCompAt`. -/
theorem unitedCompAt_def (f₁ f₂ : BinaryQuadraticForm ℤ) (N : ℤ) :
    unitedCompAt f₁ f₂ N = ⟨f₁.a * f₂.a, N, (N ^ 2 - f₁.discrim) / (4 * f₁.a * f₂.a)⟩ := by rfl

/-- The leading coefficient of `unitedCompAt f₁ f₂ N` is `f₁.a * f₂.a`. -/
@[simp, grind =] theorem unitedCompAt_a (f₁ f₂ : BinaryQuadraticForm ℤ) (N : ℤ) :
    (unitedCompAt f₁ f₂ N).a = f₁.a * f₂.a := by rfl

/-- The middle coefficient of `unitedCompAt f₁ f₂ N` is `N`. -/
@[simp, grind =] theorem unitedCompAt_b (f₁ f₂ : BinaryQuadraticForm ℤ) (N : ℤ) :
    (unitedCompAt f₁ f₂ N).b = N := by rfl

/-- The third coefficient of `unitedCompAt f₁ f₂ N` is
`(N ^ 2 - f₁.discrim) / (4 * f₁.a * f₂.a)`. -/
@[simp, grind =] theorem unitedCompAt_c (f₁ f₂ : BinaryQuadraticForm ℤ) (N : ℤ) :
    (unitedCompAt f₁ f₂ N).c = (N ^ 2 - f₁.discrim) / (4 * f₁.a * f₂.a) := by rfl

/-- Concordant composition is `unitedCompAt` at the shared middle coefficient `f₁.b`. -/
theorem concordantComp_eq_unitedCompAt (f₁ f₂ : BinaryQuadraticForm ℤ) :
    concordantComp f₁ f₂ = unitedCompAt f₁ f₂ f₁.b := by rfl

/-- The canonical Bézout middle coefficient `N(f₁, f₂) ∈ [0, |2 a₁ a₂|)` of a Dirichlet-united
pair `(f₁, f₂)`, computed via extended Euclidean multipliers `Int.gcdA` and `Int.gcdB` for
`(a₁, a₂)` and `(gcd(a₁, a₂), (b₁ + b₂) / 2)` reduced modulo `2 a₁ a₂`. -/
def unitedMiddle (f₁ f₂ : BinaryQuadraticForm ℤ) : ℤ :=
  let g : ℤ := ↑(Int.gcd f₁.a f₂.a)
  let s : ℤ := (f₁.b + f₂.b) / 2
  let u : ℤ := Int.gcdA f₁.a f₂.a * Int.gcdA g s
  let v : ℤ := Int.gcdB f₁.a f₂.a * Int.gcdA g s
  let w : ℤ := Int.gcdB g s
  (f₁.a * u * f₂.b + f₂.a * v * f₁.b + w * (s * f₁.b - 2 * f₁.a * f₁.c)) % (2 * f₁.a * f₂.a)

/-- Defining formula for `unitedMiddle`. -/
theorem unitedMiddle_def (f₁ f₂ : BinaryQuadraticForm ℤ) :
    unitedMiddle f₁ f₂ = (let g : ℤ := ↑(Int.gcd f₁.a f₂.a); let s : ℤ := (f₁.b + f₂.b) / 2
      (f₁.a * (Int.gcdA f₁.a f₂.a * Int.gcdA g s) * f₂.b +
        f₂.a * (Int.gcdB f₁.a f₂.a * Int.gcdA g s) * f₁.b +
        Int.gcdB g s * (s * f₁.b - 2 * f₁.a * f₁.c)) % (2 * f₁.a * f₂.a)) := by rfl

/-- The canonical united composition `f₁ ∘ f₂ := f₁ ∘_{N(f₁, f₂)} f₂` of two Dirichlet-united
integral binary quadratic forms. -/
def unitedComp (f₁ f₂ : BinaryQuadraticForm ℤ) : BinaryQuadraticForm ℤ :=
  unitedCompAt f₁ f₂ (unitedMiddle f₁ f₂)

/-- Defining formula for `unitedComp`. -/
theorem unitedComp_def (f₁ f₂ : BinaryQuadraticForm ℤ) :
    unitedComp f₁ f₂ = unitedCompAt f₁ f₂ (unitedMiddle f₁ f₂) := by rfl

/-- The leading coefficient of `unitedComp f₁ f₂` is `f₁.a * f₂.a`. -/
@[simp, grind =] theorem unitedComp_a (f₁ f₂ : BinaryQuadraticForm ℤ) :
    (unitedComp f₁ f₂).a = f₁.a * f₂.a := by rfl

/-- The middle coefficient of `unitedComp f₁ f₂` is `unitedMiddle f₁ f₂`. -/
@[simp, grind =] theorem unitedComp_b (f₁ f₂ : BinaryQuadraticForm ℤ) :
    (unitedComp f₁ f₂).b = unitedMiddle f₁ f₂ := by rfl

/-- The third coefficient of `unitedComp f₁ f₂` is
`((unitedMiddle f₁ f₂) ^ 2 - f₁.discrim) / (4 * f₁.a * f₂.a)`. -/
@[simp, grind =] theorem unitedComp_c (f₁ f₂ : BinaryQuadraticForm ℤ) :
    (unitedComp f₁ f₂).c = ((unitedMiddle f₁ f₂) ^ 2 - f₁.discrim) / (4 * f₁.a * f₂.a) := by rfl

/-! ### Arndt's congruences and bilinear united composition -/
private lemma two_mul_ediv_add_b {f₁ f₂ : BinaryQuadraticForm ℤ}
    (hD : f₁.discrim = f₂.discrim) : 2 * ((f₁.b + f₂.b) / 2) = f₁.b + f₂.b := by
  have hD' : f₁.b ^ 2 - 4 * f₁.a * f₁.c = f₂.b ^ 2 - 4 * f₂.a * f₂.c := by
    simpa only [discrim_def, discrim] using hD
  obtain ⟨e, he⟩ : 2 ∣ f₁.b + f₂.b := by
    have hprod : Even ((f₁.b - f₂.b) * (f₁.b + f₂.b)) :=
      ⟨2 * (f₁.a * f₁.c - f₂.a * f₂.c), by linear_combination hD'⟩
    rcases Int.even_mul.mp hprod with h' | h'
    · rw [show f₁.b + f₂.b = f₁.b - f₂.b + 2 * f₂.b by ring]
      exact (h'.add (even_two_mul f₂.b)).two_dvd
    · exact h'.two_dvd
  omega

/-- Symmetry of `IsDirichletUnited` upon swapping `f₁` and `f₂`. -/
theorem IsDirichletUnited.symm {f₁ f₂ : BinaryQuadraticForm ℤ} (h : IsDirichletUnited f₁ f₂) :
    IsDirichletUnited f₂ f₁ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by have := h.2.2.2; rwa [Int.gcd_comm f₂.a f₁.a, add_comm]⟩

private lemma bezout_united {f₁ f₂ : BinaryQuadraticForm ℤ} (h : IsDirichletUnited f₁ f₂) :
    let g : ℤ := ↑(Int.gcd f₁.a f₂.a)
    let s : ℤ := (f₁.b + f₂.b) / 2
    f₁.a * (Int.gcdA f₁.a f₂.a * Int.gcdA g s) +
      f₂.a * (Int.gcdB f₁.a f₂.a * Int.gcdA g s) + s * Int.gcdB g s = 1 := by
  have hab1 := Int.gcd_eq_gcd_ab f₁.a f₂.a
  have hab2 := Int.gcd_eq_gcd_ab (↑(Int.gcd f₁.a f₂.a) : ℤ) ((f₁.b + f₂.b) / 2)
  rw [h.2.2.2, Nat.cast_one] at hab2; dsimp only
  linear_combination -Int.gcdA (↑(Int.gcd f₁.a f₂.a) : ℤ) ((f₁.b + f₂.b) / 2) * hab1 - hab2

/-- For a Dirichlet-united pair `(f₁, f₂)`, `unitedMiddle f₁ f₂` lies in `[0, |2 a₁ a₂|)` and
satisfies Arndt's three congruences modulo `2 a₁`, `2 a₂`, and `4 a₁ a₂`. -/
theorem unitedMiddle_arndt_spec {f₁ f₂ : BinaryQuadraticForm ℤ} (h : IsDirichletUnited f₁ f₂) :
    0 ≤ unitedMiddle f₁ f₂ ∧ unitedMiddle f₁ f₂ < |2 * f₁.a * f₂.a| ∧
      unitedMiddle f₁ f₂ ≡ f₁.b [ZMOD 2 * f₁.a] ∧
      unitedMiddle f₁ f₂ ≡ f₂.b [ZMOD 2 * f₂.a] ∧
      (unitedMiddle f₁ f₂) ^ 2 ≡ f₁.discrim [ZMOD 4 * f₁.a * f₂.a] := by
  have h2a : 2 * f₁.a * f₂.a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero h.1) h.2.1
  have hD' : f₁.b ^ 2 - 4 * f₁.a * f₁.c = f₂.b ^ 2 - 4 * f₂.a * f₂.c := by
    simpa only [discrim_def, discrim] using h.2.2.1
  have hs2 := two_mul_ediv_add_b h.2.2.1
  have hbez := bezout_united h
  set g : ℤ := ↑(Int.gcd f₁.a f₂.a); set s : ℤ := (f₁.b + f₂.b) / 2
  set u : ℤ := Int.gcdA f₁.a f₂.a * Int.gcdA g s
  set v : ℤ := Int.gcdB f₁.a f₂.a * Int.gcdA g s
  set w : ℤ := Int.gcdB g s
  set N₀ : ℤ := f₁.a * u * f₂.b + f₂.a * v * f₁.b + w * (s * f₁.b - 2 * f₁.a * f₁.c)
  have ht : s * f₁.b - 2 * f₁.a * f₁.c = s * f₂.b - 2 * f₂.a * f₂.c :=
    mul_left_cancel₀ (two_ne_zero (α := ℤ)) (by linear_combination (f₁.b - f₂.b) * hs2 + hD')
  have hN₀_b₁ : N₀ - f₁.b = 2 * f₁.a * (u * (s - f₁.b) - w * f₁.c) := by
    dsimp only [N₀]; linear_combination f₁.b * hbez - f₁.a * u * hs2
  have hN₀_b₂ : N₀ - f₂.b = 2 * f₂.a * (v * (s - f₂.b) - w * f₂.c) := by
    dsimp only [N₀]; linear_combination w * ht + f₂.b * hbez - f₂.a * v * hs2
  have hN₀_D : N₀ ^ 2 - f₁.discrim =
      (N₀ - f₁.b) * (N₀ - f₂.b) + 4 * f₁.a * f₂.a * (u * f₂.c + v * f₁.c) := by
    rw [discrim_def, discrim]; dsimp only [N₀]
    linear_combination
      -(N₀ - f₁.b) * hs2 + 2 * (s * f₁.b - 2 * f₁.a * f₁.c) * hbez - 2 * f₁.a * u * ht
  set q : ℤ := N₀ / (2 * f₁.a * f₂.a)
  have hq : unitedMiddle f₁ f₂ = N₀ - 2 * f₁.a * f₂.a * q := by
    change N₀ % (2 * f₁.a * f₂.a) = N₀ - 2 * f₁.a * f₂.a * q
    linarith [Int.emod_add_mul_ediv N₀ (2 * f₁.a * f₂.a)]
  refine ⟨Int.emod_nonneg _ h2a,
    by simpa only [unitedMiddle, Int.natCast_natAbs] using Int.emod_lt N₀ h2a,
    Int.modEq_iff_dvd.mpr ⟨-(u * (s - f₁.b) - w * f₁.c - f₂.a * q),
      by linear_combination -hq - hN₀_b₁⟩,
    Int.modEq_iff_dvd.mpr ⟨-(v * (s - f₂.b) - w * f₂.c - f₁.a * q),
      by linear_combination -hq - hN₀_b₂⟩,
    Int.modEq_iff_dvd.mpr ⟨-((u * (s - f₁.b) - w * f₁.c) * (v * (s - f₂.b) - w * f₂.c) +
      u * f₂.c + v * f₁.c + q * (f₁.a * f₂.a * q - N₀)), ?_⟩⟩
  have h1 : N₀ ^ 2 - f₁.discrim = 4 * f₁.a * f₂.a *
      ((u * (s - f₁.b) - w * f₁.c) * (v * (s - f₂.b) - w * f₂.c) + u * f₂.c + v * f₁.c) := by
    rw [hN₀_D, hN₀_b₁, hN₀_b₂]; ring
  have h2 : (unitedMiddle f₁ f₂) ^ 2 - N₀ ^ 2 = 4 * f₁.a * f₂.a * (q * (f₁.a * f₂.a * q - N₀)) := by
    rw [hq]; ring
  linear_combination -h1 - h2

/-- For Dirichlet-united `f₁, f₂`, `0 ≤ unitedMiddle f₁ f₂ < |2 a₁ a₂|`. -/
theorem unitedMiddle_mem_Ico {f₁ f₂ : BinaryQuadraticForm ℤ} (h : IsDirichletUnited f₁ f₂) :
    0 ≤ unitedMiddle f₁ f₂ ∧ unitedMiddle f₁ f₂ < |2 * f₁.a * f₂.a| :=
  ⟨(unitedMiddle_arndt_spec h).1, (unitedMiddle_arndt_spec h).2.1⟩

/-- First Arndt congruence: `unitedMiddle f₁ f₂ ≡ f₁.b [ZMOD 2 * f₁.a]`. -/
theorem unitedMiddle_modEq_left {f₁ f₂ : BinaryQuadraticForm ℤ} (h : IsDirichletUnited f₁ f₂) :
    unitedMiddle f₁ f₂ ≡ f₁.b [ZMOD 2 * f₁.a] := (unitedMiddle_arndt_spec h).2.2.1

/-- Second Arndt congruence: `unitedMiddle f₁ f₂ ≡ f₂.b [ZMOD 2 * f₂.a]`. -/
theorem unitedMiddle_modEq_right {f₁ f₂ : BinaryQuadraticForm ℤ} (h : IsDirichletUnited f₁ f₂) :
    unitedMiddle f₁ f₂ ≡ f₂.b [ZMOD 2 * f₂.a] := (unitedMiddle_arndt_spec h).2.2.2.1

/-- Third Arndt congruence: `(unitedMiddle f₁ f₂)² ≡ f₁.discrim [ZMOD 4 * f₁.a * f₂.a]`. -/
theorem unitedMiddle_sq_modEq_discrim {f₁ f₂ : BinaryQuadraticForm ℤ}
    (h : IsDirichletUnited f₁ f₂) :
    (unitedMiddle f₁ f₂) ^ 2 ≡ f₁.discrim [ZMOD 4 * f₁.a * f₂.a] :=
  (unitedMiddle_arndt_spec h).2.2.2.2

/-- Any two solutions `N₁, N₂ : ℤ` to Arndt's three congruences for a Dirichlet-united pair
`(f₁, f₂)` are congruent modulo `2 a₁ a₂`. -/
theorem arndt_modEq_of_modEq {f₁ f₂ : BinaryQuadraticForm ℤ} (h : IsDirichletUnited f₁ f₂)
    {N₁ N₂ : ℤ}
    (h1₁ : N₁ ≡ f₁.b [ZMOD 2 * f₁.a]) (h1₂ : N₁ ≡ f₂.b [ZMOD 2 * f₂.a])
    (h1₃ : N₁ ^ 2 ≡ f₁.discrim [ZMOD 4 * f₁.a * f₂.a])
    (h2₁ : N₂ ≡ f₁.b [ZMOD 2 * f₁.a]) (h2₂ : N₂ ≡ f₂.b [ZMOD 2 * f₂.a])
    (h2₃ : N₂ ^ 2 ≡ f₁.discrim [ZMOD 4 * f₁.a * f₂.a]) :
    N₁ ≡ N₂ [ZMOD 2 * f₁.a * f₂.a] := by
  have hs2 := two_mul_ediv_add_b h.2.2.1
  have hbez := bezout_united h
  obtain ⟨r₁, hr₁⟩ := Int.modEq_iff_dvd.mp (h1₁.trans h2₁.symm)
  obtain ⟨r₂, hr₂⟩ := Int.modEq_iff_dvd.mp (h1₂.trans h2₂.symm)
  obtain ⟨m₁, hm₁⟩ := Int.modEq_iff_dvd.mp h1₁
  obtain ⟨m₂, hm₂⟩ := Int.modEq_iff_dvd.mp h2₂
  obtain ⟨r₃, hr₃⟩ := Int.modEq_iff_dvd.mp (h1₃.trans h2₃.symm)
  have hs_div : (N₂ - N₁) * ((f₁.b + f₂.b) / 2) = 2 * f₁.a * f₂.a * (r₂ * m₁ + r₁ * m₂ + r₃) := by
    apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
    linear_combination
      (N₂ - N₁) * (hs2 + hm₁ + hm₂) + hr₃ + 2 * f₁.a * m₁ * hr₂ + 2 * f₂.a * m₂ * hr₁
  rw [Int.modEq_iff_dvd]
  refine ⟨Int.gcdA f₁.a f₂.a * Int.gcdA (↑(Int.gcd f₁.a f₂.a)) ((f₁.b + f₂.b) / 2) * r₂ +
      Int.gcdB f₁.a f₂.a * Int.gcdA (↑(Int.gcd f₁.a f₂.a)) ((f₁.b + f₂.b) / 2) * r₁ +
      (r₂ * m₁ + r₁ * m₂ + r₃) * Int.gcdB (↑(Int.gcd f₁.a f₂.a)) ((f₁.b + f₂.b) / 2), ?_⟩
  linear_combination -(N₂ - N₁) * hbez +
    Int.gcdA f₁.a f₂.a * Int.gcdA (↑(Int.gcd f₁.a f₂.a)) ((f₁.b + f₂.b) / 2) * f₁.a * hr₂ +
    Int.gcdB f₁.a f₂.a * Int.gcdA (↑(Int.gcd f₁.a f₂.a)) ((f₁.b + f₂.b) / 2) * f₂.a * hr₁ +
    Int.gcdB (↑(Int.gcd f₁.a f₂.a)) ((f₁.b + f₂.b) / 2) * hs_div

/-- Every solution `N' : ℤ` to Arndt's three congruences for a Dirichlet-united pair `(f₁, f₂)` is
congruent modulo `2 a₁ a₂` to `unitedMiddle f₁ f₂`. -/
theorem modEq_unitedMiddle_of_arndt {f₁ f₂ : BinaryQuadraticForm ℤ} (h : IsDirichletUnited f₁ f₂)
    {N' : ℤ} (h₁ : N' ≡ f₁.b [ZMOD 2 * f₁.a]) (h₂ : N' ≡ f₂.b [ZMOD 2 * f₂.a])
    (h₃ : N' ^ 2 ≡ f₁.discrim [ZMOD 4 * f₁.a * f₂.a]) :
    N' ≡ unitedMiddle f₁ f₂ [ZMOD 2 * f₁.a * f₂.a] :=
  arndt_modEq_of_modEq h h₁ h₂ h₃ (unitedMiddle_modEq_left h) (unitedMiddle_modEq_right h)
    (unitedMiddle_sq_modEq_discrim h)

/-- Arndt's existence and uniqueness theorem: for a Dirichlet-united pair `(f₁, f₂)`,
`unitedMiddle f₁ f₂` is the unique integer in `[0, |2 a₁ a₂|)` satisfying Arndt's three
congruences. -/
theorem existsUnique_unitedMiddle_modEq {f₁ f₂ : BinaryQuadraticForm ℤ}
    (h : IsDirichletUnited f₁ f₂) :
    ∃! N : ℤ, 0 ≤ N ∧ N < |2 * f₁.a * f₂.a| ∧
      N ≡ f₁.b [ZMOD 2 * f₁.a] ∧ N ≡ f₂.b [ZMOD 2 * f₂.a] ∧
      N ^ 2 ≡ f₁.discrim [ZMOD 4 * f₁.a * f₂.a] := by
  refine ⟨unitedMiddle f₁ f₂, unitedMiddle_arndt_spec h, fun N' ⟨hge, hlt, h₁, h₂, h₃⟩ ↦ ?_⟩
  obtain ⟨hge₀, hlt₀⟩ := unitedMiddle_mem_Ico h
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (modEq_unitedMiddle_of_arndt h h₁ h₂ h₃)
  have hpos : 0 < |2 * f₁.a * f₂.a| :=
    abs_pos.mpr (mul_ne_zero (mul_ne_zero two_ne_zero h.1) h.2.1)
  have hdiff : |unitedMiddle f₁ f₂ - N'| < |2 * f₁.a * f₂.a| := abs_lt.mpr ⟨by omega, by omega⟩
  rw [hq, abs_mul] at hdiff
  rw [abs_eq_zero.mp (by nlinarith [abs_nonneg q] : |q| = 0), mul_zero] at hq; omega

/-- For a Dirichlet-united pair `(f₁, f₂)`, `unitedMiddle f₁ f₂ = unitedMiddle f₂ f₁`. -/
theorem unitedMiddle_comm {f₁ f₂ : BinaryQuadraticForm ℤ} (h : IsDirichletUnited f₁ f₂) :
    unitedMiddle f₁ f₂ = unitedMiddle f₂ f₁ := by
  obtain ⟨hge, hlt, h₁, h₂, h₃⟩ := unitedMiddle_arndt_spec h.symm
  refine (existsUnique_unitedMiddle_modEq h).unique
    (unitedMiddle_arndt_spec h) ⟨hge, ?_, h₂, h₁, ?_⟩
  · simpa only [mul_right_comm (2 : ℤ) f₁.a f₂.a] using hlt
  · rw [h.2.2.1]; simpa only [mul_right_comm (4 : ℤ) f₁.a f₂.a] using h₃

/-- Commutativity of canonical united composition: `unitedComp f₁ f₂ = unitedComp f₂ f₁`. -/
theorem unitedComp_comm {f₁ f₂ : BinaryQuadraticForm ℤ} (h : IsDirichletUnited f₁ f₂) :
    unitedComp f₁ f₂ = unitedComp f₂ f₁ := by
  ext <;> simp only [unitedComp_a, unitedComp_b, unitedComp_c, mul_comm f₁.a f₂.a,
    unitedMiddle_comm h, h.2.2.1, mul_right_comm (4 : ℤ) f₁.a f₂.a]

/-- Under Arndt's congruences on `N`, `unitedCompAt f₁ f₂ N` preserves `f₁.discrim`. -/
theorem discrim_unitedCompAt {f₁ f₂ : BinaryQuadraticForm ℤ} (h : IsDirichletUnited f₁ f₂)
    {N : ℤ} (h₃ : N ^ 2 ≡ f₁.discrim [ZMOD 4 * f₁.a * f₂.a]) :
    (unitedCompAt f₁ f₂ N).discrim = f₁.discrim := by
  have hCN := Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp h₃.symm)
  rw [discrim_def, discrim, unitedCompAt_a, unitedCompAt_b, unitedCompAt_c]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero four_ne_zero h.1) h.2.1)
  linear_combination -4 * f₁.a * f₂.a * hCN

private lemma T_zpow_smul_eq_dirichlet_shape {f₁ f₂ : BinaryQuadraticForm ℤ}
    (h : IsDirichletUnited f₁ f₂) {N : ℤ}
    (h₁ : N ≡ f₁.b [ZMOD 2 * f₁.a]) (h₂ : N ≡ f₂.b [ZMOD 2 * f₂.a])
    (h₃ : N ^ 2 ≡ f₁.discrim [ZMOD 4 * f₁.a * f₂.a]) :
    let k₁ : ℤ := (N - f₁.b) / (2 * f₁.a)
    let k₂ : ℤ := (N - f₂.b) / (2 * f₂.a)
    let C_N : ℤ := (N ^ 2 - f₁.discrim) / (4 * f₁.a * f₂.a)
    ModularGroup.T ^ (-k₁) • f₁ = ⟨f₁.a, N, f₂.a * C_N⟩ ∧
      ModularGroup.T ^ (-k₂) • f₂ = ⟨f₂.a, N, f₁.a * C_N⟩ := by
  obtain ⟨ha₁, ha₂, hD, -⟩ := h
  have hD1 : f₁.b ^ 2 - 4 * f₁.a * f₁.c = f₁.discrim := rfl
  have hD2 : f₂.b ^ 2 - 4 * f₂.a * f₂.c = f₁.discrim := by
    simpa only [discrim_def, discrim] using hD.symm
  have hk₁ := Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp h₁.symm)
  have hk₂ := Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp h₂.symm)
  have hCN := Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp h₃.symm)
  constructor
  · rw [T_zpow_smul]; ext
    · rfl
    · dsimp only; linear_combination hk₁
    · dsimp only; apply mul_left_cancel₀ (mul_ne_zero (four_ne_zero (α := ℤ)) ha₁)
      linear_combination -hD1 - hCN + (N + f₁.b + 2 * f₁.a * ((N - f₁.b) / (2 * f₁.a))) * hk₁
  · rw [T_zpow_smul]; ext
    · rfl
    · dsimp only; linear_combination hk₂
    · dsimp only; apply mul_left_cancel₀ (mul_ne_zero (four_ne_zero (α := ℤ)) ha₂)
      linear_combination -hD2 - hCN + (N + f₂.b + 2 * f₂.a * ((N - f₂.b) / (2 * f₂.a))) * hk₂

/-- Under Arndt's congruences on `N`, `unitedCompAt f₁ f₂ N` preserves `IsPrimitive`. -/
theorem isPrimitive_unitedCompAt {f₁ f₂ : BinaryQuadraticForm ℤ} (h : IsDirichletUnited f₁ f₂)
    {N : ℤ} (h₁ : N ≡ f₁.b [ZMOD 2 * f₁.a]) (h₂ : N ≡ f₂.b [ZMOD 2 * f₂.a])
    (h₃ : N ^ 2 ≡ f₁.discrim [ZMOD 4 * f₁.a * f₂.a])
    (hp₁ : f₁.IsPrimitive) (hp₂ : f₂.IsPrimitive) :
    (unitedCompAt f₁ f₂ N).IsPrimitive := by
  obtain ⟨hT₁, hT₂⟩ := T_zpow_smul_eq_dirichlet_shape h h₁ h₂ h₃
  rw [unitedCompAt_def]
  exact isPrimitive_mk_mul_of_isPrimitive
    (by rw [← hT₁, isPrimitive_smul_iff]; exact hp₁)
    (by rw [← hT₂, isPrimitive_smul_iff]; exact hp₂)

/-- Under Arndt's congruences on `N`, `unitedCompAt f₁ f₂ N` preserves positive definiteness. -/
theorem posDef_unitedCompAt {f₁ f₂ : BinaryQuadraticForm ℤ} (h : IsDirichletUnited f₁ f₂)
    {N : ℤ} (h₃ : N ^ 2 ≡ f₁.discrim [ZMOD 4 * f₁.a * f₂.a])
    (ha₁ : 0 < f₁.a) (ha₂ : 0 < f₂.a) (hneg : f₁.discrim < 0) :
    0 < (unitedCompAt f₁ f₂ N).a ∧ (unitedCompAt f₁ f₂ N).discrim < 0 :=
  ⟨by rw [unitedCompAt_a]; exact mul_pos ha₁ ha₂, (discrim_unitedCompAt h h₃).trans_lt hneg⟩

/-- Ring-polymorphic bilinear composition identity: for a Dirichlet-united pair `(f₁, f₂)` and any
`N : ℤ` satisfying Arndt's three congruences, over any commutative ring `R`,
`f₁(x₁, y₁) * f₂(x₂, y₂) = (f₁ ∘_N f₂)(X_N, Y)`. -/
theorem eval_map_unitedCompAt {R : Type*} [CommRing R] {f₁ f₂ : BinaryQuadraticForm ℤ}
    (h : IsDirichletUnited f₁ f₂) {N : ℤ}
    (h₁ : N ≡ f₁.b [ZMOD 2 * f₁.a]) (h₂ : N ≡ f₂.b [ZMOD 2 * f₂.a])
    (h₃ : N ^ 2 ≡ f₁.discrim [ZMOD 4 * f₁.a * f₂.a]) (x₁ y₁ x₂ y₂ : R) :
    let k₁ : ℤ := (N - f₁.b) / (2 * f₁.a)
    let k₂ : ℤ := (N - f₂.b) / (2 * f₂.a)
    let C_N : ℤ := (N ^ 2 - f₁.discrim) / (4 * f₁.a * f₂.a)
    let s : ℤ := (f₁.b + f₂.b) / 2
    let X_N : R := x₁ * x₂ - k₂ * x₁ * y₂ - k₁ * x₂ * y₁ + ((k₁ * k₂ - C_N : ℤ) : R) * y₁ * y₂
    let Y : R := f₁.a * x₁ * y₂ + f₂.a * x₂ * y₁ + s * y₁ * y₂
    (f₁.map (algebraMap ℤ R)).eval x₁ y₁ * (f₂.map (algebraMap ℤ R)).eval x₂ y₂ =
      ((unitedCompAt f₁ f₂ N).map (algebraMap ℤ R)).eval X_N Y := by
  obtain ⟨hT₁, hT₂⟩ := T_zpow_smul_eq_dirichlet_shape h h₁ h₂ h₃
  have hs2 := two_mul_ediv_add_b h.2.2.1
  set s : ℤ := (f₁.b + f₂.b) / 2
  set k₁ : ℤ := (N - f₁.b) / (2 * f₁.a)
  set k₂ : ℤ := (N - f₂.b) / (2 * f₂.a)
  set C_N : ℤ := (N ^ 2 - f₁.discrim) / (4 * f₁.a * f₂.a)
  have hk₁ : 2 * f₁.a * k₁ = N - f₁.b := Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp h₁.symm)
  have hk₂ : 2 * f₂.a * k₂ = N - f₂.b := Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp h₂.symm)
  rw [T_zpow_smul] at hT₁ hT₂
  have hc₁ : f₁.c = f₂.a * C_N - f₁.a * k₁ ^ 2 - f₁.b * k₁ := by
    have := congrArg c hT₁; dsimp only at this; linarith
  have hc₂ : f₂.c = f₁.a * C_N - f₂.a * k₂ ^ 2 - f₂.b * k₂ := by
    have := congrArg c hT₂; dsimp only at this; linarith
  have hN1 : f₁.b = N - 2 * f₁.a * k₁ := by linear_combination hk₁
  have hN2 : f₂.b = N - 2 * f₂.a * k₂ := by linear_combination hk₂
  have hs_eq : s = N - f₁.a * k₁ - f₂.a * k₂ :=
    mul_left_cancel₀ (two_ne_zero (α := ℤ)) (by linear_combination hs2 + hk₁ + hk₂)
  dsimp only
  simp only [eval_def, map_a, map_b, map_c, unitedCompAt_a, unitedCompAt_b, unitedCompAt_c,
    eq_intCast]
  rw [hc₁, hc₂, hN1, hN2]
  change _ = _ * _ + _ * _ * (↑f₁.a * x₁ * y₂ + ↑f₂.a * x₂ * y₁ + ↑s * y₁ * y₂) +
    _ * (↑f₁.a * x₁ * y₂ + ↑f₂.a * x₂ * y₁ + ↑s * y₁ * y₂) ^ 2
  rw [hs_eq]; push_cast; ring

/-- Integral specialization of the bilinear united composition identity:
`f₁.eval x₁ y₁ * f₂.eval x₂ y₂ = (unitedCompAt f₁ f₂ N).eval X_N Y`. -/
theorem eval_unitedCompAt {f₁ f₂ : BinaryQuadraticForm ℤ} (h : IsDirichletUnited f₁ f₂) {N : ℤ}
    (h₁ : N ≡ f₁.b [ZMOD 2 * f₁.a]) (h₂ : N ≡ f₂.b [ZMOD 2 * f₂.a])
    (h₃ : N ^ 2 ≡ f₁.discrim [ZMOD 4 * f₁.a * f₂.a]) (x₁ y₁ x₂ y₂ : ℤ) :
    let k₁ : ℤ := (N - f₁.b) / (2 * f₁.a)
    let k₂ : ℤ := (N - f₂.b) / (2 * f₂.a)
    let C_N : ℤ := (N ^ 2 - f₁.discrim) / (4 * f₁.a * f₂.a)
    let s : ℤ := (f₁.b + f₂.b) / 2
    let X_N : ℤ := x₁ * x₂ - k₂ * x₁ * y₂ - k₁ * x₂ * y₁ + (k₁ * k₂ - C_N) * y₁ * y₂
    let Y : ℤ := f₁.a * x₁ * y₂ + f₂.a * x₂ * y₁ + s * y₁ * y₂
    f₁.eval x₁ y₁ * f₂.eval x₂ y₂ = (unitedCompAt f₁ f₂ N).eval X_N Y := by
  have hmap : ∀ g : BinaryQuadraticForm ℤ, g.map (algebraMap ℤ ℤ) = g := fun g ↦ by ext <;> simp
  simpa only [hmap, Int.cast_id] using eval_map_unitedCompAt (R := ℤ) h h₁ h₂ h₃ x₁ y₁ x₂ y₂

/-! ### Form class group and isomorphism with the Picard group -/

open GlobalNumberFields

/-- `unitedComp f₁ f₂` of Dirichlet-united primitive positive-definite forms of discriminant `-n`
remains primitive positive-definite of discriminant `-n`. -/
theorem unitedComp_mem_posDef_inf_primitiveForms (n : ℕ) [NeZero n]
    {f₁ f₂ : ↥(posDef n ⊓ primitiveForms (-n))}
    (hunited : IsDirichletUnited (f₁ : BinaryQuadraticForm ℤ) (f₂ : BinaryQuadraticForm ℤ)) :
    unitedComp (f₁ : BinaryQuadraticForm ℤ) f₂ ∈ posDef n ⊓ primitiveForms (-n) := by
  rw [mem_posDef_inf_primitiveForms, unitedComp_def]
  refine ⟨(discrim_unitedCompAt hunited (unitedMiddle_sq_modEq_discrim hunited)).trans
      ((mem_posDef_inf_primitiveForms n).mp f₁.property).1, ?_,
    isPrimitive_unitedCompAt hunited (unitedMiddle_modEq_left hunited)
      (unitedMiddle_modEq_right hunited) (unitedMiddle_sq_modEq_discrim hunited)
      ((mem_posDef_inf_primitiveForms n).mp f₁.property).2.2
      ((mem_posDef_inf_primitiveForms n).mp f₂.property).2.2⟩
  rw [unitedCompAt_a]
  exact mul_pos ((mem_posDef_inf_primitiveForms n).mp f₁.property).2.1
    ((mem_posDef_inf_primitiveForms n).mp f₂.property).2.1

section FormClassGroup

variable (n : ℕ) [NeZero n] [Fact ((-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)]

/-- The canonical finite commutative group structure on `PosDefProperClass n`, transported from
`Pic (QuadraticOrder.numberFieldOrder (-n) Fact.out)` across `posDefProperClassEquivPic`. -/
noncomputable instance instCommGroupPosDefProperClass : CommGroup (PosDefProperClass n) :=
  (posDefProperClassEquivPic n Fact.out).commGroup

/-- The form-ideal correspondence upgraded to a multiplicative group isomorphism
`PosDefProperClass n ≃* Pic (QuadraticOrder.numberFieldOrder (-n) Fact.out)`. -/
noncomputable def posDefProperClassMulEquivPic :
    PosDefProperClass n ≃* Pic (QuadraticOrder.numberFieldOrder (-n) Fact.out) :=
  (posDefProperClassEquivPic n Fact.out).mulEquiv

/-- Applying `posDefProperClassMulEquivPic n` computes `posDefProperClassToPic n`. -/
theorem posDefProperClassMulEquivPic_apply (q : PosDefProperClass n) :
    posDefProperClassMulEquivPic n q = posDefProperClassToPic n Fact.out q := by
  change (posDefProperClassEquivPic n Fact.out).mulEquiv q = _
  rw [Equiv.mulEquiv_apply, posDefProperClassEquivPic_apply]

/-- The identity element of `PosDefProperClass n` is the proper class of `principalForm (-n)`. -/
theorem one_posDefProperClass_eq :
    (1 : PosDefProperClass n) =
      Quotient.mk _
        ⟨principalForm (-n), principalForm_mem_posDef_inf_primitiveForms n Fact.out⟩ := by
  apply (posDefProperClassMulEquivPic n).injective
  rw [map_one, posDefProperClassMulEquivPic_apply, posDefProperClassToPic_principalForm]

/-- The inverse in `PosDefProperClass n` is the opposite-form involution `reflectedClass n`. -/
@[simp]
theorem inv_posDefProperClass_eq (q : PosDefProperClass n) :
    q⁻¹ = reflectedClass n q := by
  induction q using Quotient.inductionOn with | h f => ?_
  apply (posDefProperClassMulEquivPic n).injective
  rw [map_inv, reflectedClass_mk, posDefProperClassMulEquivPic_apply,
    posDefProperClassMulEquivPic_apply]
  exact (posDefProperClassToPic_mk_eq_inv_of_eq_reflected n Fact.out rfl).symm

/-- On Dirichlet-united primitive positive-definite representatives `f₁, f₂`, the group product in
`PosDefProperClass n` is represented by `unitedComp f₁ f₂`. -/
theorem mul_posDefProperClass_mk_eq_unitedComp
    (f₁ f₂ : ↥(posDef n ⊓ primitiveForms (-n)))
    (hunited : IsDirichletUnited (f₁ : BinaryQuadraticForm ℤ) (f₂ : BinaryQuadraticForm ℤ)) :
    (Quotient.mk _ f₁ : PosDefProperClass n) * Quotient.mk _ f₂ =
      Quotient.mk _ ⟨unitedComp f₁ f₂, unitedComp_mem_posDef_inf_primitiveForms n hunited⟩ := by
  obtain ⟨hT₁, hT₂⟩ := T_zpow_smul_eq_dirichlet_shape hunited (unitedMiddle_modEq_left hunited)
    (unitedMiddle_modEq_right hunited) (unitedMiddle_sq_modEq_discrim hunited)
  set N := unitedMiddle (f₁ : BinaryQuadraticForm ℤ) (f₂ : BinaryQuadraticForm ℤ)
  set k₁ : ℤ := (N - (f₁ : BinaryQuadraticForm ℤ).b) / (2 * (f₁ : BinaryQuadraticForm ℤ).a)
  set k₂ : ℤ := (N - (f₂ : BinaryQuadraticForm ℤ).b) / (2 * (f₂ : BinaryQuadraticForm ℤ).a)
  apply (posDefProperClassMulEquivPic n).injective
  have hq₁ : (Quotient.mk _ f₁ : PosDefProperClass n) =
      Quotient.mk _ (ModularGroup.T ^ (-k₁) • f₁) := orbitRel.Quotient.quotient_smul_eq.symm
  have hq₂ : (Quotient.mk _ f₂ : PosDefProperClass n) =
      Quotient.mk _ (ModularGroup.T ^ (-k₂) • f₂) := orbitRel.Quotient.quotient_smul_eq.symm
  rw [map_mul, posDefProperClassMulEquivPic_apply, posDefProperClassMulEquivPic_apply,
    posDefProperClassMulEquivPic_apply, hq₁, hq₂]
  exact posDefProperClassToPic_mk_mul_of_united n Fact.out hT₁ hT₂
    ((unitedComp_def _ _).trans (unitedCompAt_def _ _ _))

end FormClassGroup

/-! ### Ambiguous reduced forms and `2`-torsion bijections -/
/-- A Gauss-reduced binary quadratic form `f` of negative discriminant is properly
`SL(2, ℤ)`-equivalent to its reflection `f.reflected` if and only if `b = 0`, `b = a`, or
`a = c`. -/
theorem exists_smul_eq_reflected_iff_isAmbiguousBoundary {f : BinaryQuadraticForm ℤ}
    (hred : IsReducedForm f) (hneg : f.discrim < 0) :
    (∃ γ : SL(2, ℤ), γ • f = f.reflected) ↔ IsAmbiguousBoundary f := by
  constructor
  · rintro ⟨γ, hγ⟩
    by_contra hnot
    rw [isAmbiguousBoundary_iff, not_or, not_or] at hnot
    obtain ⟨hb0, hba_ne, hac_ne⟩ := hnot
    obtain ⟨hba, hac, hsign⟩ := isReducedForm_iff.mp hred
    have hba_lt : |f.b| < f.a := lt_of_le_of_ne hba fun h ↦
      hba_ne ((abs_of_nonneg (hsign (Or.inl h))) ▸ h)
    have hac_lt : f.a < f.c := lt_of_le_of_ne hac hac_ne
    set D : ℕ := (-f.discrim).natAbs
    have hD_nz : NeZero D := ⟨by omega⟩
    have hfD : f.discrim = -D := by omega
    have ha_pos : 0 < f.a := pos_of_nonneg_of_discrim_lt_zero
      ((abs_nonneg _).trans hba) ((discrim_def f).symm.trans_lt hneg)
    have hf_pos : f ∈ posDef D := mem_posDef.mpr ⟨hfD, ha_pos⟩
    have href_pos : f.reflected ∈ posDef D := mem_posDef.mpr ⟨by simp [hfD], by simp [ha_pos]⟩
    have href_red : IsReducedForm f.reflected := by
      simp only [isReducedForm_iff, reflected_a, reflected_b, reflected_c, abs_neg]
      exact ⟨hba_lt.le, hac_lt.le, fun h ↦ by omega⟩
    have hquot : (Quotient.mk'' ⟨f, hf_pos⟩ : orbitRel.Quotient SL(2, ℤ) (posDef D)) =
        Quotient.mk'' ⟨f.reflected, href_pos⟩ :=
      Quotient.sound' ⟨γ⁻¹, Subtype.ext <| by simp [← hγ]⟩
    have heq := congrArg (fun x : posDef D ↦ x.val.b)
      (orbit_mk_injOn_isReducedForm hred href_red hquot)
    simp only [reflected_b] at heq; omega
  · rintro (hb0 | hba_eq | hac_eq)
    · exact ⟨1, by ext <;> simp [hb0]⟩
    · refine ⟨ModularGroup.T, ?_⟩; rw [T_smul]; ext <;> simp [hba_eq]; ring
    · exact ⟨ModularGroup.S, by ext <;> simp [hac_eq]⟩

section TwoTorsionBijection

variable (n : ℕ) [NeZero n] [Fact ((-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)]

/-- A primitive reduced form of discriminant `-n` has `2`-torsion proper class if and only if it
lies in `ambiguousReducedForms n`. -/
theorem sq_posDefProperClass_mk_eq_one_iff_isAmbiguousBoundary (f : primitiveReducedForms n) :
    (Quotient.mk _ ⟨f.val, mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms f.property⟩ :
        PosDefProperClass n) ^ 2 = 1 ↔ IsAmbiguousBoundary f.val := by
  obtain ⟨hfD, hred, -⟩ := (mem_primitiveReducedForms (NeZero.ne n)).mp f.property
  have hneg : f.val.discrim < 0 := hfD ▸ neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  rw [sq, mul_eq_one_iff_eq_inv, inv_posDefProperClass_eq, reflectedClass_mk, Quotient.eq]
  refine ⟨fun h ↦ (exists_smul_eq_reflected_iff_isAmbiguousBoundary hred hneg).mp ?_, fun h ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    exact ⟨γ⁻¹, by simpa [inv_smul_eq_iff] using (congrArg Subtype.val hγ).symm⟩
  · obtain ⟨γ, hγ⟩ := (exists_smul_eq_reflected_iff_isAmbiguousBoundary hred hneg).mpr h
    exact orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨γ⁻¹, Subtype.ext <| by simp [← hγ]⟩)

/-- Gauss reduction restricts to a bijection between the `2`-torsion subgroup of
`PosDefProperClass n` and `ambiguousReducedForms n`. -/
noncomputable def posDefProperClassTwoTorsionEquivAmbiguous :
    MonoidHom.ker (powMonoidHom 2 : PosDefProperClass n →* PosDefProperClass n) ≃
      ambiguousReducedForms n := by
  let eRed : primitiveReducedForms n ≃ PosDefProperClass n :=
    Equiv.ofBijective
      (fun f ↦ Quotient.mk _ ⟨f.val,
        mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms f.property⟩)
      posDefProperClass_mk_primitiveReducedForms_bijective
  refine ((Equiv.subtypeEquiv eRed.symm fun q ↦ ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun f : BinaryQuadraticForm ℤ ↦ f ∈ primitiveReducedForms n)
      (fun f : BinaryQuadraticForm ℤ ↦ IsAmbiguousBoundary f))).trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_ambiguousReducedForms_iff.symm)
  rw [MonoidHom.mem_ker, powMonoidHom_apply]
  conv_lhs => rw [← eRed.apply_symm_apply q]
  exact sq_posDefProperClass_mk_eq_one_iff_isAmbiguousBoundary n (eRed.symm q)

/-- Gauss reduction restricts to a bijection between the `2`-torsion subgroup of
`Pic (QuadraticOrder.numberFieldOrder (-n) Fact.out)` and `ambiguousReducedForms n`. -/
noncomputable def picTwoTorsionEquivAmbiguous :
    MonoidHom.ker (powMonoidHom 2 :
      Pic (QuadraticOrder.numberFieldOrder (-n) Fact.out) →*
        Pic (QuadraticOrder.numberFieldOrder (-n) Fact.out)) ≃
      ambiguousReducedForms n :=
  (Equiv.subtypeEquiv (posDefProperClassMulEquivPic n).symm.toEquiv fun c ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, powMonoidHom_apply, powMonoidHom_apply]
    change c ^ 2 = 1 ↔ (posDefProperClassMulEquivPic n).symm c ^ 2 = 1
    rw [← map_pow, MulEquiv.map_eq_one_iff]).trans
    (posDefProperClassTwoTorsionEquivAmbiguous n)

end TwoTorsionBijection

end BinaryQuadraticForm

/-! ### Gauss's genus `2`-torsion theorem and divisor bijections -/

section GenusTwoTorsion

open BinaryQuadraticForm GlobalNumberFields
private lemma card_divisors_of_squarefree {k : ℕ} (hk : Squarefree k) :
    #k.divisors = 2 ^ #k.primeFactors := by
  rw [Nat.card_divisors hk.ne_zero, Finset.prod_congr rfl fun p hp ↦ ?_, Finset.prod_const]
  have := hk.natFactorization_le_one p
  have : k.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  omega

private lemma two_mul_card_divisors_lt_sq {k : ℕ} (hk : Squarefree k) (hk1 : k ≠ 1) :
    2 * #{d ∈ k.divisors | d ^ 2 < k} = #k.divisors := by
  have hk0 := hk.ne_zero
  have hpart : k.divisors = {d ∈ k.divisors | d ^ 2 < k} ∪ {d ∈ k.divisors | k < d ^ 2} := by
    ext d; simp only [mem_union, mem_filter]
    refine ⟨fun hd ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases lt_trichotomy (d ^ 2) k with hlt | heq | hgt
    · exact Or.inl ⟨hd, hlt⟩
    · exfalso
      have hd1 := Nat.isUnit_iff.mp (hk d (heq ▸ sq d ▸ dvd_rfl))
      subst hd1; exact hk1 heq.symm
    · exact Or.inr ⟨hd, hgt⟩
  have hdisj : Disjoint {d ∈ k.divisors | d ^ 2 < k} {d ∈ k.divisors | k < d ^ 2} :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ (lt_asymm h1 h2).elim
  have hbij : #{d ∈ k.divisors | d ^ 2 < k} = #{d ∈ k.divisors | k < d ^ 2} :=
    Finset.card_bij' (fun d _ ↦ k / d) (fun q _ ↦ k / q)
      (fun d hd ↦ by
        obtain ⟨hdk, hlt⟩ := mem_filter.mp hd
        have hdv := (Nat.mem_divisors.mp hdk).1
        have hmul := Nat.mul_div_cancel' hdv
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdv, hk0⟩,
          by nlinarith [mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero hk0)]⟩)
      (fun q hq ↦ by
        obtain ⟨hqk, hgt⟩ := mem_filter.mp hq
        have hqv := (Nat.mem_divisors.mp hqk).1
        have hmul := Nat.mul_div_cancel' hqv
        refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hqv, hk0⟩, ?_⟩
        by_contra! hle
        have h1 := Nat.mul_le_mul_left (q ^ 2) hle
        have h2 : q ^ 2 * (k / q) ^ 2 = k ^ 2 := by linear_combination (q * (k / q) + k) * hmul
        have h4 := Nat.le_of_mul_le_mul_left (by linarith : k * q ^ 2 ≤ k * k)
          (Nat.pos_of_ne_zero hk0)
        omega)
      (fun d hd ↦ Nat.div_div_self (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hk0)
      (fun q hq ↦ Nat.div_div_self (Nat.mem_divisors.mp (mem_filter.mp hq).1).1 hk0)
  have hcard := congrArg Finset.card hpart
  rw [card_union_of_disjoint hdisj, ← hbij] at hcard; omega

private lemma div_natAbs_eq_of_mul_eq {n : ℕ} {d q : ℤ} (hd : 0 < d) (hmul : d * q = n) :
    d.natAbs ∣ n ∧ ((n / d.natAbs : ℕ) : ℤ) = q := by
  have hd_nat : (d.natAbs : ℤ) = d := by rw [Int.natCast_natAbs, abs_of_pos hd]
  have hdvd : d.natAbs ∣ n := by rw [← Int.natCast_dvd_natCast, hd_nat]; exact ⟨q, hmul.symm⟩
  have hmul' : (d.natAbs : ℤ) * (n / d.natAbs : ℕ) = n := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  exact ⟨hdvd, mul_left_cancel₀ hd.ne' ((hd_nat ▸ hmul').trans hmul.symm)⟩

private lemma amb_case1_mem_and_inv {n : ℕ} (hn3 : n % 4 = 3)
    {f : BinaryQuadraticForm ℤ} (hf : f ∈ ambiguousReducedForms n) :
    let d := if f.b = f.a then f.a.natAbs else (2 * f.a - f.b).natAbs
    (d ∈ n.divisors ∧ d ^ 2 < n) ∧
      (let q : ℤ := (n / d : ℕ)
       (if 3 * (d : ℤ) ≤ q then (⟨d, d, (d + q) / 4⟩ : BinaryQuadraticForm ℤ)
        else ⟨(d + q) / 4, (q - d) / 2, (d + q) / 4⟩) = f) := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨hmem, hamb⟩ := mem_ambiguousReducedForms_iff.mp hf
  obtain ⟨hd, hred, -⟩ := (mem_primitiveReducedForms hn0).mp hmem
  have ha_pos := a_pos_of_mem_reducedForms (primitiveReducedForms_subset_reducedForms n hmem)
  obtain ⟨hba, hac, hsign⟩ := isReducedForm_iff.mp hred
  have hd' : f.b ^ 2 - 4 * f.a * f.c = -(n : ℤ) := by simpa [discrim_def, discrim] using hd
  have hb0_imp : f.b ≠ 0 := fun hb0 ↦ by
    have : (4 : ℤ) ∣ (n : ℤ) := ⟨f.a * f.c, by rw [hb0] at hd'; linarith⟩; omega
  dsimp only
  by_cases hba_eq : f.b = f.a
  · simp only [hba_eq, ↓reduceIte]
    obtain ⟨hdvd, hq⟩ := div_natAbs_eq_of_mul_eq ha_pos
      (by linear_combination -hd' + (f.b + f.a) * hba_eq : f.a * (4 * f.c - f.a) = n)
    refine ⟨⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, ?_⟩, ?_⟩
    · have hltZ : (f.a.natAbs : ℤ) ^ 2 < n := by rw [Int.natCast_natAbs, sq_abs]; nlinarith
      exact_mod_cast hltZ
    · rw [Int.natCast_natAbs, abs_of_pos ha_pos, hq, ite_eq_left (by omega)]
      ext <;> dsimp only <;> omega
  · simp only [hba_eq, ↓reduceIte]
    have hac_eq := (isAmbiguousBoundary_iff.mp hamb).resolve_left hb0_imp |>.resolve_left hba_eq
    have hb_nonneg := hsign (Or.inr hac_eq)
    have hb_lt := lt_of_le_of_ne ((abs_of_nonneg hb_nonneg) ▸ hba) hba_eq
    have hb_pos := lt_of_le_of_ne hb_nonneg (Ne.symm hb0_imp)
    obtain ⟨hdvd, hq⟩ := div_natAbs_eq_of_mul_eq (by omega : 0 < 2 * f.a - f.b)
      (by linear_combination -hd' + 4 * f.a * hac_eq : (2 * f.a - f.b) * (2 * f.a + f.b) = n)
    refine ⟨⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, ?_⟩, ?_⟩
    · have hltZ : ((2 * f.a - f.b).natAbs : ℤ) ^ 2 < n := by
        rw [Int.natCast_natAbs, sq_abs]; nlinarith
      exact_mod_cast hltZ
    · rw [Int.natCast_natAbs, abs_of_pos (by omega), hq, ite_eq_right (by omega)]
      ext <;> dsimp only <;> omega

private lemma card_ambiguous_case1 {n : ℕ} (hn3 : n % 4 = 3) (hsf : Squarefree n) :
    #(ambiguousReducedForms n) = #{d ∈ n.divisors | d ^ 2 < n} := by
  have hn0 : n ≠ 0 := by omega
  have hmod {d : ℕ} (hd : d ∣ n) :
      ((d : ℤ) + (n / d : ℕ)) % 4 = 0 ∧ ((n / d : ℕ) - (d : ℤ)) % 2 = 0 := by
    have hm4 : (d % 4) * ((n / d) % 4) % 4 = 3 := by
      rw [← Nat.mul_mod, Nat.mul_div_cancel' hd, hn3]
    have := Nat.mod_lt d (by decide : 0 < 4); have := Nat.mod_lt (n / d) (by decide : 0 < 4)
    interval_cases h1 : d % 4 <;> interval_cases h2 : (n / d) % 4 <;> simp_all <;> omega
  refine Finset.card_bij'
    (fun f _ ↦ if f.b = f.a then f.a.natAbs else (2 * f.a - f.b).natAbs)
    (fun d _ ↦ let q : ℤ := (n / d : ℕ)
      if 3 * (d : ℤ) ≤ q then ⟨d, d, (d + q) / 4⟩ else ⟨(d + q) / 4, (q - d) / 2, (d + q) / 4⟩)
    (fun f hf ↦ mem_filter.mpr (amb_case1_mem_and_inv hn3 hf).1) ?_
    (fun f hf ↦ (amb_case1_mem_and_inv hn3 hf).2) ?_
  · intro d hd
    obtain ⟨hdn, hlt⟩ := mem_filter.mp hd
    have hdvd := (Nat.mem_divisors.mp hdn).1
    have hd_pos := Nat.pos_of_mem_divisors hdn
    have hmul : (d : ℤ) * (n / d : ℕ) = n := by exact_mod_cast Nat.mul_div_cancel' hdvd
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr
      (Nat.coprime_of_squarefree_mul (Nat.mul_div_cancel' hdvd ▸ hsf))
    obtain ⟨hmod4, hmod2⟩ := hmod hdvd
    have hltZ : (d : ℤ) < (n / d : ℕ) := by
      have : (d : ℤ) ^ 2 < (d : ℤ) * (n / d : ℕ) := by rw [hmul]; exact_mod_cast hlt
      nlinarith
    have h4 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod4)
    have h2 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod2)
    refine mem_ambiguousReducedForms_iff.mpr ⟨(mem_primitiveReducedForms hn0).mpr ?_, ?_⟩
    · dsimp only; split_ifs with h3d
      · refine ⟨?_, ?_, isPrimitive_of_linearCombination_eq_one _ (u - v) 0 (4 * v)
            (by dsimp only; linear_combination huv + v * h4)⟩
        · simp only [discrim_def, discrim]; linear_combination -(d : ℤ) * h4 - hmul
        · simp only [isReducedForm_iff]
          exact ⟨by rw [abs_of_pos (by positivity)], by omega, fun _ ↦ by positivity⟩
      · refine ⟨?_, ?_, ?_⟩
        · simp only [discrim_def, discrim]; apply mul_left_cancel₀ (four_ne_zero (α := ℤ))
          linear_combination
            (2 * (((n / d : ℕ) - (d : ℤ)) / 2) + ((n / d : ℕ) - (d : ℤ))) * h2 -
            (4 * (((d : ℤ) + (n / d : ℕ)) / 4) + (d : ℤ) + (n / d : ℕ)) * h4 - 4 * hmul
        · simp only [isReducedForm_iff]
          exact ⟨by rw [abs_of_nonneg (by omega)]; omega, le_rfl, fun _ ↦ by omega⟩
        · refine isPrimitive_of_linearCombination_eq_one _ (2 * (u + v)) (v - u) 0 ?_
          dsimp only; apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
          linear_combination 2 * huv + (u + v) * h4 + (v - u) * h2
    · dsimp only [isAmbiguousBoundary_iff]; split_ifs <;> simp
  · intro d hd
    obtain ⟨hmod4, hmod2⟩ := hmod (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    have h4 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod4)
    have h2 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod2)
    dsimp only; split_ifs with h3d hbeq hbeq'
    · simp
    · exact absurd rfl hbeq
    · exfalso
      have hbeqZ : ((n / d : ℕ) - (d : ℤ)) / 2 = ((d : ℤ) + (n / d : ℕ)) / 4 := hbeq'; linarith
    · rw [show 2 * (((d : ℤ) + (n / d : ℕ)) / 4) - ((n / d : ℕ) - (d : ℤ)) / 2 = d by linarith]
      exact Int.natAbs_natCast d

private lemma exists_half_b_of_mem_ambiguous_four_mul {k : ℕ} (hk0 : k ≠ 0)
    {f : BinaryQuadraticForm ℤ} (hf : f ∈ ambiguousReducedForms (4 * k)) :
    ∃ β : ℤ, f.b = 2 * β ∧ f.a * f.c - β ^ 2 = k ∧ 0 < f.a ∧ IsReducedForm f ∧
      IsAmbiguousBoundary f := by
  obtain ⟨hmem, hamb⟩ := mem_ambiguousReducedForms_iff.mp hf
  obtain ⟨hd, hred, -⟩ := (mem_primitiveReducedForms (by omega)).mp hmem
  have ha_pos := a_pos_of_mem_reducedForms (primitiveReducedForms_subset_reducedForms _ hmem)
  have hd' : f.b ^ 2 - 4 * f.a * f.c = -(4 * (k : ℤ)) := by
    simpa [discrim_def, discrim] using hd
  obtain ⟨β, hβ⟩ : 2 ∣ f.b :=
    Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * f.a * f.c - 2 * k, by linarith⟩
  exact ⟨β, hβ, mul_left_cancel₀ (four_ne_zero (α := ℤ))
    (by linear_combination -hd' + (f.b + 2 * β) * hβ), ha_pos, hred, hamb⟩

private lemma card_ambiguous_case2 {k : ℕ} (hk2 : k % 4 = 2) (hsf : Squarefree k) :
    #(ambiguousReducedForms (4 * k)) = #{d ∈ k.divisors | d ^ 2 < k} := by
  have hk0 : k ≠ 0 := by omega
  have hb0_of {f : BinaryQuadraticForm ℤ} (hf : f ∈ ambiguousReducedForms (4 * k)) : f.b = 0 := by
    have hno4 : ¬ (4 : ℤ) ∣ (k : ℤ) := by omega
    obtain ⟨β, hβ, hk_eq, -, -, hamb⟩ := exists_half_b_of_mem_ambiguous_four_mul hk0 hf
    rcases isAmbiguousBoundary_iff.mp hamb with hb0 | hba_eq | hac_eq
    · exact hb0
    · exfalso
      have h1 : β * (2 * f.c - β) = (k : ℤ) := by linear_combination hk_eq + f.c * (hba_eq - hβ)
      rcases Int.emod_two_eq_zero_or_one β with hβ2 | hβ2
      · obtain ⟨m, rfl⟩ := Int.dvd_of_emod_eq_zero hβ2; exact hno4 ⟨m * (f.c - m), by linarith⟩
      · have : (β * (2 * f.c - β)) % 2 = 1 := by rw [Int.mul_emod, Int.sub_emod, hβ2]; omega
        omega
    · exfalso
      have h1 : (f.a - β) * (f.a + β) = (k : ℤ) := by linear_combination hk_eq + f.a * hac_eq
      rcases Int.emod_two_eq_zero_or_one (f.a - β) with hm | hm
      · obtain ⟨m, hm'⟩ := Int.dvd_of_emod_eq_zero hm
        obtain ⟨m', hm''⟩ : 2 ∣ f.a + β := ⟨m + β, by linarith⟩
        exact hno4 ⟨m * m', by rw [← h1, hm', hm'']; ring⟩
      · have hp : (f.a + β) % 2 = 1 := by omega
        have : ((f.a - β) * (f.a + β)) % 2 = 1 := by rw [Int.mul_emod, hm, hp]; decide
        omega
  refine Finset.card_bij' (fun f _ ↦ f.a.natAbs) (fun d _ ↦ ⟨d, 0, (k / d : ℕ)⟩) ?_ ?_ ?_
    (fun d _ ↦ Int.natAbs_natCast d)
  · intro f hf
    have hb0 := hb0_of hf
    obtain ⟨β, hβ, hk_eq, ha_pos, hred, -⟩ := exists_half_b_of_mem_ambiguous_four_mul hk0 hf
    have hac_prod : f.a * f.c = k := by rw [show β = 0 by omega] at hk_eq; simpa using hk_eq
    obtain ⟨hdvd, -⟩ := div_natAbs_eq_of_mul_eq ha_pos hac_prod
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hk0⟩, ?_⟩
    have ha_nat : (f.a.natAbs : ℤ) = f.a := by rw [Int.natCast_natAbs, abs_of_pos ha_pos]
    have hac_ne : f.a ≠ f.c := fun heq ↦ by
      have hsq : f.a.natAbs * f.a.natAbs ∣ k := by
        rw [← Int.natCast_dvd_natCast]
        exact ⟨1, by push_cast [ha_nat]; linear_combination -hac_prod - f.a * heq⟩
      have hu := Nat.isUnit_iff.mp (hsf _ hsq)
      have hk1 : (k : ℤ) = 1 := by rw [← hac_prod, ← heq, show f.a = 1 by omega]; ring
      omega
    have hltZ : (f.a.natAbs : ℤ) ^ 2 < k := by
      rw [ha_nat]; have := lt_of_le_of_ne (isReducedForm_iff.mp hred).2.1 hac_ne; nlinarith
    exact_mod_cast hltZ
  · intro d hd
    obtain ⟨hdk, hlt⟩ := mem_filter.mp hd
    have hdvd := (Nat.mem_divisors.mp hdk).1
    have hd_pos := Nat.pos_of_mem_divisors hdk
    have hmul : (d : ℤ) * (k / d : ℕ) = k := by exact_mod_cast Nat.mul_div_cancel' hdvd
    have hltZ : (d : ℤ) < (k / d : ℕ) := by
      have : (d : ℤ) ^ 2 < (d : ℤ) * (k / d : ℕ) := by rw [hmul]; exact_mod_cast hlt
      nlinarith
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr
      (Nat.coprime_of_squarefree_mul (Nat.mul_div_cancel' hdvd ▸ hsf))
    refine mem_ambiguousReducedForms_iff.mpr ⟨(mem_primitiveReducedForms (by omega)).mpr
      ⟨?_, ?_, isPrimitive_of_linearCombination_eq_one _ u 0 v (by simpa using huv)⟩,
      isAmbiguousBoundary_iff.mpr (Or.inl rfl)⟩
    · simp only [discrim_def, discrim, Nat.cast_mul, Nat.cast_ofNat]; linear_combination -4 * hmul
    · simp only [isReducedForm_iff, abs_zero]; exact ⟨by positivity, hltZ.le, fun _ ↦ le_rfl⟩
  · intro f hf
    have hb0 := hb0_of hf
    obtain ⟨β, hβ, hk_eq, ha_pos, -, -⟩ := exists_half_b_of_mem_ambiguous_four_mul hk0 hf
    have hac_prod : f.a * f.c = k := by rw [show β = 0 by omega] at hk_eq; simpa using hk_eq
    obtain ⟨-, hc_eq⟩ := div_natAbs_eq_of_mul_eq ha_pos hac_prod
    ext <;> simp [abs_of_pos ha_pos, hb0, hc_eq]

private lemma amb_case3_mem_and_inv {k : ℕ} (hk0 : k ≠ 0)
    {f : BinaryQuadraticForm ℤ} (hf : f ∈ ambiguousReducedForms (4 * k)) :
    let d := if f.b = 0 then f.a.natAbs
      else if f.b = f.a then (2 * f.c - f.a / 2).natAbs else (f.a + f.b / 2).natAbs
    d ∈ k.divisors ∧
      (let q : ℤ := (k / d : ℕ)
       (if (d : ℤ) ≤ q then (⟨d, 0, q⟩ : BinaryQuadraticForm ℤ)
        else if 3 * q ≤ d then ⟨2 * q, 2 * q, (d + q) / 2⟩
        else ⟨(d + q) / 2, d - q, (d + q) / 2⟩) = f) := by
  obtain ⟨β, hβ, hk_eq, ha_pos, hred, hamb⟩ := exists_half_b_of_mem_ambiguous_four_mul hk0 hf
  obtain ⟨hba, hac, hsign⟩ := isReducedForm_iff.mp hred
  dsimp only
  by_cases hb0 : f.b = 0
  · simp only [hb0, ↓reduceIte]
    obtain ⟨hdvd, hq⟩ := div_natAbs_eq_of_mul_eq ha_pos
      (by rw [show β = 0 by omega] at hk_eq; linarith : f.a * f.c = k)
    refine ⟨Nat.mem_divisors.mpr ⟨hdvd, hk0⟩, ?_⟩
    rw [Int.natCast_natAbs, abs_of_pos ha_pos, hq, ite_eq_left hac]; ext <;> simp [hb0]
  · simp only [hb0, ↓reduceIte]
    by_cases hba_eq : f.b = f.a
    · simp only [hba_eq, ↓reduceIte, show f.a / 2 = β by omega]
      obtain ⟨hdvd, hq⟩ := div_natAbs_eq_of_mul_eq (by omega : 0 < 2 * f.c - β)
        (by linear_combination hk_eq + f.c * (hba_eq - hβ) : (2 * f.c - β) * β = k)
      refine ⟨Nat.mem_divisors.mpr ⟨hdvd, hk0⟩, ?_⟩
      rw [Int.natCast_natAbs, abs_of_pos (by omega), hq,
        ite_eq_right (by omega), ite_eq_left (by omega)]
      ext <;> dsimp only <;> omega
    · simp only [hba_eq, ↓reduceIte, show f.b / 2 = β by omega]
      have hac_eq := (isAmbiguousBoundary_iff.mp hamb).resolve_left hb0 |>.resolve_left hba_eq
      have hb_nonneg := hsign (Or.inr hac_eq)
      have hb_lt := lt_of_le_of_ne ((abs_of_nonneg hb_nonneg) ▸ hba) hba_eq
      obtain ⟨hdvd, hq⟩ := div_natAbs_eq_of_mul_eq (by omega : 0 < f.a + β)
        (by linear_combination hk_eq + f.a * hac_eq : (f.a + β) * (f.a - β) = k)
      refine ⟨Nat.mem_divisors.mpr ⟨hdvd, hk0⟩, ?_⟩
      rw [Int.natCast_natAbs, abs_of_pos (by omega), hq,
        ite_eq_right (by omega), ite_eq_right (by omega)]
      ext <;> dsimp only <;> omega

private lemma card_ambiguous_case3 {k : ℕ} (hk1 : k % 4 = 1) (hsf : Squarefree k) :
    #(ambiguousReducedForms (4 * k)) = #k.divisors := by
  have hk0 : k ≠ 0 := by omega
  have hmod {d : ℕ} (hd : d ∣ k) :
      (((d : ℤ) + (k / d : ℕ)) / 2) % 2 = 1 ∧ ((d : ℤ) + (k / d : ℕ)) % 2 = 0 := by
    have hm4 : (d % 4) * ((k / d) % 4) % 4 = 1 := by
      rw [← Nat.mul_mod, Nat.mul_div_cancel' hd, hk1]
    have := Nat.mod_lt d (by decide : 0 < 4); have := Nat.mod_lt (k / d) (by decide : 0 < 4)
    interval_cases h1 : d % 4 <;> interval_cases h2 : (k / d) % 4 <;> simp_all <;> omega
  refine Finset.card_bij'
    (fun f _ ↦ if f.b = 0 then f.a.natAbs
      else if f.b = f.a then (2 * f.c - f.a / 2).natAbs else (f.a + f.b / 2).natAbs)
    (fun d _ ↦ let q : ℤ := (k / d : ℕ)
      if (d : ℤ) ≤ q then ⟨d, 0, q⟩
      else if 3 * q ≤ d then ⟨2 * q, 2 * q, (d + q) / 2⟩ else ⟨(d + q) / 2, d - q, (d + q) / 2⟩)
    (fun f hf ↦ (amb_case3_mem_and_inv hk0 hf).1) ?_
    (fun f hf ↦ (amb_case3_mem_and_inv hk0 hf).2) ?_
  · intro d hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hd_pos := Nat.pos_of_mem_divisors hd
    have hq_pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd) hd_pos
    have hmul : (d : ℤ) * (k / d : ℕ) = k := by exact_mod_cast Nat.mul_div_cancel' hdvd
    obtain ⟨hsum_odd, hsum_even⟩ := hmod hdvd
    have hsum2 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hsum_even)
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr
      (Nat.coprime_of_squarefree_mul (Nat.mul_div_cancel' hdvd ▸ hsf))
    have hcop_2 : IsCoprime (((d : ℤ) + (k / d : ℕ)) / 2) (2 : ℤ) :=
      ⟨1, -((((d : ℤ) + (k / d : ℕ)) / 2) / 2), by omega⟩
    refine mem_ambiguousReducedForms_iff.mpr ⟨(mem_primitiveReducedForms (by omega)).mpr ?_, ?_⟩
    · dsimp only; split_ifs with hdq h3q
      · exact ⟨by simp only [discrim_def, discrim, Nat.cast_mul, Nat.cast_ofNat]
                  linear_combination -4 * hmul,
          isReducedForm_iff.mpr ⟨by dsimp only; rw [abs_zero]; positivity, hdq, fun _ ↦ le_rfl⟩,
          isPrimitive_of_linearCombination_eq_one _ u 0 v (by simpa using huv)⟩
      · obtain ⟨x, y, hxy⟩ := hcop_2.symm.mul_left
          (⟨v - u, 2 * u, by linear_combination huv + u * hsum2⟩ :
            IsCoprime ((k / d : ℕ) : ℤ) (((d : ℤ) + (k / d : ℕ)) / 2))
        exact ⟨by simp only [discrim_def, discrim, Nat.cast_mul, Nat.cast_ofNat]
                  linear_combination -4 * (k / d : ℕ) * hsum2 - 4 * hmul,
          isReducedForm_iff.mpr ⟨by dsimp only; rw [abs_of_pos (by positivity)],
            by dsimp only; omega, fun _ ↦ by dsimp only; positivity⟩,
          isPrimitive_of_linearCombination_eq_one _ x 0 y (by simpa using hxy)⟩
      · have hm := Int.mul_ediv_cancel'
          (Int.dvd_of_emod_eq_zero (by omega : ((d : ℤ) - (k / d : ℕ)) % 2 = 0))
        obtain ⟨x, y, hxy⟩ := hcop_2.mul_right
          (⟨u + v, u - v, mul_left_cancel₀ (two_ne_zero (α := ℤ))
            (by linear_combination 2 * huv + (u + v) * hsum2 + (u - v) * hm)⟩ :
            IsCoprime (((d : ℤ) + (k / d : ℕ)) / 2) (((d : ℤ) - (k / d : ℕ)) / 2))
        exact ⟨by simp only [discrim_def, discrim, Nat.cast_mul, Nat.cast_ofNat]
                  linear_combination -(2 * (((d : ℤ) + (k / d : ℕ)) / 2) + d + (k / d : ℕ)) *
                    hsum2 - 4 * hmul,
          isReducedForm_iff.mpr ⟨by dsimp only; rw [abs_of_pos (by omega)]; omega, le_rfl,
            fun _ ↦ by dsimp only; omega⟩,
          isPrimitive_of_linearCombination_eq_one _ x y 0
            (by dsimp only; linear_combination hxy - y * hm)⟩
    · dsimp only [isAmbiguousBoundary_iff]; split_ifs <;> simp
  · intro d hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hdZ : 0 < (d : ℤ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hqZ : 0 < ((k / d : ℕ) : ℤ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd)
        (Nat.pos_of_mem_divisors hd)
    obtain ⟨-, hsum_even⟩ := hmod hdvd
    have hsum2 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hsum_even)
    have hdiff2 := Int.mul_ediv_cancel'
      (Int.dvd_of_emod_eq_zero (by omega : ((d : ℤ) - (k / d : ℕ)) % 2 = 0))
    dsimp only
    by_cases hdq : (d : ℤ) ≤ (k / d : ℕ)
    · rw [ite_eq_left hdq]; simp
    · by_cases h3q : 3 * ((k / d : ℕ) : ℤ) ≤ d
      · rw [ite_eq_right hdq, ite_eq_left h3q]
        simp only [show (2 : ℤ) * (k / d : ℕ) ≠ 0 by omega, ↓reduceIte]
        apply Int.natCast_inj.mp; rw [Int.natCast_natAbs, abs_of_pos (by omega)]; omega
      · rw [ite_eq_right hdq, ite_eq_right h3q]
        simp only [show (d : ℤ) - (k / d : ℕ) ≠ 0 by omega,
          show (d : ℤ) - (k / d : ℕ) ≠ ((d : ℤ) + (k / d : ℕ)) / 2 by omega, ↓reduceIte]
        apply Int.natCast_inj.mp; rw [Int.natCast_natAbs, abs_of_pos (by omega)]; omega

/-- Every negative fundamental discriminant `-n` (`n > 0`) has at least one prime divisor:
`1 ≤ #n.primeFactors`. -/
theorem one_le_card_primeFactors_of_isFundamentalDiscr_neg {n : ℕ} [NeZero n]
    (hfund : Int.IsFundamentalDiscr (-n)) : 1 ≤ #n.primeFactors := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hn1 : n ≠ 1 := by rintro rfl; have := hfund.emod_four_eq_zero_or_one; omega
  exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))

/-- Gauss's genus count of ambiguous reduced forms: for a negative fundamental discriminant `-n`
(`n ≠ 0`), `#(ambiguousReducedForms n) = 2 ^ (#n.primeFactors - 1)`. -/
theorem card_ambiguousReducedForms {n : ℕ} [NeZero n] (hfund : Int.IsFundamentalDiscr (-n)) :
    #(ambiguousReducedForms n) = 2 ^ (#n.primeFactors - 1) := by
  have hg := one_le_card_primeFactors_of_isFundamentalDiscr_neg hfund
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hfund with ⟨hm4, hsf⟩ | ⟨hm4, hsf, hm⟩
  · have hsfN : Squarefree n := by simpa using Int.squarefree_natAbs.mpr hsf
    have h1 := card_ambiguous_case1 (by omega) hsfN
    have h2 := two_mul_card_divisors_lt_sq hsfN (by omega)
    have h3 := card_divisors_of_squarefree hsfN
    have hpow : 2 ^ #n.primeFactors = 2 * 2 ^ (#n.primeFactors - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hg, pow_succ']
    omega
  · have h4dvd : 4 ∣ n := by omega
    set k : ℕ := n / 4
    have hnk : n = 4 * k := (Nat.mul_div_cancel' h4dvd).symm
    rw [show (-n : ℤ) / 4 = -(k : ℤ) by omega] at hsf hm
    have hsfK : Squarefree k := by simpa using Int.squarefree_natAbs.mpr hsf
    have hk0 : k ≠ 0 := hsfK.ne_zero
    have h4k_pf : n.primeFactors = insert 2 k.primeFactors := by
      rw [hnk, Nat.primeFactors_mul (by decide : 4 ≠ 0) hk0,
        show (4 : ℕ) = 2 ^ 2 from rfl, Nat.primeFactors_pow_succ,
        Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
    rcases hm with hm2 | hm3
    · have hpf : n.primeFactors = k.primeFactors :=
        h4k_pf.trans (Finset.insert_eq_of_mem
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, hk0⟩))
      rw [hnk, card_ambiguous_case2 (by omega) hsfK, ← hnk, hpf]
      have h2 := two_mul_card_divisors_lt_sq hsfK (by omega)
      have h3 := card_divisors_of_squarefree hsfK
      have hgK : 1 ≤ #k.primeFactors := hpf ▸ hg
      have hpow : 2 ^ #k.primeFactors = 2 * 2 ^ (#k.primeFactors - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hgK, pow_succ']
      omega
    · have h2notmem : 2 ∉ k.primeFactors := fun h ↦
        (by omega : ¬ 2 ∣ k) (Nat.dvd_of_mem_primeFactors h)
      rw [hnk, card_ambiguous_case3 (by omega) hsfK, card_divisors_of_squarefree hsfK, ← hnk,
        h4k_pf, Finset.card_insert_of_notMem h2notmem, Nat.add_sub_cancel]

end GenusTwoTorsion

namespace BinaryQuadraticForm

open GlobalNumberFields
private noncomputable def elementaryTwoMulEquiv {G : Type*} [CommGroup G] [Finite G]
    (hsq : ∀ g : G, g ^ 2 = 1) {r : ℕ} (hcard : Nat.card G = 2 ^ r) :
    G ≃* (Fin r → Multiplicative (ZMod 2)) := by
  have hmod : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule fun x ↦ by
    rw [← ofMul_toMul x, ← ofMul_pow, hsq, ofMul_one]
  let b := Module.Basis.ofVectorSpace (ZMod 2) (Additive G)
  have hpow : 2 ^ r = 2 ^ Module.finrank (ZMod 2) (Additive G) := by
    rw [← hcard, ← Nat.card_congr Additive.toMul, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod]
  have hfin : Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive G)) = r := by
    rw [← Module.finrank_eq_card_basis b]
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2) hpow).symm
  let eAdd : Additive G ≃+ (Fin r → ZMod 2) :=
    b.equivFun.toAddEquiv.trans
      (AddEquiv.arrowCongr (Fintype.equivFinOfCardEq hfin) (AddEquiv.refl (ZMod 2)))
  exact (AddEquiv.toMultiplicativeRight eAdd).trans (MulEquiv.piMultiplicative _)

/-- Every negative fundamental discriminant `-n` satisfies `-n ≡ 0` or `1 (mod 4)` as a `Fact`. -/
theorem isFundamentalDiscr_neg_fact {n : ℕ} (hfund : Int.IsFundamentalDiscr (-n)) :
    Fact ((-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :=
  ⟨hfund.emod_four_eq_zero_or_one⟩

/-- Gauss's genus `2`-torsion isomorphism for the form class group: for a negative fundamental
discriminant `-n`, the `2`-torsion subgroup of `PosDefProperClass n` is multiplicatively
isomorphic to `Fin (#n.primeFactors - 1) → Multiplicative (ZMod 2)`. -/
noncomputable def posDefProperClassTwoTorsionMulEquiv {n : ℕ} [NeZero n]
    (hfund : Int.IsFundamentalDiscr (-n)) :
    have : Fact ((-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) := ⟨hfund.emod_four_eq_zero_or_one⟩
    MonoidHom.ker (powMonoidHom 2 : PosDefProperClass n →* PosDefProperClass n) ≃*
      (Fin (#n.primeFactors - 1) → Multiplicative (ZMod 2)) := by
  let : Fact ((-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) := ⟨hfund.emod_four_eq_zero_or_one⟩
  refine elementaryTwoMulEquiv (fun g ↦ Subtype.ext g.property) ?_
  rw [Nat.card_congr (posDefProperClassTwoTorsionEquivAmbiguous n), Nat.card_eq_finsetCard,
    card_ambiguousReducedForms hfund]

/-- Gauss's genus `2`-torsion isomorphism for the Picard group: for a negative fundamental
discriminant `-n`, the `2`-torsion subgroup of `Pic O_{-n}` is multiplicatively isomorphic to
`Fin (#n.primeFactors - 1) → Multiplicative (ZMod 2)`. -/
noncomputable def picTwoTorsionMulEquiv {n : ℕ} [NeZero n]
    (hfund : Int.IsFundamentalDiscr (-n)) :
    MonoidHom.ker (powMonoidHom 2 :
      Pic (QuadraticOrder.numberFieldOrder (-n) hfund.emod_four_eq_zero_or_one) →*
        Pic (QuadraticOrder.numberFieldOrder (-n) hfund.emod_four_eq_zero_or_one)) ≃*
      (Fin (#n.primeFactors - 1) → Multiplicative (ZMod 2)) := by
  let hfact : Fact ((-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) := ⟨hfund.emod_four_eq_zero_or_one⟩
  have hfin : Finite (Pic (QuadraticOrder.numberFieldOrder (-n) Fact.out)) :=
    Finite.of_equiv _ (posDefProperClassEquivPic n Fact.out)
  refine elementaryTwoMulEquiv (fun g ↦ Subtype.ext g.property) ?_
  rw [Nat.card_congr (picTwoTorsionEquivAmbiguous n), Nat.card_eq_finsetCard,
    card_ambiguousReducedForms hfund]

/-! ### Concrete class group isomorphisms at `-4`, `-20`, and `-84` -/
/-- `-(4 : ℤ) ≡ 0 (mod 4)` as a `Fact` instance for `PosDefProperClass 4`. -/
scoped instance instFactModFourNegFour :
    Fact ((-(4 : ℕ) : ℤ) % 4 = 0 ∨ (-(4 : ℕ) : ℤ) % 4 = 1) :=
  ⟨Or.inl (by decide)⟩

/-- `-(20 : ℤ) ≡ 0 (mod 4)` as a `Fact` instance for `PosDefProperClass 20`. -/
scoped instance instFactModFourNegTwenty :
    Fact ((-(20 : ℕ) : ℤ) % 4 = 0 ∨ (-(20 : ℕ) : ℤ) % 4 = 1) :=
  ⟨Or.inl (by decide)⟩

/-- `-(84 : ℤ) ≡ 0 (mod 4)` as a `Fact` instance for `PosDefProperClass 84`. -/
scoped instance instFactModFourNegEightyFour :
    Fact ((-(84 : ℕ) : ℤ) % 4 = 0 ∨ (-(84 : ℕ) : ℤ) % 4 = 1) :=
  ⟨Or.inl (by decide)⟩

/-- At discriminant `-4`, `PosDefProperClass 4 ≃* Multiplicative (ZMod 1)`. -/
noncomputable def posDefProperClassFourMulEquiv :
    PosDefProperClass 4 ≃* Multiplicative (ZMod 1) := by
  have hcard : Nat.card (PosDefProperClass 4) = 1 := by
    rw [nat_card_posDefProperClass]; decide +kernel
  have hsub : Subsingleton (PosDefProperClass 4) := Finite.card_le_one_iff_subsingleton.mp hcard.le
  exact MulEquiv.mk (Equiv.mk (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)) fun _ _ ↦ (mul_one 1).symm

/-- At discriminant `-20`, `PosDefProperClass 20 ≃* Multiplicative (ZMod 2)`. -/
noncomputable def posDefProperClassTwentyMulEquiv :
    PosDefProperClass 20 ≃* Multiplicative (ZMod 2) := by
  have hcard : Nat.card (PosDefProperClass 20) = 2 ^ 1 := by
    rw [nat_card_posDefProperClass]; decide +kernel
  have hsq : ∀ q : PosDefProperClass 20, q ^ 2 = 1 := fun q ↦ by
    classical
    let hft : Fintype (PosDefProperClass 20) := Fintype.ofFinite _
    have hfc : Fintype.card (PosDefProperClass 20) = 2 := by
      rw [Fintype.card_eq_nat_card, hcard]; rfl
    simpa [hfc] using pow_card_eq_one (x := q)
  exact (elementaryTwoMulEquiv hsq hcard).trans
    (MulEquiv.funUnique (Fin 1) (Multiplicative (ZMod 2)))

/-- At discriminant `-84`, all four primitive reduced forms are ambiguous, so
`PosDefProperClass 84 ≃* (Fin 2 → Multiplicative (ZMod 2))`. -/
noncomputable def posDefProperClassEightyFourMulEquiv :
    PosDefProperClass 84 ≃* (Fin 2 → Multiplicative (ZMod 2)) := by
  have hcard_prim : #(primitiveReducedForms 84) = 4 := by decide +kernel
  have hcard : Nat.card (PosDefProperClass 84) = 2 ^ 2 := by
    rw [nat_card_posDefProperClass, hcard_prim]; rfl
  have hpf84 : #(84 : ℕ).primeFactors = 3 := by
    rw [show (84 : ℕ) = 2 ^ 2 * (3 * 7) from rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow_succ, Nat.Prime.primeFactors (by decide),
      Nat.primeFactors_mul (by decide) (by decide), Nat.Prime.primeFactors (by decide),
      Nat.Prime.primeFactors (by decide)]; decide
  have hamb_eq : ambiguousReducedForms 84 = primitiveReducedForms 84 :=
    eq_of_subset_of_card_le (ambiguousReducedForms_subset_primitiveReducedForms 84)
      (by rw [card_ambiguousReducedForms
            (by simpa using Multiquadratic.isFundamentalDiscr_neg_eighty_four), hpf84, hcard_prim]
          decide)
  have hsq : ∀ q : PosDefProperClass 84, q ^ 2 = 1 := fun q ↦ by
    obtain ⟨f, rfl⟩ := posDefProperClass_mk_primitiveReducedForms_bijective.2 q
    rw [Quotient.mk''_eq_mk, sq_posDefProperClass_mk_eq_one_iff_isAmbiguousBoundary]
    have hmem : f.val ∈ ambiguousReducedForms 84 := by rw [hamb_eq]; exact f.property
    exact (mem_ambiguousReducedForms_iff.mp hmem).2
  exact elementaryTwoMulEquiv hsq hcard

end BinaryQuadraticForm

end TauCeti
