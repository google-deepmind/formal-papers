module

public import PaperLib.Algebra.HomAlgebra.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Hom-Associative and Hom-Lie Algebras

Coordinate-free theory of Hom-associative and Hom-Lie algebras over an arbitrary commutative ring
`R`, without characteristic or finite-dimensionality restrictions, following
Hartwig--Larsson--Silvestrov, Makhlouf--Silvestrov, Yau, and Benayadi--Makhlouf.

An `R`-bilinear multiplication on an `R`-module `A` is represented as `μ : A →ₗ[R] A →ₗ[R] A`
together with a twisting endomorphism `α : Module.End R A`, avoiding `Mul` or `Bracket` typeclass
diamonds when a single module carries multiple twisted products or commutator brackets.

## Main declarations

- `HomAlgebra.IsMultiplicative`, `HomAlgebra.IsCommBilin`, `HomAlgebra.IsSkewBilin`,
  `HomAlgebra.IsBilinDerivation`, `Derivation.isBilinDerivation_mul`: multiplicative endomorphisms,
  commutative and skew-symmetric bilinear operations, and derivations of bilinear products.
- `HomAlgebra.IsHomAssoc`, `HomAlgebra.IsMultiplicativeHomAssoc`, `HomAlgebra.IsCommHomAssoc`,
  `HomAlgebra.isHomAssoc_id_iff`, `HomAlgebra.isHomAssoc_mul_id`,
  `HomAlgebra.isCommHomAssoc_mul_id`: Hom-associative algebras and untwisted ring bridges.
- `HomAlgebra.HomJacobi`, `HomAlgebra.IsHomLie`, `HomAlgebra.lieBilin`,
  `HomAlgebra.isHomLie_lieBilin_id`, `HomAlgebra.lieRingOfIsHomLieId`,
  `HomAlgebra.lieAlgebraOfIsHomLieId`, `HomAlgebra.lieRingOfIsHomLieIdOfInvertibleTwo`,
  `HomAlgebra.lieAlgebraOfIsHomLieIdOfInvertibleTwo`: Hom-Lie algebras and equivalence with
  untwisted `LieRing`/`LieAlgebra` structures.
- `HomAlgebra.commBilin`, `HomAlgebra.IsHomAssoc.isHomLie_commBilin`, `HomAlgebra.twistBilin`,
  `HomAlgebra.IsMultiplicative.isHomAssoc_twistBilin`,
  `HomAlgebra.IsMultiplicative.isHomAssoc_twistBilin_of_assoc`,
  `HomAlgebra.IsMultiplicative.isHomLie_twistBilin`,
  `HomAlgebra.IsMultiplicative.isHomLie_twistBilin_of_isHomLie_id`,
  `HomAlgebra.IsBilinDerivation.twistBilin_of_commute`: commutator Hom-Lie functor and Yau
  endomorphism twisting.
- `HomAlgebra.homLieCenter`, `HomAlgebra.homLieLowerCentralSeries`,
  `HomAlgebra.IsStepNilpotentHomLie`,
  `HomAlgebra.isStepNilpotentHomLie_two_of_derived_le_center`: Hom-Lie center, lower central
  series, and two-step nilpotency criterion.
- `HomAlgebra.IsBilinInvariant`, `HomAlgebra.IsSkewBilin.isBilinInvariant_iff`,
  `HomAlgebra.IsTwistedSelfAdjoint`, `HomAlgebra.twistBilinForm`,
  `HomAlgebra.twistBilinForm_isSymm`, `HomAlgebra.twistBilinForm_isTwistedSelfAdjoint`,
  `HomAlgebra.twistBilinForm_nondegenerate`, `HomAlgebra.IsQuadraticLie`,
  `HomAlgebra.IsQuadraticHomLie`, `HomAlgebra.IsQuadraticLie.isQuadraticHomLie_twist`: quadratic
  Lie and quadratic Hom-Lie algebras and twisted bilinear forms.
- `HomAlgebra.sepMul`, `HomAlgebra.sepTwist`, `HomAlgebra.isHomAssoc_sepMul_sepTwist`,
  `HomAlgebra.not_isHomAssoc_sepMul_id`, `HomAlgebra.isHomLie_commBilin_sepMul_sepTwist`,
  `HomAlgebra.not_homJacobi_commBilin_sepMul_id`,
  `HomAlgebra.exists_isHomAssoc_not_assoc_not_homJacobi_id`: explicit characteristic-free
  separation witness on `Fin 3 → R`.

## References

* Lamei Yuan, Hong You, *Hom-Novikov Algebras and Hom-Novikov-Poisson Algebras*, arXiv:1204.6373
  (2012) (source licensed under CC BY 3.0).
-/

public section

namespace HomAlgebra

/-! ### 1. Multiplicative Endomorphisms, Symmetry, Skew-Symmetry, and Bilinear Derivations -/

section BilinPredicates
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- An `R`-linear endomorphism `α` of `A` is multiplicative with respect to `μ` if
`α (μ x y) = μ (α x) (α y)` for all `x, y : A`. -/
@[expose]
def IsMultiplicative (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  ∀ x y : A, α (μ x y) = μ (α x) (α y)

/-- Definitional unfolding of `HomAlgebra.IsMultiplicative`. -/
theorem isMultiplicative_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsMultiplicative μ α = ∀ x y : A, α (μ x y) = μ (α x) (α y) :=
  rfl

/-- Pointwise characterization of `HomAlgebra.IsMultiplicative`. -/
@[simp, grind =]
theorem isMultiplicative_iff {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsMultiplicative μ α ↔ ∀ x y : A, α (μ x y) = μ (α x) (α y) :=
  Iff.rfl

/-- The identity linear map is multiplicative with respect to every `R`-bilinear operation. -/
theorem isMultiplicative_id (μ : A →ₗ[R] A →ₗ[R] A) : IsMultiplicative μ LinearMap.id :=
  fun _ _ ↦ rfl

/-- Composition of multiplicative endomorphisms is multiplicative. -/
theorem IsMultiplicative.comp {μ : A →ₗ[R] A →ₗ[R] A} {α β : Module.End R A}
    (hα : IsMultiplicative μ α) (hβ : IsMultiplicative μ β) :
    IsMultiplicative μ (α.comp β) :=
  fun x y ↦ by simp only [LinearMap.comp_apply, hβ x y, hα (β x) (β y)]

/-- Product of multiplicative endomorphisms in `Module.End R A` is multiplicative. -/
theorem IsMultiplicative.mul {μ : A →ₗ[R] A →ₗ[R] A} {α β : Module.End R A}
    (hα : IsMultiplicative μ α) (hβ : IsMultiplicative μ β) :
    IsMultiplicative μ (α * β) :=
  hα.comp hβ

/-- Any natural power `α ^ n` in `Module.End R A` of a multiplicative endomorphism `α` is
multiplicative. -/
theorem IsMultiplicative.pow {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (hα : IsMultiplicative μ α) (n : ℕ) : IsMultiplicative μ (α ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isMultiplicative_id μ
  | succ k ih => rw [pow_succ']; exact hα.mul ih

/-- The inverse of a multiplicative `R`-linear equivalence is multiplicative. -/
theorem IsMultiplicative.symm {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    (hα : IsMultiplicative μ α.toLinearMap) : IsMultiplicative μ α.symm.toLinearMap :=
  fun x y ↦ α.injective <| by
    simpa only [LinearEquiv.coe_toLinearMap,
      α.apply_symm_apply] using (hα (α.symm x) (α.symm y)).symm

/-- An `R`-bilinear operation `μ` on `A` is commutative if `μ x y = μ y x` for all `x, y : A`. -/
@[expose]
def IsCommBilin (μ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∀ x y : A, μ x y = μ y x

/-- Definitional unfolding of `HomAlgebra.IsCommBilin`. -/
theorem isCommBilin_def (μ : A →ₗ[R] A →ₗ[R] A) :
    IsCommBilin μ = ∀ x y : A, μ x y = μ y x := rfl

/-- Pointwise characterization of `HomAlgebra.IsCommBilin`. -/
@[simp, grind =] theorem isCommBilin_iff {μ : A →ₗ[R] A →ₗ[R] A} :
    IsCommBilin μ ↔ ∀ x y : A, μ x y = μ y x := Iff.rfl

/-- An `R`-bilinear operation `bracket` on `A` is skew-symmetric if
`bracket x y = -bracket y x` for all `x, y : A`. -/
@[expose]
def IsSkewBilin (bracket : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∀ x y : A, bracket x y = -bracket y x

/-- Definitional unfolding of `HomAlgebra.IsSkewBilin`. -/
theorem isSkewBilin_def (bracket : A →ₗ[R] A →ₗ[R] A) :
    IsSkewBilin bracket = ∀ x y : A, bracket x y = -bracket y x := rfl

/-- Pointwise characterization of `HomAlgebra.IsSkewBilin`. -/
@[simp, grind =] theorem isSkewBilin_iff {bracket : A →ₗ[R] A →ₗ[R] A} :
    IsSkewBilin bracket ↔ ∀ x y : A, bracket x y = -bracket y x := Iff.rfl

/-- Twice the diagonal of a skew-symmetric `R`-bilinear operation vanishes in every
characteristic. -/
theorem IsSkewBilin.two_nsmul_apply_self_eq_zero {bracket : A →ₗ[R] A →ₗ[R] A}
    (h : IsSkewBilin bracket) (x : A) : (2 : ℕ) • bracket x x = 0 := by
  rw [two_nsmul]
  exact add_eq_zero_iff_eq_neg.mpr (h x x)

/-- When `2` is invertible in `R`, every skew-symmetric `R`-bilinear operation is alternating
(`bracket x x = 0`). -/
theorem IsSkewBilin.apply_self_eq_zero {bracket : A →ₗ[R] A →ₗ[R] A}
    (h : IsSkewBilin bracket) (h2 : Invertible (2 : R)) (x : A) : bracket x x = 0 := by
  have htwo : (2 : R) • bracket x x = 0 := by
    rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul]
    exact h.two_nsmul_apply_self_eq_zero x
  calc
    bracket x x = ⅟(2 : R) • ((2 : R) • bracket x x) := (invOf_smul_smul (2 : R) _).symm
    _ = 0 := by rw [htwo, smul_zero]

/-- Every alternating `R`-bilinear operation (`bracket x x = 0`) is skew-symmetric in arbitrary
characteristic. -/
theorem isSkewBilin_of_apply_self_eq_zero {bracket : A →ₗ[R] A →ₗ[R] A}
    (hself : ∀ x : A, bracket x x = 0) : IsSkewBilin bracket := fun x y ↦ by
  have hxy := hself (x + y)
  simp only [map_add, LinearMap.add_apply, hself x, hself y, zero_add, add_zero] at hxy
  exact eq_neg_of_add_eq_zero_right hxy

/-- An `R`-linear endomorphism `D` of `A` is a derivation with respect to `μ` if
`D (μ x y) = μ (D x) y + μ x (D y)` for all `x, y : A`. -/
@[expose]
def IsBilinDerivation (μ : A →ₗ[R] A →ₗ[R] A) (D : Module.End R A) : Prop :=
  ∀ x y : A, D (μ x y) = μ (D x) y + μ x (D y)

/-- Definitional unfolding of `HomAlgebra.IsBilinDerivation`. -/
theorem isBilinDerivation_def (μ : A →ₗ[R] A →ₗ[R] A) (D : Module.End R A) :
    IsBilinDerivation μ D = ∀ x y : A, D (μ x y) = μ (D x) y + μ x (D y) := rfl

/-- Pointwise characterization of `HomAlgebra.IsBilinDerivation`. -/
@[simp, grind =] theorem isBilinDerivation_iff {μ : A →ₗ[R] A →ₗ[R] A} {D : Module.End R A} :
    IsBilinDerivation μ D ↔ ∀ x y : A, D (μ x y) = μ (D x) y + μ x (D y) := Iff.rfl

/-- The zero endomorphism is a derivation of every `R`-bilinear operation. -/
theorem isBilinDerivation_zero (μ : A →ₗ[R] A →ₗ[R] A) : IsBilinDerivation μ 0 :=
  fun _ _ ↦ by simp

/-- Derivations of an `R`-bilinear operation are closed under addition. -/
theorem IsBilinDerivation.add {μ : A →ₗ[R] A →ₗ[R] A} {D₁ D₂ : Module.End R A}
    (h₁ : IsBilinDerivation μ D₁) (h₂ : IsBilinDerivation μ D₂) :
    IsBilinDerivation μ (D₁ + D₂) :=
  fun x y ↦ by simp only [LinearMap.add_apply, h₁ x y, h₂ x y, map_add]; abel

/-- Derivations of an `R`-bilinear operation are closed under `R`-scalar multiplication. -/
theorem IsBilinDerivation.smul {μ : A →ₗ[R] A →ₗ[R] A} {D : Module.End R A}
    (h : IsBilinDerivation μ D) (r : R) : IsBilinDerivation μ (r • D) :=
  fun x y ↦ by simp only [LinearMap.smul_apply, h x y, map_smul, smul_add]
end BilinPredicates

section DerivationBridge

/-- Every algebra derivation `D : Derivation R B B` of a commutative `R`-algebra `B` is a
bilinear derivation of `LinearMap.mul R B`. -/
theorem _root_.Derivation.isBilinDerivation_mul {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (D : Derivation R B B) :
    IsBilinDerivation (LinearMap.mul R B) D.toLinearMap :=
  fun x y ↦ by
    change D (x * y) = D x * y + x * D y
    rw [D.leibniz x y, smul_eq_mul, smul_eq_mul]
    ring
end DerivationBridge

/-! ### 2. Hom-Associative Algebras -/

section HomAssoc
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- An `R`-bilinear multiplication `μ` with twisting map `α` is Hom-associative
(Makhlouf--Silvestrov) if `μ (α x) (μ y z) = μ (μ x y) (α z)` for all `x, y, z : A`. -/
@[expose]
def IsHomAssoc (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  ∀ x y z : A, μ (α x) (μ y z) = μ (μ x y) (α z)

/-- Definitional unfolding of `HomAlgebra.IsHomAssoc`. -/
theorem isHomAssoc_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomAssoc μ α = ∀ x y z : A, μ (α x) (μ y z) = μ (μ x y) (α z) := rfl

/-- Pointwise characterization of `HomAlgebra.IsHomAssoc`. -/
@[simp, grind =] theorem isHomAssoc_iff {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsHomAssoc μ α ↔ ∀ x y z : A, μ (α x) (μ y z) = μ (μ x y) (α z) := Iff.rfl

/-- Hom-associativity with respect to `LinearMap.id` is ordinary associativity of `μ`. -/
theorem isHomAssoc_id_iff (μ : A →ₗ[R] A →ₗ[R] A) :
    IsHomAssoc μ LinearMap.id ↔ ∀ x y z : A, μ x (μ y z) = μ (μ x y) z := Iff.rfl

/-- A Hom-associative algebra `(μ, α)` is multiplicative if `α` is also multiplicative with
respect to `μ`. -/
@[expose]
def IsMultiplicativeHomAssoc (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  IsHomAssoc μ α ∧ IsMultiplicative μ α

/-- Definitional unfolding of `HomAlgebra.IsMultiplicativeHomAssoc`. -/
theorem isMultiplicativeHomAssoc_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsMultiplicativeHomAssoc μ α = (IsHomAssoc μ α ∧ IsMultiplicative μ α) := rfl

/-- Characterization of `HomAlgebra.IsMultiplicativeHomAssoc`. -/
@[simp, grind =] theorem isMultiplicativeHomAssoc_iff {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} :
    IsMultiplicativeHomAssoc μ α ↔ IsHomAssoc μ α ∧ IsMultiplicative μ α := Iff.rfl

/-- Underlying Hom-associativity of a multiplicative Hom-associative algebra. -/
theorem IsMultiplicativeHomAssoc.isHomAssoc {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsMultiplicativeHomAssoc μ α) : IsHomAssoc μ α := h.1

/-- Underlying multiplicativity of `α` in a multiplicative Hom-associative algebra. -/
theorem IsMultiplicativeHomAssoc.isMultiplicative {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsMultiplicativeHomAssoc μ α) : IsMultiplicative μ α := h.2

/-- A Hom-associative algebra `(μ, α)` is commutative if `μ` is commutative. -/
@[expose]
def IsCommHomAssoc (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  IsHomAssoc μ α ∧ IsCommBilin μ

/-- Definitional unfolding of `HomAlgebra.IsCommHomAssoc`. -/
theorem isCommHomAssoc_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsCommHomAssoc μ α = (IsHomAssoc μ α ∧ IsCommBilin μ) := rfl

/-- Characterization of `HomAlgebra.IsCommHomAssoc`. -/
@[simp, grind =] theorem isCommHomAssoc_iff {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsCommHomAssoc μ α ↔ IsHomAssoc μ α ∧ IsCommBilin μ := Iff.rfl

/-- Underlying Hom-associativity of a commutative Hom-associative algebra. -/
theorem IsCommHomAssoc.isHomAssoc {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsCommHomAssoc μ α) : IsHomAssoc μ α := h.1

/-- Underlying commutativity of `μ` in a commutative Hom-associative algebra. -/
theorem IsCommHomAssoc.isCommBilin {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsCommHomAssoc μ α) : IsCommBilin μ := h.2
end HomAssoc

section HomAssocRingBridge

/-- Multiplication `LinearMap.mul R B` on any non-unital `R`-algebra `B` is Hom-associative with
twisting map `LinearMap.id`. -/
theorem isHomAssoc_mul_id {R B : Type*} [CommRing R] [NonUnitalRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] :
    IsHomAssoc (LinearMap.mul R B) LinearMap.id :=
  fun x y z ↦ (mul_assoc x y z).symm

/-- Multiplication `LinearMap.mul R B` on a commutative non-unital `R`-algebra `B` is
commutative. -/
theorem isCommBilin_mul {R B : Type*} [CommRing R] [NonUnitalCommRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] :
    IsCommBilin (LinearMap.mul R B) :=
  fun x y ↦ mul_comm x y

/-- Multiplication `LinearMap.mul R B` on a commutative non-unital `R`-algebra `B` forms a
commutative Hom-associative algebra with twisting map `LinearMap.id`. -/
theorem isCommHomAssoc_mul_id {R B : Type*} [CommRing R] [NonUnitalCommRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] :
    IsCommHomAssoc (LinearMap.mul R B) LinearMap.id :=
  ⟨isHomAssoc_mul_id, isCommBilin_mul⟩
end HomAssocRingBridge

/-! ### 3. Hom-Lie Algebras and Untwisted Lie Algebra Equivalence -/

section HomLie
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The Hom-Jacobi identity for an `R`-bilinear bracket `bracket` and twisting map `α`:
`bracket (bracket x y) (α z) + bracket (bracket z x) (α y) + bracket (bracket y z) (α x) = 0`. -/
@[expose]
def HomJacobi (bracket : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  ∀ x y z : A,
    bracket (bracket x y) (α z) + bracket (bracket z x) (α y) + bracket (bracket y z) (α x) = 0

/-- Definitional unfolding of `HomAlgebra.HomJacobi`. -/
theorem homJacobi_def (bracket : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    HomJacobi bracket α = ∀ x y z : A,
      bracket (bracket x y) (α z) + bracket (bracket z x) (α y) +
        bracket (bracket y z) (α x) = 0 := rfl

/-- Pointwise characterization of `HomAlgebra.HomJacobi`. -/
@[simp, grind =] theorem homJacobi_iff {bracket : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    HomJacobi bracket α ↔ ∀ x y z : A,
      bracket (bracket x y) (α z) + bracket (bracket z x) (α y) +
        bracket (bracket y z) (α x) = 0 := Iff.rfl

/-- An `R`-bilinear bracket `bracket` with twisting map `α` defines a Hom-Lie algebra
(Hartwig--Larsson--Silvestrov, Makhlouf--Silvestrov) if `bracket` is skew-symmetric and satisfies
`HomJacobi bracket α`. -/
@[expose]
def IsHomLie (bracket : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  IsSkewBilin bracket ∧ HomJacobi bracket α

/-- Definitional unfolding of `HomAlgebra.IsHomLie`. -/
theorem isHomLie_def (bracket : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomLie bracket α = (IsSkewBilin bracket ∧ HomJacobi bracket α) := rfl

/-- Characterization of `HomAlgebra.IsHomLie`. -/
@[simp, grind =] theorem isHomLie_iff {bracket : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsHomLie bracket α ↔ IsSkewBilin bracket ∧ HomJacobi bracket α := Iff.rfl

/-- Skew-symmetry of the bracket in a Hom-Lie algebra. -/
theorem IsHomLie.isSkewBilin {bracket : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomLie bracket α) : IsSkewBilin bracket := h.1

/-- Hom-Jacobi identity of the bracket in a Hom-Lie algebra. -/
theorem IsHomLie.homJacobi {bracket : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomLie bracket α) : HomJacobi bracket α := h.2

/-- Right-nested cyclic Hom-Jacobi identity in a Hom-Lie algebra. -/
theorem IsHomLie.homJacobi_right {bracket : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomLie bracket α) (x y z : A) :
    bracket (α x) (bracket y z) + bracket (α y) (bracket z x) + bracket (α z) (bracket x y) =
      0 := by
  rw [h.1 (α x) (bracket y z), h.1 (α y) (bracket z x), h.1 (α z) (bracket x y)]
  calc
    -bracket (bracket y z) (α x) + -bracket (bracket z x) (α y) + -bracket (bracket x y) (α z) =
        -(bracket (bracket x y) (α z) + bracket (bracket z x) (α y) +
          bracket (bracket y z) (α x)) := by abel
    _ = 0 := by rw [h.2 x y z, neg_zero]

/-- Left-nested `HomJacobi` derived from skew-symmetry and the right-nested cyclic Hom-Jacobi
identity. -/
theorem homJacobi_of_right {bracket : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (hskew : IsSkewBilin bracket)
    (hright : ∀ x y z : A,
      bracket (α x) (bracket y z) + bracket (α y) (bracket z x) +
        bracket (α z) (bracket x y) = 0) : HomJacobi bracket α :=
  fun x y z ↦ by
    rw [hskew (bracket x y) (α z), hskew (bracket z x) (α y), hskew (bracket y z) (α x)]
    calc
      -bracket (α z) (bracket x y) + -bracket (α y) (bracket z x) +
          -bracket (α x) (bracket y z) =
          -(bracket (α x) (bracket y z) + bracket (α y) (bracket z x) +
            bracket (α z) (bracket x y)) := by abel
      _ = 0 := by rw [hright x y z, neg_zero]

/-- Under skew-symmetry, left-nested `HomJacobi` is equivalent to the right-nested cyclic
Hom-Jacobi identity. -/
theorem IsSkewBilin.homJacobi_iff_right {bracket : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (hskew : IsSkewBilin bracket) :
    HomJacobi bracket α ↔
      ∀ x y z : A,
        bracket (α x) (bracket y z) + bracket (α y) (bracket z x) +
          bracket (α z) (bracket x y) = 0 :=
  ⟨fun hj ↦ IsHomLie.homJacobi_right ⟨hskew, hj⟩, homJacobi_of_right hskew⟩

/-- Right-nested characterization of `HomAlgebra.IsHomLie`. -/
theorem isHomLie_iff_right {bracket : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsHomLie bracket α ↔
      IsSkewBilin bracket ∧
        ∀ x y z : A,
          bracket (α x) (bracket y z) + bracket (α y) (bracket z x) +
            bracket (α z) (bracket x y) = 0 :=
  ⟨fun h ↦ ⟨h.1, h.homJacobi_right⟩,
    fun ⟨hskew, hright⟩ ↦ ⟨hskew, homJacobi_of_right hskew hright⟩⟩

/-- Untwisted Hom-Lie characterization at `LinearMap.id`. -/
theorem isHomLie_id_iff (bracket : A →ₗ[R] A →ₗ[R] A) :
    IsHomLie bracket LinearMap.id ↔
      IsSkewBilin bracket ∧
        ∀ x y z : A, bracket (bracket x y) z + bracket (bracket z x) y + bracket (bracket y z) x =
          0 := Iff.rfl

/-- An untwisted Hom-Lie bracket satisfying `bracket x x = 0` endows `A` with a `LieRing`
structure. -/
@[expose, instance_reducible]
def lieRingOfIsHomLieId {bracket : A →ₗ[R] A →ₗ[R] A} (h : IsHomLie bracket LinearMap.id)
    (hself : ∀ x : A, bracket x x = 0) : LieRing A where
  bracket x y := bracket x y
  add_lie x y z := by simp
  lie_add x y z := by simp
  lie_self x := hself x
  leibniz_lie x y z := by
    have hj := h.2 x y z
    simp only [LinearMap.id_apply] at hj
    rw [h.1 (bracket y z) x, h.1 z x, map_neg, LinearMap.neg_apply, h.1 (bracket x z) y,
      neg_neg] at hj
    symm
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg, hj])

/-- Extending `lieRingOfIsHomLieId` to a `LieAlgebra R A` structure. -/
@[expose, instance_reducible]
def lieAlgebraOfIsHomLieId {bracket : A →ₗ[R] A →ₗ[R] A} (h : IsHomLie bracket LinearMap.id)
    (hself : ∀ x : A, bracket x x = 0) :
    @LieAlgebra R A _ (lieRingOfIsHomLieId h hself) :=
  @LieAlgebra.mk R A _ (lieRingOfIsHomLieId h hself) inferInstance fun r x y ↦ by
    change bracket x (r • y) = r • bracket x y; simp

/-- When `2` is invertible in `R`, an untwisted Hom-Lie bracket automatically satisfies
`bracket x x = 0` and endows `A` with a `LieRing` structure. -/
@[expose, instance_reducible]
def lieRingOfIsHomLieIdOfInvertibleTwo (h2 : Invertible (2 : R)) {bracket : A →ₗ[R] A →ₗ[R] A}
    (h : IsHomLie bracket LinearMap.id) : LieRing A :=
  lieRingOfIsHomLieId h (h.1.apply_self_eq_zero h2)

/-- Extending `lieRingOfIsHomLieIdOfInvertibleTwo` to a `LieAlgebra R A` structure when `2` is
invertible in `R`. -/
@[expose, instance_reducible]
def lieAlgebraOfIsHomLieIdOfInvertibleTwo (h2 : Invertible (2 : R)) {bracket : A →ₗ[R] A →ₗ[R] A}
    (h : IsHomLie bracket LinearMap.id) :
    @LieAlgebra R A _ (lieRingOfIsHomLieIdOfInvertibleTwo h2 h) :=
  lieAlgebraOfIsHomLieId h (h.1.apply_self_eq_zero h2)
end HomLie

section LieBilinBridge

/-- The Lie bracket of a `LieAlgebra R L` bundled as an `R`-bilinear map `L →ₗ[R] L →ₗ[R] L`. -/
@[expose]
def lieBilin (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] : L →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R (fun x y ↦ ⁅x, y⁆) (fun x y z ↦ add_lie x y z) (fun r x y ↦ smul_lie r x y)
    (fun x y z ↦ lie_add x y z) (fun r x y ↦ lie_smul r x y)

/-- Definitional unfolding of `HomAlgebra.lieBilin`. -/
theorem lieBilin_def (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    lieBilin R L = LinearMap.mk₂ R (fun x y ↦ ⁅x, y⁆) (fun x y z ↦ add_lie x y z)
      (fun r x y ↦ smul_lie r x y) (fun x y z ↦ lie_add x y z) (fun r x y ↦ lie_smul r x y) := rfl

/-- Pointwise evaluation of `HomAlgebra.lieBilin`. -/
@[simp, grind =]
theorem lieBilin_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (x y : L) :
    lieBilin R L x y = ⁅x, y⁆ := rfl

/-- The bundled Lie bracket `lieBilin R L` is skew-symmetric. -/
theorem isSkewBilin_lieBilin {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] :
    IsSkewBilin (lieBilin R L) :=
  fun x y ↦ (lie_skew x y).symm

/-- Every `LieAlgebra R L` is a Hom-Lie algebra with bracket `lieBilin R L` and twisting map
`LinearMap.id`. -/
theorem isHomLie_lieBilin_id {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] :
    IsHomLie (lieBilin R L) LinearMap.id := by
  refine ⟨isSkewBilin_lieBilin, fun x y z ↦ ?_⟩
  simp only [lieBilin_apply, LinearMap.id_apply]
  have hleib := leibniz_lie x y z
  rw [← lie_skew x ⁅y, z⁆, ← lie_skew y ⁅x, z⁆, ← lie_skew x z, neg_lie, neg_neg] at hleib
  calc
    ⁅⁅x, y⁆, z⁆ + ⁅⁅z, x⁆, y⁆ + ⁅⁅y, z⁆, x⁆ =
        (⁅⁅x, y⁆, z⁆ + ⁅⁅z, x⁆, y⁆) - -⁅⁅y, z⁆, x⁆ := by abel
    _ = 0 := sub_eq_zero.mpr hleib.symm

/-- Round-trip identity recovering `bracket` as `lieBilin` of `lieAlgebraOfIsHomLieId`. -/
theorem lieBilin_lieAlgebraOfIsHomLieId {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {bracket : A →ₗ[R] A →ₗ[R] A} (h : IsHomLie bracket LinearMap.id)
    (hself : ∀ x : A, bracket x x = 0) :
    @lieBilin R A _ (lieRingOfIsHomLieId h hself) (lieAlgebraOfIsHomLieId h hself) = bracket :=
  rfl
end LieBilinBridge

/-! ### 4. Commutator Bracket and Yau Twisting Construction -/

section CommutatorAndTwist
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The commutator bracket `commBilin μ x y = μ x y - μ y x` associated to an `R`-bilinear
operation `μ`. -/
@[expose]
def commBilin (μ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A := μ - μ.flip

/-- Definitional unfolding of `HomAlgebra.commBilin`. -/
theorem commBilin_def (μ : A →ₗ[R] A →ₗ[R] A) : commBilin μ = μ - μ.flip := rfl

/-- Pointwise evaluation of `HomAlgebra.commBilin`. -/
@[simp, grind =] theorem commBilin_apply (μ : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    commBilin μ x y = μ x y - μ y x := rfl

/-- The commutator bracket `commBilin μ` is skew-symmetric. -/
theorem isSkewBilin_commBilin (μ : A →ₗ[R] A →ₗ[R] A) : IsSkewBilin (commBilin μ) :=
  fun x y ↦ by simp only [commBilin_apply, neg_sub]

/-- The commutator bracket `commBilin μ` vanishes on the diagonal in every characteristic. -/
@[grind =] theorem commBilin_self_eq_zero (μ : A →ₗ[R] A →ₗ[R] A) (x : A) :
    commBilin μ x x = 0 := sub_self (μ x x)

/-- The commutator bracket `commBilin μ` vanishes identically if and only if `μ` is
commutative. -/
theorem commBilin_eq_zero_iff_isCommBilin (μ : A →ₗ[R] A →ₗ[R] A) :
    commBilin μ = 0 ↔ IsCommBilin μ := by
  refine ⟨fun h x y ↦ sub_eq_zero.mp ?_, fun h ↦ by ext x y; simp [h x y]⟩
  simpa only [commBilin_apply, LinearMap.zero_apply] using congr($h x y)

/-- Any multiplicative endomorphism of `μ` is also multiplicative for `commBilin μ`. -/
theorem IsMultiplicative.commBilin {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsMultiplicative μ α) : IsMultiplicative (commBilin μ) α :=
  fun x y ↦ by simp only [commBilin_apply, map_sub, h x y, h y x]

/-- **Makhlouf--Silvestrov commutator Hom-Jacobi identity**: the commutator bracket of any
Hom-associative algebra `(μ, α)` satisfies `HomJacobi (commBilin μ) α`. -/
theorem IsHomAssoc.homJacobi_commBilin {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomAssoc μ α) : HomJacobi (commBilin μ) α :=
  fun x y z ↦ by
    simp only [commBilin_apply, map_sub, LinearMap.sub_apply]
    rw [← h x y z, ← h y x z, ← h z x y, ← h x z y, ← h y z x, ← h z y x]
    abel

/-- **Makhlouf--Silvestrov commutator theorem**: the commutator bracket `(commBilin μ, α)` of any
Hom-associative algebra `(μ, α)` is a Hom-Lie algebra. -/
theorem IsHomAssoc.isHomLie_commBilin {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomAssoc μ α) : IsHomLie (commBilin μ) α :=
  ⟨isSkewBilin_commBilin μ, h.homJacobi_commBilin⟩

/-- **Yau twisting** of an `R`-bilinear operation `μ` by an endomorphism `α`, defined by
`twistBilin μ α x y = α (μ x y)`. -/
@[expose]
def twistBilin (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.compr₂ μ α

/-- Definitional unfolding of `HomAlgebra.twistBilin`. -/
theorem twistBilin_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    twistBilin μ α = LinearMap.compr₂ μ α := rfl

/-- Pointwise evaluation `twistBilin μ α x y = α (μ x y)`. -/
@[simp, grind =] theorem twistBilin_apply (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (x y : A) :
    twistBilin μ α x y = α (μ x y) := rfl

/-- Twisting by `LinearMap.id` leaves `μ` unchanged. -/
@[simp, grind =] theorem twistBilin_id (μ : A →ₗ[R] A →ₗ[R] A) : twistBilin μ LinearMap.id = μ :=
  rfl

/-- Iterated Yau twisting composes the twisting endomorphisms:
`twistBilin (twistBilin μ α) β = twistBilin μ (β.comp α)`. -/
theorem twistBilin_twistBilin (μ : A →ₗ[R] A →ₗ[R] A) (α β : Module.End R A) :
    twistBilin (twistBilin μ α) β = twistBilin μ (β.comp α) := rfl

/-- Commutator bracket commutes with Yau twisting:
`commBilin (twistBilin μ α) = twistBilin (commBilin μ) α`. -/
theorem commBilin_twistBilin (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    commBilin (twistBilin μ α) = twistBilin (commBilin μ) α := by
  ext x y; simp only [commBilin_apply, twistBilin_apply, map_sub]

/-- Yau twisting preserves commutativity of `μ`. -/
theorem IsCommBilin.twistBilin {μ : A →ₗ[R] A →ₗ[R] A} (h : IsCommBilin μ)
    (α : Module.End R A) : IsCommBilin (twistBilin μ α) :=
  fun x y ↦ by simp only [twistBilin_apply, h x y]

/-- Yau twisting preserves skew-symmetry of `bracket`. -/
theorem IsSkewBilin.twistBilin {bracket : A →ₗ[R] A →ₗ[R] A} (h : IsSkewBilin bracket)
    (α : Module.End R A) : IsSkewBilin (twistBilin bracket α) :=
  fun x y ↦ by simp only [twistBilin_apply, h x y, map_neg]

/-- If `β` is multiplicative for `μ` and commutes with `α`, then `β` is multiplicative for
`twistBilin μ α`. -/
theorem IsMultiplicative.twistBilin_of_commute {μ : A →ₗ[R] A →ₗ[R] A} {α β : Module.End R A}
    (hβ : IsMultiplicative μ β) (hcomm : Commute α β) :
    IsMultiplicative (twistBilin μ α) β :=
  fun x y ↦ by
    have hxy : β (α (μ x y)) = α (β (μ x y)) := congr($(hcomm.symm.eq) (μ x y))
    simp only [twistBilin_apply, hxy, hβ x y]

/-- A multiplicative endomorphism `α` of `μ` remains multiplicative for `twistBilin μ α`. -/
theorem IsMultiplicative.twistBilin_self {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsMultiplicative μ α) : IsMultiplicative (twistBilin μ α) α :=
  h.twistBilin_of_commute (Commute.refl α)

/-- **Yau twisting of Hom-associative algebras**: if `α` is multiplicative for `μ` and `(μ, β)` is
Hom-associative, then `(twistBilin μ α, α.comp β)` is Hom-associative. -/
theorem IsMultiplicative.isHomAssoc_twistBilin {μ : A →ₗ[R] A →ₗ[R] A} {α β : Module.End R A}
    (hα : IsMultiplicative μ α) (hμ : IsHomAssoc μ β) :
    IsHomAssoc (twistBilin μ α) (α.comp β) :=
  fun x y z ↦ by
    simp only [twistBilin_apply, LinearMap.comp_apply, ← hα (β x) (μ y z), ← hα (μ x y) (β z),
      hμ x y z]

/-- **Yau twisting of associative algebras**: if `μ` is associative (`IsHomAssoc μ LinearMap.id`)
and `α` is multiplicative for `μ`, then `(twistBilin μ α, α)` is Hom-associative. -/
theorem IsMultiplicative.isHomAssoc_twistBilin_of_assoc {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (hα : IsMultiplicative μ α) (hμ : IsHomAssoc μ LinearMap.id) :
    IsHomAssoc (twistBilin μ α) α :=
  hα.isHomAssoc_twistBilin hμ

/-- Yau twisting of an associative algebra by a multiplicative endomorphism `α` yields a
multiplicative Hom-associative algebra `(twistBilin μ α, α)`. -/
theorem IsMultiplicative.isMultiplicativeHomAssoc_twistBilin_of_assoc {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (hα : IsMultiplicative μ α) (hμ : IsHomAssoc μ LinearMap.id) :
    IsMultiplicativeHomAssoc (twistBilin μ α) α :=
  ⟨hα.isHomAssoc_twistBilin_of_assoc hμ, hα.twistBilin_self⟩

/-- **Yau twisting of the Hom-Jacobi identity**: if `α` is multiplicative for `bracket` and
`HomJacobi bracket β` holds, then `HomJacobi (twistBilin bracket α) (α.comp β)` holds. -/
theorem IsMultiplicative.homJacobi_twistBilin {bracket : A →ₗ[R] A →ₗ[R] A}
    {α β : Module.End R A} (hα : IsMultiplicative bracket α) (hj : HomJacobi bracket β) :
    HomJacobi (twistBilin bracket α) (α.comp β) :=
  fun x y z ↦ by
    simp only [twistBilin_apply, LinearMap.comp_apply, ← hα (bracket x y) (β z),
      ← hα (bracket z x) (β y), ← hα (bracket y z) (β x), ← map_add, hj x y z, map_zero]

/-- **Yau twisting of Hom-Lie algebras**: if `α` is multiplicative for `bracket` and
`(bracket, β)` is a Hom-Lie algebra, then `(twistBilin bracket α, α.comp β)` is a Hom-Lie
algebra. -/
theorem IsMultiplicative.isHomLie_twistBilin {bracket : A →ₗ[R] A →ₗ[R] A}
    {α β : Module.End R A} (hα : IsMultiplicative bracket α) (hL : IsHomLie bracket β) :
    IsHomLie (twistBilin bracket α) (α.comp β) :=
  ⟨hL.1.twistBilin α, hα.homJacobi_twistBilin hL.2⟩

/-- **Yau twisting of untwisted Lie brackets**: if `(bracket, LinearMap.id)` is a Hom-Lie algebra
and `α` is multiplicative for `bracket`, then `(twistBilin bracket α, α)` is a Hom-Lie algebra. -/
theorem IsMultiplicative.isHomLie_twistBilin_of_isHomLie_id {bracket : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (hα : IsMultiplicative bracket α) (hL : IsHomLie bracket LinearMap.id) :
    IsHomLie (twistBilin bracket α) α :=
  hα.isHomLie_twistBilin hL

/-- If `D` is a derivation of `μ` commuting with `α`, then `D` is also a derivation of the Yau
twist `twistBilin μ α`. -/
theorem IsBilinDerivation.twistBilin_of_commute {μ : A →ₗ[R] A →ₗ[R] A} {D α : Module.End R A}
    (hD : IsBilinDerivation μ D) (hcomm : Commute D α) :
    IsBilinDerivation (twistBilin μ α) D :=
  fun x y ↦ by
    have hxy : D (α (μ x y)) = α (D (μ x y)) := congr($(hcomm.eq) (μ x y))
    simp only [twistBilin_apply, hxy, hD x y, map_add]
end CommutatorAndTwist

/-! ### 5. Center, Lower Central Series, and Nilpotency of Hom-Lie Algebras -/

section Nilpotency
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The center `{x : A | ∀ y : A, bracket x y = 0}` of a Hom-Lie bracket as an `R`-submodule of
`A`. -/
@[expose]
def homLieCenter (bracket : A →ₗ[R] A →ₗ[R] A) : Submodule R A where
  carrier := {x : A | ∀ y : A, bracket x y = 0}
  add_mem' hx hy y := by simp only [map_add, LinearMap.add_apply, hx y, hy y, add_zero]
  zero_mem' y := by simp only [map_zero, LinearMap.zero_apply]
  smul_mem' r x hx y := by simp only [map_smul, LinearMap.smul_apply, hx y, smul_zero]

/-- Definitional characterization of `HomAlgebra.homLieCenter` as `LinearMap.ker bracket`. -/
theorem homLieCenter_eq_ker (bracket : A →ₗ[R] A →ₗ[R] A) :
    homLieCenter bracket = LinearMap.ker bracket := by
  ext x; simp only [LinearMap.mem_ker, DFunLike.ext_iff, LinearMap.zero_apply]; rfl

/-- Membership characterization for `HomAlgebra.homLieCenter`. -/
@[simp, grind =] theorem mem_homLieCenter_iff {bracket : A →ₗ[R] A →ₗ[R] A} {x : A} :
    x ∈ homLieCenter bracket ↔ ∀ y : A, bracket x y = 0 := Iff.rfl

/-- Right-annihilation of elements in `homLieCenter bracket` when `bracket` is skew-symmetric. -/
theorem IsSkewBilin.apply_eq_zero_of_mem_homLieCenter_right {bracket : A →ₗ[R] A →ₗ[R] A}
    (hskew : IsSkewBilin bracket) {y : A} (hy : y ∈ homLieCenter bracket) (x : A) :
    bracket x y = 0 := by
  rw [hskew x y, mem_homLieCenter_iff.mp hy x, neg_zero]

/-- Lower central series of a Hom-Lie bracket on `A`, indexed from `0` so that
`homLieLowerCentralSeries bracket 0 = ⊤` (`G¹ = G`),
`homLieLowerCentralSeries bracket 1 = Submodule.map₂ bracket ⊤ ⊤` (`G² = [G, G]`), and
`homLieLowerCentralSeries bracket i` represents `G^{i+1}`. -/
@[expose]
def homLieLowerCentralSeries (bracket : A →ₗ[R] A →ₗ[R] A) : ℕ → Submodule R A
  | 0 => ⊤
  | n + 1 => Submodule.map₂ bracket ⊤ (homLieLowerCentralSeries bracket n)

/-- Base term `homLieLowerCentralSeries bracket 0 = ⊤` (`G¹ = G`). -/
@[simp, grind =] theorem homLieLowerCentralSeries_zero (bracket : A →ₗ[R] A →ₗ[R] A) :
    homLieLowerCentralSeries bracket 0 = ⊤ := rfl

/-- Recursive step `homLieLowerCentralSeries bracket (n + 1)` (`G^{n+2} = [G, G^{n+1}]`). -/
@[simp, grind =] theorem homLieLowerCentralSeries_succ (bracket : A →ₗ[R] A →ₗ[R] A) (n : ℕ) :
    homLieLowerCentralSeries bracket (n + 1) =
      Submodule.map₂ bracket ⊤ (homLieLowerCentralSeries bracket n) := rfl

/-- Derived submodule `homLieLowerCentralSeries bracket 1 = Submodule.map₂ bracket ⊤ ⊤`
(`G² = [G, G]`). -/
theorem homLieLowerCentralSeries_one (bracket : A →ₗ[R] A →ₗ[R] A) :
    homLieLowerCentralSeries bracket 1 = Submodule.map₂ bracket ⊤ ⊤ := rfl

/-- The Hom-Lie lower central series is antitone (`G^{n+1} ≥ G^{m+1}` for `n ≤ m`). -/
theorem homLieLowerCentralSeries_antitone (bracket : A →ₗ[R] A →ₗ[R] A) :
    Antitone (homLieLowerCentralSeries bracket) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero => exact le_top
  | succ k ih => exact Submodule.map₂_le_map₂_right ih

/-- A Hom-Lie bracket is `i`-step nilpotent (`G^{i+1} = 0`) if
`homLieLowerCentralSeries bracket i = ⊥`. -/
@[expose]
def IsStepNilpotentHomLie (bracket : A →ₗ[R] A →ₗ[R] A) (i : ℕ) : Prop :=
  homLieLowerCentralSeries bracket i = ⊥

/-- Definitional unfolding of `HomAlgebra.IsStepNilpotentHomLie`. -/
theorem isStepNilpotentHomLie_def (bracket : A →ₗ[R] A →ₗ[R] A) (i : ℕ) :
    IsStepNilpotentHomLie bracket i = (homLieLowerCentralSeries bracket i = ⊥) := rfl

/-- Characterization of `HomAlgebra.IsStepNilpotentHomLie`. -/
@[simp, grind =] theorem isStepNilpotentHomLie_iff {bracket : A →ₗ[R] A →ₗ[R] A} {i : ℕ} :
    IsStepNilpotentHomLie bracket i ↔ homLieLowerCentralSeries bracket i = ⊥ := Iff.rfl

/-- Upward monotonicity in the nilpotency step: an `i`-step nilpotent Hom-Lie bracket is `j`-step
nilpotent for every `j ≥ i`. -/
theorem IsStepNilpotentHomLie.mono {bracket : A →ₗ[R] A →ₗ[R] A} {i j : ℕ} (hij : i ≤ j)
    (h : IsStepNilpotentHomLie bracket i) : IsStepNilpotentHomLie bracket j :=
  eq_bot_mono (homLieLowerCentralSeries_antitone bracket hij) h

/-- If `bracket` is skew-symmetric and its derived submodule `[A, A]` lies in `homLieCenter`, then
`bracket` is `2`-step nilpotent (`G³ = 0`). -/
theorem isStepNilpotentHomLie_two_of_derived_le_center {bracket : A →ₗ[R] A →ₗ[R] A}
    (hskew : IsSkewBilin bracket) (hsub : Submodule.map₂ bracket ⊤ ⊤ ≤ homLieCenter bracket) :
    IsStepNilpotentHomLie bracket 2 := by
  rw [isStepNilpotentHomLie_iff, homLieLowerCentralSeries_succ, homLieLowerCentralSeries_one,
    eq_bot_iff, Submodule.map₂_le]
  intro x _ y hy
  rw [Submodule.mem_bot]
  exact hskew.apply_eq_zero_of_mem_homLieCenter_right (hsub hy) x
end Nilpotency

/-! ### 6. Quadratic Lie Algebras, Quadratic Hom-Lie Algebras, and Twisted Bilinear Forms -/

section QuadraticHomLie
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A bilinear form `B` on `A` is invariant (or associative) with respect to `μ` if
`B (μ x y) z = B x (μ y z)` for all `x, y, z : A`. -/
@[expose]
def IsBilinInvariant (μ : A →ₗ[R] A →ₗ[R] A) (B : LinearMap.BilinForm R A) : Prop :=
  ∀ x y z : A, B (μ x y) z = B x (μ y z)

/-- Definitional unfolding of `HomAlgebra.IsBilinInvariant`. -/
theorem isBilinInvariant_def (μ : A →ₗ[R] A →ₗ[R] A) (B : LinearMap.BilinForm R A) :
    IsBilinInvariant μ B = ∀ x y z : A, B (μ x y) z = B x (μ y z) := rfl

/-- Pointwise characterization of `HomAlgebra.IsBilinInvariant`. -/
@[simp, grind =] theorem isBilinInvariant_iff {μ : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} :
    IsBilinInvariant μ B ↔ ∀ x y z : A, B (μ x y) z = B x (μ y z) := Iff.rfl

/-- For a skew-symmetric operation `bracket`, invariance `B (bracket x y) z = B x (bracket y z)` is
equivalent to the skew-invariance identity `B (bracket x y) z = -B y (bracket x z)`. -/
theorem IsSkewBilin.isBilinInvariant_iff {bracket : A →ₗ[R] A →ₗ[R] A}
    (hskew : IsSkewBilin bracket) (B : LinearMap.BilinForm R A) :
    IsBilinInvariant bracket B ↔ ∀ x y z : A, B (bracket x y) z = -B y (bracket x z) := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · rw [hskew x y, LinearMap.map_neg₂, h y x z]
  · rw [hskew x y, LinearMap.map_neg₂, h y x z, neg_neg]

/-- An endomorphism `α` is self-adjoint with respect to a bilinear form `B` if
`B (α x) y = B x (α y)` for all `x, y : A`. -/
@[expose]
def IsTwistedSelfAdjoint (B : LinearMap.BilinForm R A) (α : Module.End R A) : Prop :=
  ∀ x y : A, B (α x) y = B x (α y)

/-- Definitional unfolding of `HomAlgebra.IsTwistedSelfAdjoint`. -/
theorem isTwistedSelfAdjoint_def (B : LinearMap.BilinForm R A) (α : Module.End R A) :
    IsTwistedSelfAdjoint B α = ∀ x y : A, B (α x) y = B x (α y) := rfl

/-- Pointwise characterization of `HomAlgebra.IsTwistedSelfAdjoint`. -/
@[simp, grind =] theorem isTwistedSelfAdjoint_iff {B : LinearMap.BilinForm R A}
    {α : Module.End R A} :
    IsTwistedSelfAdjoint B α ↔ ∀ x y : A, B (α x) y = B x (α y) := Iff.rfl

/-- The identity linear map is `B`-self-adjoint for every bilinear form `B`. -/
theorem isTwistedSelfAdjoint_id (B : LinearMap.BilinForm R A) :
    IsTwistedSelfAdjoint B LinearMap.id :=
  fun _ _ ↦ rfl

/-- Natural powers `α ^ n` of a `B`-self-adjoint endomorphism `α` remain `B`-self-adjoint. -/
theorem IsTwistedSelfAdjoint.pow {B : LinearMap.BilinForm R A} {α : Module.End R A}
    (hα : IsTwistedSelfAdjoint B α) (n : ℕ) : IsTwistedSelfAdjoint B (α ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isTwistedSelfAdjoint_id B
  | succ k ih =>
    intro x y
    calc
      B ((α ^ (k + 1)) x) y = B (α ((α ^ k) x)) y := by rw [pow_succ', mul_apply_eq_comp]
      _ = B ((α ^ k) x) (α y) := hα _ y
      _ = B x ((α ^ k) (α y)) := ih x (α y)
      _ = B x ((α ^ (k + 1)) y) := by rw [pow_succ, mul_apply_eq_comp]

/-- The inverse of a `B`-self-adjoint `R`-linear equivalence is `B`-self-adjoint. -/
theorem IsTwistedSelfAdjoint.symm {B : LinearMap.BilinForm R A} {α : A ≃ₗ[R] A}
    (hα : IsTwistedSelfAdjoint B α.toLinearMap) : IsTwistedSelfAdjoint B α.symm.toLinearMap :=
  fun x y ↦ by
    simpa only [LinearEquiv.coe_toLinearMap,
      α.apply_symm_apply] using (hα (α.symm x) (α.symm y)).symm

/-- Left-twisted bilinear form `twistBilinForm B α x y = B (α x) y`. -/
@[expose]
def twistBilinForm (B : LinearMap.BilinForm R A) (α : Module.End R A) : LinearMap.BilinForm R A :=
  B.compLeft α

/-- Definitional unfolding of `HomAlgebra.twistBilinForm`. -/
theorem twistBilinForm_def (B : LinearMap.BilinForm R A) (α : Module.End R A) :
    twistBilinForm B α = B.compLeft α := rfl

/-- Pointwise evaluation `twistBilinForm B α x y = B (α x) y`. -/
@[simp, grind =]
theorem twistBilinForm_apply (B : LinearMap.BilinForm R A) (α : Module.End R A) (x y : A) :
    twistBilinForm B α x y = B (α x) y := rfl

/-- Twisting a bilinear form by `LinearMap.id` leaves it unchanged. -/
@[simp, grind =]
theorem twistBilinForm_id (B : LinearMap.BilinForm R A) :
    twistBilinForm B LinearMap.id = B := rfl

/-- Iterated left twisting of a bilinear form:
`twistBilinForm (twistBilinForm B α) β = twistBilinForm B (α.comp β)`. -/
theorem twistBilinForm_twistBilinForm (B : LinearMap.BilinForm R A) (α β : Module.End R A) :
    twistBilinForm (twistBilinForm B α) β = twistBilinForm B (α.comp β) := rfl

/-- If `B` is symmetric and `α` is `B`-self-adjoint, then `twistBilinForm B α` is symmetric. -/
theorem twistBilinForm_isSymm {B : LinearMap.BilinForm R A} {α : Module.End R A}
    (hB : B.IsSymm) (hα : IsTwistedSelfAdjoint B α) : (twistBilinForm B α).IsSymm :=
  ⟨fun x y ↦ (hα x y).trans (hB.eq x (α y))⟩

/-- For a symmetric bilinear form `B`, `twistBilinForm B α` is symmetric if and only if `α` is
`B`-self-adjoint. -/
theorem twistBilinForm_isSymm_iff {B : LinearMap.BilinForm R A} {α : Module.End R A}
    (hB : B.IsSymm) : (twistBilinForm B α).IsSymm ↔ IsTwistedSelfAdjoint B α :=
  ⟨fun h x y ↦ (h.eq x y).trans (hB.eq (α y) x), twistBilinForm_isSymm hB⟩

/-- If `α` is `B`-self-adjoint, then `α` remains self-adjoint with respect to
`twistBilinForm B α`. -/
theorem twistBilinForm_isTwistedSelfAdjoint {B : LinearMap.BilinForm R A} {α : Module.End R A}
    (hα : IsTwistedSelfAdjoint B α) : IsTwistedSelfAdjoint (twistBilinForm B α) α :=
  fun x y ↦ hα (α x) y

/-- If `B` is nondegenerate and `α : A →ₗ[R] A` is bijective, then `twistBilinForm B α` is
nondegenerate (without finite-dimensionality assumptions). -/
theorem twistBilinForm_nondegenerate_of_bijective {B : LinearMap.BilinForm R A}
    (hB : B.Nondegenerate) {α : Module.End R A} (hα : Function.Bijective α) :
    (twistBilinForm B α).Nondegenerate := by
  refine ⟨fun x hx ↦ hα.1 <| (hB.1 (α x) hx).trans (map_zero α).symm, fun y hy ↦ hB.2 y fun x ↦ ?_⟩
  obtain ⟨x₀, rfl⟩ := hα.2 x
  exact hy x₀

/-- Twisting a nondegenerate bilinear form `B` by a linear equivalence `α : A ≃ₗ[R] A` yields a
nondegenerate bilinear form `twistBilinForm B α.toLinearMap` over any commutative ring `R` and any
`R`-module `A`. -/
theorem twistBilinForm_nondegenerate {B : LinearMap.BilinForm R A} (hB : B.Nondegenerate)
    (α : A ≃ₗ[R] A) : (twistBilinForm B α.toLinearMap).Nondegenerate :=
  twistBilinForm_nondegenerate_of_bijective hB α.bijective

/-- A pair `(bracket, B)` is a quadratic Lie algebra structure on `A` if `bracket` is an
alternating untwisted Lie bracket and `B` is a symmetric nondegenerate `bracket`-invariant
bilinear form. -/
@[expose]
def IsQuadraticLie (bracket : A →ₗ[R] A →ₗ[R] A) (B : LinearMap.BilinForm R A) : Prop :=
  IsHomLie bracket LinearMap.id ∧ (∀ x : A, bracket x x = 0) ∧ B.IsSymm ∧ B.Nondegenerate ∧
    IsBilinInvariant bracket B

/-- Definitional unfolding of `HomAlgebra.IsQuadraticLie`. -/
theorem isQuadraticLie_def (bracket : A →ₗ[R] A →ₗ[R] A) (B : LinearMap.BilinForm R A) :
    IsQuadraticLie bracket B =
      (IsHomLie bracket LinearMap.id ∧ (∀ x : A, bracket x x = 0) ∧ B.IsSymm ∧ B.Nondegenerate ∧
        IsBilinInvariant bracket B) := rfl

/-- Characterization of `HomAlgebra.IsQuadraticLie`. -/
@[simp, grind =]
theorem isQuadraticLie_iff {bracket : A →ₗ[R] A →ₗ[R] A} {B : LinearMap.BilinForm R A} :
    IsQuadraticLie bracket B ↔
      IsHomLie bracket LinearMap.id ∧ (∀ x : A, bracket x x = 0) ∧ B.IsSymm ∧ B.Nondegenerate ∧
        IsBilinInvariant bracket B := Iff.rfl

/-- A triple `(bracket, α, B)` is a quadratic Hom-Lie algebra structure on `A`
(Benayadi--Makhlouf) if `(bracket, α)` is a Hom-Lie algebra and `B` is a symmetric nondegenerate
`bracket`-invariant bilinear form for which `α` is `B`-self-adjoint. -/
@[expose]
def IsQuadraticHomLie (bracket : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (B : LinearMap.BilinForm R A) : Prop :=
  IsHomLie bracket α ∧ B.IsSymm ∧ B.Nondegenerate ∧ IsBilinInvariant bracket B ∧
    IsTwistedSelfAdjoint B α

/-- Definitional unfolding of `HomAlgebra.IsQuadraticHomLie`. -/
theorem isQuadraticHomLie_def (bracket : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (B : LinearMap.BilinForm R A) :
    IsQuadraticHomLie bracket α B =
      (IsHomLie bracket α ∧ B.IsSymm ∧ B.Nondegenerate ∧ IsBilinInvariant bracket B ∧
        IsTwistedSelfAdjoint B α) := rfl

/-- Characterization of `HomAlgebra.IsQuadraticHomLie`. -/
@[simp, grind =]
theorem isQuadraticHomLie_iff {bracket : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {B : LinearMap.BilinForm R A} :
    IsQuadraticHomLie bracket α B ↔
      IsHomLie bracket α ∧ B.IsSymm ∧ B.Nondegenerate ∧ IsBilinInvariant bracket B ∧
        IsTwistedSelfAdjoint B α := Iff.rfl

/-- Every quadratic Lie algebra `(bracket, B)` is a quadratic Hom-Lie algebra with twisting map
`LinearMap.id`. -/
theorem IsQuadraticLie.isQuadraticHomLie_id {bracket : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticLie bracket B) :
    IsQuadraticHomLie bracket LinearMap.id B :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, isTwistedSelfAdjoint_id B⟩

/-- **Benayadi--Makhlouf twisting of quadratic Lie algebras**: twisting a quadratic Lie algebra
`(bracket, B)` by a `B`-self-adjoint Lie automorphism `α : A ≃ₗ[R] A` produces a quadratic Hom-Lie
algebra `(twistBilin bracket α.toLinearMap, α.toLinearMap, twistBilinForm B α.toLinearMap)`. -/
theorem IsQuadraticLie.isQuadraticHomLie_twist {bracket : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticLie bracket B) {α : A ≃ₗ[R] A}
    (hmult : IsMultiplicative bracket α.toLinearMap)
    (hadj : IsTwistedSelfAdjoint B α.toLinearMap) :
    IsQuadraticHomLie (twistBilin bracket α.toLinearMap) α.toLinearMap
      (twistBilinForm B α.toLinearMap) := by
  refine ⟨hmult.isHomLie_twistBilin_of_isHomLie_id h.1, twistBilinForm_isSymm h.2.2.1 hadj,
    twistBilinForm_nondegenerate h.2.2.2.1 α, fun x y z ↦ ?_,
    twistBilinForm_isTwistedSelfAdjoint hadj⟩
  simp only [twistBilinForm_apply, twistBilin_apply]
  rw [hadj (α.toLinearMap (bracket x y)) z, hmult x y, h.2.2.2.2 (α.toLinearMap x) _ _,
    ← hmult y z]
end QuadraticHomLie

/-! ### 7. Characteristic-Free Separation Witness on `Fin 3 → R` -/

section SeparationWitness
variable {R : Type*} [CommRing R]

private def sepBasis (j : Fin 3) : Fin 3 → R := fun i ↦ if i = j then 1 else 0

/-- Explicit `R`-bilinear multiplication on `Fin 3 → R` defined on standard basis coordinates by
`e₀ * e₁ = e₁` and `e₁ * e₂ = e₂` (all other basis products zero). -/
@[expose]
def sepMul : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R
    (fun x y i ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => x 0 * y 1 | ⟨2, _⟩ => x 1 * y 2)
    (fun _ _ _ ↦ by ext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ => simp [add_mul])
    (fun _ _ _ ↦ by ext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ => simp [mul_assoc])
    (fun _ _ _ ↦ by ext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ => simp [mul_add])
    (fun _ _ _ ↦ by ext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ => simp [mul_left_comm])

/-- Definitional unfolding of `HomAlgebra.sepMul`. -/
theorem sepMul_def :
    (sepMul (R := R) : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R)) =
      LinearMap.mk₂ R
        (fun x y i ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => x 0 * y 1 | ⟨2, _⟩ => x 1 * y 2)
        (fun _ _ _ ↦ by ext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ => simp [add_mul])
        (fun _ _ _ ↦ by ext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ => simp [mul_assoc])
        (fun _ _ _ ↦ by ext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ => simp [mul_add])
        (fun _ _ _ ↦ by
          ext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ => simp [mul_left_comm]) := rfl

/-- Evaluation of `HomAlgebra.sepMul` at coordinate `0`. -/
@[simp, grind =] theorem sepMul_apply_zero (x y : Fin 3 → R) : sepMul x y 0 = 0 := rfl

/-- Evaluation of `HomAlgebra.sepMul` at coordinate `1`. -/
@[simp, grind =] theorem sepMul_apply_one (x y : Fin 3 → R) : sepMul x y 1 = x 0 * y 1 := rfl

/-- Evaluation of `HomAlgebra.sepMul` at coordinate `2`. -/
@[simp, grind =] theorem sepMul_apply_two (x y : Fin 3 → R) : sepMul x y 2 = x 1 * y 2 := rfl

/-- Explicit twisting `R`-linear endomorphism on `Fin 3 → R` sending `(x₀, x₁, x₂)` to
`(0, x₀, x₂)`. -/
@[expose]
def sepTwist : Module.End R (Fin 3 → R) where
  toFun x i := match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => x 0 | ⟨2, _⟩ => x 2
  map_add' _ _ := by ext ⟨i, hi⟩; match i, hi with | 0, _ => simp | 1, _ | 2, _ => rfl
  map_smul' _ _ := by ext ⟨i, hi⟩; match i, hi with | 0, _ => simp | 1, _ | 2, _ => rfl

/-- Definitional unfolding of `HomAlgebra.sepTwist`. -/
theorem sepTwist_def :
    (sepTwist (R := R) : Module.End R (Fin 3 → R)) =
      { toFun := fun x i ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => x 0 | ⟨2, _⟩ => x 2
        map_add' := fun _ _ ↦ by ext ⟨i, hi⟩; match i, hi with | 0, _ => simp | 1, _ | 2, _ => rfl
        map_smul' := fun _ _ ↦ by
          ext ⟨i, hi⟩; match i, hi with | 0, _ => simp | 1, _ | 2, _ => rfl } := rfl

/-- Evaluation of `HomAlgebra.sepTwist` at coordinate `0`. -/
@[simp, grind =] theorem sepTwist_apply_zero (x : Fin 3 → R) : sepTwist x 0 = 0 := rfl

/-- Evaluation of `HomAlgebra.sepTwist` at coordinate `1`. -/
@[simp, grind =] theorem sepTwist_apply_one (x : Fin 3 → R) : sepTwist x 1 = x 0 := rfl

/-- Evaluation of `HomAlgebra.sepTwist` at coordinate `2`. -/
@[simp, grind =] theorem sepTwist_apply_two (x : Fin 3 → R) : sepTwist x 2 = x 2 := rfl

/-- `(sepMul, sepTwist)` is a Hom-associative algebra on `Fin 3 → R` over every commutative ring
`R`. -/
theorem isHomAssoc_sepMul_sepTwist : IsHomAssoc (sepMul (R := R)) (sepTwist (R := R)) := by
  intro x y z
  ext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => change 0 * (y 0 * z 1) = 0 * z 0; ring
  | 2, _ => change x 0 * (y 1 * z 2) = x 0 * y 1 * z 2; ring

/-- Over any nontrivial commutative ring `R`, `sepMul` is not associative
(`¬ IsHomAssoc sepMul LinearMap.id`). -/
theorem not_isHomAssoc_sepMul_id [Nontrivial R] :
    ¬ IsHomAssoc (sepMul (R := R)) LinearMap.id := by
  intro hassoc
  have h2 := congr($(hassoc (sepBasis 0) (sepBasis 1) (sepBasis 2)) 2)
  simp only [LinearMap.id_apply, sepMul_apply_two, sepMul_apply_one, sepBasis] at h2
  norm_num at h2

/-- `(commBilin sepMul, sepTwist)` is a Hom-Lie algebra on `Fin 3 → R` over every commutative ring
`R`. -/
theorem isHomLie_commBilin_sepMul_sepTwist :
    IsHomLie (commBilin (sepMul (R := R))) (sepTwist (R := R)) :=
  isHomAssoc_sepMul_sepTwist.isHomLie_commBilin

/-- Over any nontrivial commutative ring `R` (including characteristic `2`), `commBilin sepMul`
violates the untwisted Jacobi identity `HomJacobi (commBilin sepMul) LinearMap.id`. -/
theorem not_homJacobi_commBilin_sepMul_id [Nontrivial R] :
    ¬ HomJacobi (commBilin (sepMul (R := R))) LinearMap.id := by
  intro hjac
  have h2 := congr($(hjac (sepBasis 0) (sepBasis 1) (sepBasis 2)) 2)
  simp only [Pi.add_apply, Pi.zero_apply, LinearMap.id_apply, commBilin_apply, Pi.sub_apply,
    sepMul_apply_two, sepMul_apply_one, sepBasis] at h2
  norm_num at h2

/-- Over any nontrivial commutative ring `R`, `commBilin sepMul` is not an untwisted Lie bracket
(`¬ IsHomLie (commBilin sepMul) LinearMap.id`). -/
theorem not_isHomLie_commBilin_sepMul_id [Nontrivial R] :
    ¬ IsHomLie (commBilin (sepMul (R := R))) LinearMap.id :=
  fun h ↦ not_homJacobi_commBilin_sepMul_id h.2

/-- Over every nontrivial commutative ring `R`, `Fin 3 → R` carries an explicit Hom-associative
algebra `(μ, α)` that is not associative, whose commutator bracket is a Hom-Lie algebra with
twisting map `α`, and whose commutator bracket fails the untwisted Jacobi identity. -/
theorem exists_isHomAssoc_not_assoc_not_homJacobi_id [Nontrivial R] :
    ∃ (μ : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R)) (α : Module.End R (Fin 3 → R)),
      IsHomAssoc μ α ∧ ¬ IsHomAssoc μ LinearMap.id ∧ IsHomLie (commBilin μ) α ∧
        ¬ HomJacobi (commBilin μ) LinearMap.id :=
  ⟨sepMul, sepTwist, isHomAssoc_sepMul_sepTwist, not_isHomAssoc_sepMul_id,
    isHomLie_commBilin_sepMul_sepTwist, not_homJacobi_commBilin_sepMul_id⟩
end SeparationWitness
end HomAlgebra
