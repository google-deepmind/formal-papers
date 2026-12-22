module

public import PaperLib.Algebra.NonAssociative.Alternative
public import TauCeti.Algebra.Lie.Derivation.Basic

import PaperLib.Algebra.NonAssociative.Jordan.Basic

/-!
# Structurable Algebras, Allison Triple Operators, and Hermitian Constructions

Over a commutative ring `R`, a unital nonassociative `R`-algebra `A` with `R`-linear involution
`star` is *structurable* (B. N. Allison) if $V_{x, y}(z) = (x \bar{y}) z + (z \bar{y}) x -
(z \bar{x}) y$ and $T_x = V_{x, 1}$ obey $[T_z, V_{x, y}] = V_{T_z(x), y} - V_{x, T_{\bar{z}}(y)}$
in $\mathrm{End}_R(A)$. We develop scalar-linear involutions (`IsLinearStar`, `hermitianSubmodule`,
`skewSubmodule`), Allison's operators and skew/derivation calculus (`starDerivationLieAlgebra`),
structurability of associative algebras and equivalence with `IsCommJordan` when $2, 3 \in R^\times$
(with negative witness `NonJordanCommAlg R`), and Allison's Hermitian algebras
`HermitianStructurable h` together with concrete separation models `SplitHermitianAlgebra R` and
`ZornMatrix R`.

## Main declarations

- `IsLinearStar`, `star_smul`, `hermitianSubmodule`, `skewSubmodule`, `tripleOp`, `leftOp`,
  `IsStructurable`, `isStructurable_iff`
- `leftOp_one`, `tripleOp_one_left`, `tripleOp_one_left_one`, `leftOp_apply_of_skew`,
  `tripleOp_one_left_of_skew`, `lie_leftOp_of_skew`, `leftOp_add_tripleOp_of_skew`
- `starDerivationLieAlgebra`, `lie_derivation_tripleOp`, `lie_derivation_leftOp`
- `lie_tripleOp_tripleOp`, `instIsStructurableOfRing`, `isCommJordan_of_isStructurable`,
  `isStructurable_of_isCommJordan`, `isStructurable_iff_isCommJordan`, `NonJordanCommAlg`
- `HermitianForm`, `HermitianStructurable`, `HermitianStructurable.tripleOp_apply`,
  `HermitianStructurable.associator_eq`, `SplitQuad`, `splitHermitianForm`,
  `SplitHermitianAlgebra`, `ZornMatrix`
-/

public section

namespace PaperLib.StructurableAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Scalar-linear involutions, hermitian/skew submodules, and Allison operators -/

/-- Typeclass asserting `star (r • x) = r • star x` without requiring a `Star R` instance on `R`. -/
class IsLinearStar (R A : Type*) [SMul R A] [Star A] : Prop where
  /-- Scalar multiplication by `R` commutes with `star`. -/
  star_smul (r : R) (x : A) : star (r • x) = r • star x

/-- Characterization of `IsLinearStar R A` by scalar linearity of `star`. -/
theorem isLinearStar_iff (R A : Type*) [SMul R A] [Star A] :
    IsLinearStar R A ↔ ∀ (r : R) (x : A), star (r • x) = r • star x :=
  ⟨fun h ↦ h.star_smul, fun h ↦ ⟨h⟩⟩

/-- In a type with `IsLinearStar R A`, `star` commutes with scalar multiplication by `R`. -/
@[simp, grind =] theorem star_smul {R A : Type*} [SMul R A] [Star A] [IsLinearStar R A]
    (r : R) (x : A) : star (r • x) = r • star x := IsLinearStar.star_smul r x

namespace IsLinearStar

/-- Every `StarModule` over a scalar type equipped with `TrivialStar` satisfies `IsLinearStar`. -/
instance (priority := 100) of_starModule {R A : Type*}
    [SMul R A] [Star R] [TrivialStar R] [Star A] [StarModule R A] : IsLinearStar R A where
  star_smul r x := by rw [StarModule.star_smul, star_trivial]

/-- Any carrier equipped with `TrivialStar` satisfies `IsLinearStar` for every scalar action. -/
instance (priority := 100) of_trivialStar {R A : Type*}
    [SMul R A] [Star A] [TrivialStar A] : IsLinearStar R A where
  star_smul r x := by rw [star_trivial, star_trivial]

end IsLinearStar

/-- The `R`-submodule $\mathcal{H}(A, \bar{\phantom{x}}) = \{x \in A : \bar{x} = x\}$ of hermitian
elements under an `R`-linear involution. -/
def hermitianSubmodule (R A : Type*) [Semiring R] [AddCommGroup A] [StarAddMonoid A]
    [Module R A] [IsLinearStar R A] : Submodule R A where
  __ := (selfAdjoint A).toAddSubmonoid
  smul_mem' r x hx := by change star (r • x) = r • x; rw [star_smul, selfAdjoint.mem_iff.mp hx]

/-- Set-level definition of `hermitianSubmodule`. -/
theorem hermitianSubmodule_def (R A : Type*) [Semiring R] [AddCommGroup A] [StarAddMonoid A]
    [Module R A] [IsLinearStar R A] :
    (hermitianSubmodule R A : Set A) = {x : A | star x = x} := by rfl

/-- Membership characterization for `hermitianSubmodule R A`. -/
@[simp, grind =] theorem mem_hermitianSubmodule_iff {R A : Type*} [Semiring R]
    [AddCommGroup A] [StarAddMonoid A] [Module R A] [IsLinearStar R A] {x : A} :
    x ∈ hermitianSubmodule R A ↔ star x = x := Iff.rfl

/-- The `R`-submodule $\mathcal{S}(A, \bar{\phantom{x}}) = \{s \in A : \bar{s} = -s\}$ of
skew-hermitian elements under an `R`-linear involution. -/
def skewSubmodule (R A : Type*) [Semiring R] [AddCommGroup A] [StarAddMonoid A]
    [Module R A] [IsLinearStar R A] : Submodule R A where
  __ := (skewAdjoint A).toAddSubmonoid
  smul_mem' r s hs := by
    change star (r • s) = -(r • s); rw [star_smul, skewAdjoint.mem_iff.mp hs, smul_neg]

/-- Set-level definition of `skewSubmodule`. -/
theorem skewSubmodule_def (R A : Type*) [Semiring R] [AddCommGroup A] [StarAddMonoid A]
    [Module R A] [IsLinearStar R A] : (skewSubmodule R A : Set A) = {s : A | star s = -s} := by rfl

/-- Membership characterization for `skewSubmodule R A`. -/
@[simp, grind =] theorem mem_skewSubmodule_iff {R A : Type*} [Semiring R]
    [AddCommGroup A] [StarAddMonoid A] [Module R A] [IsLinearStar R A] {s : A} :
    s ∈ skewSubmodule R A ↔ star s = -s := Iff.rfl

section AllisonOperators
variable (R : Type*) {A : Type*}
/-- Allison's triple operator $V_{x, y}(z) = (x \bar{y}) z + (z \bar{y}) x - (z \bar{x}) y$ in
$\mathrm{End}_R(A)$. -/
def tripleOp [Semiring R] [NonUnitalNonAssocRing A] [Star A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (x y : A) : Module.End R A :=
  LinearMap.mulLeft R (x * star y) + LinearMap.mulRight R x * LinearMap.mulRight R (star y) -
    LinearMap.mulRight R y * LinearMap.mulRight R (star x)

/-- Operator decomposition of `tripleOp` via `LinearMap.mulLeft` and `LinearMap.mulRight`. -/
theorem tripleOp_def [Semiring R] [NonUnitalNonAssocRing A] [Star A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (x y : A) :
    tripleOp R x y = LinearMap.mulLeft R (x * star y) +
      LinearMap.mulRight R x * LinearMap.mulRight R (star y) -
      LinearMap.mulRight R y * LinearMap.mulRight R (star x) := by rfl

/-- Pointwise evaluation formula $V_{x, y}(z) = (x \bar{y}) z + (z \bar{y}) x - (z \bar{x}) y$ for
`tripleOp`. -/
@[simp, grind =] theorem tripleOp_apply [Semiring R] [NonUnitalNonAssocRing A] [Star A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (x y z : A) :
    tripleOp R x y z = (x * star y) * z + (z * star y) * x - (z * star x) * y := by rfl

section TripleOpAdd
variable [Semiring R] [NonUnitalNonAssocRing A] [StarAddMonoid A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Allison's triple operator vanishes when its first argument is `0`. -/
@[simp] theorem tripleOp_zero_left (y : A) : tripleOp R (0 : A) y = 0 := by ext z; simp

/-- Allison's triple operator vanishes when its second argument is `0`. -/
@[simp] theorem tripleOp_zero_right (x : A) : tripleOp R x (0 : A) = 0 := by ext z; simp

/-- Negation compatibility of `tripleOp` in its first argument. -/
@[simp] theorem tripleOp_neg_left (x y : A) : tripleOp R (-x) y = -tripleOp R x y := by
  ext z; simp only [tripleOp_apply, LinearMap.neg_apply, star_neg, neg_mul, mul_neg]; abel

/-- Negation compatibility of `tripleOp` in its second argument. -/
@[simp] theorem tripleOp_neg_right (x y : A) : tripleOp R x (-y) = -tripleOp R x y := by
  ext z; simp only [tripleOp_apply, LinearMap.neg_apply, star_neg, neg_mul, mul_neg]; abel

/-- Additivity of `tripleOp` in its first argument. -/
theorem tripleOp_add_left (x₁ x₂ y : A) :
    tripleOp R (x₁ + x₂) y = tripleOp R x₁ y + tripleOp R x₂ y := by
  ext z; simp only [tripleOp_apply, LinearMap.add_apply, star_add, add_mul, mul_add]; abel

/-- Additivity of `tripleOp` in its second argument. -/
theorem tripleOp_add_right (x y₁ y₂ : A) :
    tripleOp R x (y₁ + y₂) = tripleOp R x y₁ + tripleOp R x y₂ := by
  ext z; simp only [tripleOp_apply, LinearMap.add_apply, star_add, add_mul, mul_add]; abel

/-- Subtraction compatibility of `tripleOp` in its first argument. -/
theorem tripleOp_sub_left (x₁ x₂ y : A) :
    tripleOp R (x₁ - x₂) y = tripleOp R x₁ y - tripleOp R x₂ y := by
  rw [sub_eq_add_neg, tripleOp_add_left, tripleOp_neg_left, ← sub_eq_add_neg]

/-- Subtraction compatibility of `tripleOp` in its second argument. -/
theorem tripleOp_sub_right (x y₁ y₂ : A) :
    tripleOp R x (y₁ - y₂) = tripleOp R x y₁ - tripleOp R x y₂ := by
  rw [sub_eq_add_neg, tripleOp_add_right, tripleOp_neg_right, ← sub_eq_add_neg]

end TripleOpAdd

section TripleOpSMul
variable [CommSemiring R] [NonUnitalNonAssocRing A] [Star A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [IsLinearStar R A]

/-- `R`-linearity of `tripleOp` in its first argument. -/
theorem tripleOp_smul_left (r : R) (x y : A) : tripleOp R (r • x) y = r • tripleOp R x y := by
  ext z; simp only [tripleOp_apply, LinearMap.smul_apply, star_smul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub]

/-- `R`-linearity of `tripleOp` in its second argument. -/
theorem tripleOp_smul_right (r : R) (x y : A) : tripleOp R x (r • y) = r • tripleOp R x y := by
  ext z; simp only [tripleOp_apply, LinearMap.smul_apply, star_smul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub]

end TripleOpSMul

/-- Allison's left multiplication-like operator $T_x \coloneqq V_{x, 1} \in \mathrm{End}_R(A)$. -/
def leftOp [Semiring R] [NonAssocRing A] [Star A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (x : A) : Module.End R A := tripleOp R x 1

/-- Definition of `leftOp` as `tripleOp R x 1`. -/
theorem leftOp_def [Semiring R] [NonAssocRing A] [Star A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (x : A) : leftOp R x = tripleOp R x 1 := by rfl

/-- Pointwise evaluation formula $T_x(z) = x z + z (x - \bar{x})$ for `leftOp`. -/
@[simp, grind =] theorem leftOp_apply [Semiring R] [NonAssocRing A] [StarRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (x z : A) :
    leftOp R x z = x * z + z * (x - star x) := by
  rw [leftOp_def, tripleOp_apply, star_one, mul_one, mul_one, mul_one, mul_sub, add_sub_assoc]

section LeftOpBasic
variable [Semiring R] [NonAssocRing A] [StarRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Allison's operator $T_0$ vanishes. -/
@[simp] theorem leftOp_zero : leftOp R (0 : A) = 0 := by rw [leftOp_def, tripleOp_zero_left]

/-- Negation compatibility of `leftOp`: $T_{-x} = -T_x$. -/
@[simp] theorem leftOp_neg (x : A) : leftOp R (-x) = -leftOp R x := by
  rw [leftOp_def, leftOp_def, tripleOp_neg_left]

/-- Allison's operator $T_1$ is the identity endomorphism. -/
@[simp] theorem leftOp_one_eq_one : leftOp R (1 : A) = 1 := by ext z; simp

/-- Additivity of `leftOp`. -/
theorem leftOp_add (x y : A) : leftOp R (x + y) = leftOp R x + leftOp R y := by
  rw [leftOp_def, leftOp_def, leftOp_def, tripleOp_add_left]

/-- Subtraction compatibility of `leftOp`. -/
theorem leftOp_sub (x y : A) : leftOp R (x - y) = leftOp R x - leftOp R y := by
  rw [leftOp_def, leftOp_def, leftOp_def, tripleOp_sub_left]

/-- In any unital algebra with involution, $V_{1, x} = T_{\bar{x}}$. -/
theorem tripleOp_one_left (x : A) : tripleOp R 1 x = leftOp R (star x) := by
  ext z; rw [tripleOp_apply, leftOp_apply, one_mul, mul_one, star_one, mul_one, star_star,
    mul_sub, add_sub_assoc]

end LeftOpBasic

/-- `R`-linearity of `leftOp`. -/
theorem leftOp_smul [CommSemiring R] [NonAssocRing A] [Star A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] [IsLinearStar R A] (r : R) (x : A) :
    leftOp R (r • x) = r • leftOp R x := by rw [leftOp_def, leftOp_def, tripleOp_smul_left]

/-- A unital nonassociative `R`-algebra `A` with involution `star` is *structurable* over `R` if
`star` is `R`-linear and $[T_z, V_{x, y}] = V_{T_z(x), y} - V_{x, T_{\bar{z}}(y)}$. -/
class IsStructurable (R A : Type*) [CommRing R] [NonAssocRing A] [StarRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] : Prop extends IsLinearStar R A where
  /-- Allison's defining operator commutator identity for structurable algebras. -/
  lie_leftOp_tripleOp (x y z : A) : ⁅leftOp R z, tripleOp R x y⁆ =
      tripleOp R (leftOp R z x) y - tripleOp R x (leftOp R (star z) y)

/-- Characterization of `IsStructurable R A` when `star` is already `R`-linear. -/
theorem isStructurable_iff (R A : Type*) [CommRing R] [NonAssocRing A] [StarRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] [IsLinearStar R A] :
    IsStructurable R A ↔ ∀ x y z : A, ⁅leftOp R z, tripleOp R x y⁆ =
        tripleOp R (leftOp R z x) y - tripleOp R x (leftOp R (star z) y) :=
  ⟨fun h ↦ h.lie_leftOp_tripleOp, fun h ↦ { lie_leftOp_tripleOp := h }⟩

end AllisonOperators

/-! ### 2. Skew-hermitian and derivation calculus -/

section SkewCalculus
variable (R : Type*) {A : Type*} [CommRing R] [NonAssocRing A] [StarRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Evaluation of $T_x$ at `1`: $T_x(1) = 2 x - \bar{x}$. -/
theorem leftOp_one (x : A) : leftOp R x 1 = (2 : R) • x - star x := by
  rw [leftOp_apply, mul_one, one_mul, two_smul]; abel

/-- Evaluation of $V_{1, x}$ at `1`: $V_{1, x}(1) = 2 \bar{x} - x$. -/
theorem tripleOp_one_left_one (x : A) : tripleOp R 1 x 1 = (2 : R) • star x - x := by
  rw [tripleOp_apply, one_mul, mul_one, star_one, one_mul, one_mul, two_smul]

/-- For skew-hermitian $s$ ($\bar{s} = -s$), $T_s(z) = s z + 2 z s$. -/
theorem leftOp_apply_of_skew {s : A} (hs : star s = -s) (z : A) :
    leftOp R s z = s * z + (2 : R) • (z * s) := by
  rw [leftOp_apply, hs, sub_neg_eq_add, mul_add, two_smul]

/-- For skew-hermitian $s$ ($\bar{s} = -s$), $V_{1, s} = -T_s$. -/
theorem tripleOp_one_left_of_skew {s : A} (hs : star s = -s) :
    tripleOp R 1 s = -leftOp R s := by rw [tripleOp_one_left, hs, leftOp_neg]

/-- In a structurable `R`-algebra, skew-hermitian $s$ ($\bar{s} = -s$) satisfies $[T_s, T_x] =
T_{T_s(x)} + 3 V_{x, s}$. -/
theorem lie_leftOp_of_skew [IsStructurable R A] {s : A} (hs : star s = -s) (x : A) :
    ⁅leftOp R s, leftOp R x⁆ = leftOp R (leftOp R s x) + (3 : R) • tripleOp R x s := by
  have h := IsStructurable.lie_leftOp_tripleOp (R := R) x 1 s
  rw [← leftOp_def, ← leftOp_def, hs, leftOp_neg, LinearMap.neg_apply, leftOp_one, hs] at h
  have h3 : -((2 : R) • s - -s) = -((3 : R) • s) := by module
  rwa [h3, tripleOp_neg_right, tripleOp_smul_right, sub_neg_eq_add] at h

/-- In a structurable `R`-algebra with `3` invertible, skew-hermitian $r, s$ satisfy $T_{r s + s
r} + V_{r, s} + V_{s, r} = 0$. -/
theorem leftOp_add_tripleOp_of_skew [IsStructurable R A] [Invertible (3 : R)] {r s : A}
    (hr : star r = -r) (hs : star s = -s) :
    leftOp R (r * s + s * r) + tripleOp R r s + tripleOp R s r = 0 := by
  have h₁ := lie_leftOp_of_skew R hs r; have h₂ := lie_leftOp_of_skew R hr s
  have hsum : leftOp R s r + leftOp R r s = (3 : R) • (r * s + s * r) := by
    rw [leftOp_apply_of_skew R hs r, leftOp_apply_of_skew R hr s]; module
  have hlie : ⁅leftOp R s, leftOp R r⁆ + ⁅leftOp R r, leftOp R s⁆ = 0 := by
    rw [Ring.lie_def, Ring.lie_def]; abel
  have h3 : (3 : R) • (leftOp R (r * s + s * r) + tripleOp R r s + tripleOp R s r) = 0 := by
    rw [smul_add, smul_add, ← leftOp_smul, ← hsum, leftOp_add]
    have rearr : leftOp R (leftOp R s r) + leftOp R (leftOp R r s) + (3 : R) • tripleOp R r s +
        (3 : R) • tripleOp R s r = (leftOp R (leftOp R s r) + (3 : R) • tripleOp R r s) +
          (leftOp R (leftOp R r s) + (3 : R) • tripleOp R s r) := by abel
    rw [rearr, ← h₁, ← h₂, hlie]
  simpa only [smul_smul, invOf_mul_self, one_smul, smul_zero] using congrArg (⅟(3 : R) • ·) h3

end SkewCalculus

/-- The Lie subalgebra $\mathrm{Der}_R(A, \bar{\phantom{x}}) \subseteq \mathrm{End}_R(A)$ of
`R`-derivations of `A` commuting with `star`. -/
def starDerivationLieAlgebra (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [StarAddMonoid A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [IsLinearStar R A] : LieSubalgebra R (Module.End R A) where
  carrier := {D | D ∈ TauCeti.derivationLieAlgebra R A ∧ ∀ u : A, D (star u) = star (D u)}
  add_mem' hD hE := ⟨(TauCeti.derivationLieAlgebra R A).add_mem hD.1 hE.1, fun u ↦ by
    simp only [LinearMap.add_apply, hD.2 u, hE.2 u, star_add]⟩
  zero_mem' := ⟨(TauCeti.derivationLieAlgebra R A).zero_mem, fun u ↦ by simp⟩
  smul_mem' r _ hD := ⟨(TauCeti.derivationLieAlgebra R A).smul_mem r hD.1, fun u ↦ by
    simp only [LinearMap.smul_apply, hD.2 u, star_smul]⟩
  lie_mem' hD hE := ⟨(TauCeti.derivationLieAlgebra R A).lie_mem hD.1 hE.1, fun u ↦ by
    simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, hD.2, hE.2, star_sub]⟩

/-- Carrier definition of `starDerivationLieAlgebra`. -/
theorem starDerivationLieAlgebra_def (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [StarAddMonoid A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [IsLinearStar R A] :
    (starDerivationLieAlgebra R A : Set (Module.End R A)) =
      {D | D ∈ TauCeti.derivationLieAlgebra R A ∧ ∀ u : A, D (star u) = star (D u)} := by rfl

/-- Membership characterization for `starDerivationLieAlgebra R A`. -/
@[grind =] theorem mem_starDerivationLieAlgebra_iff {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A]
    [StarAddMonoid A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [IsLinearStar R A]
    {D : Module.End R A} : D ∈ starDerivationLieAlgebra R A ↔
      D ∈ TauCeti.derivationLieAlgebra R A ∧ ∀ u : A, D (star u) = star (D u) := Iff.rfl

/-- Every `star`-commuting derivation of a unital algebra `A` vanishes at `1`. -/
@[simp] theorem starDerivationLieAlgebra.apply_one_eq_zero {R A : Type*} [CommRing R]
    [NonAssocRing A]
    [StarAddMonoid A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [IsLinearStar R A]
    (D : starDerivationLieAlgebra R A) : (D : Module.End R A) 1 = 0 :=
  TauCeti.derivationLieAlgebra.apply_one_eq_zero ⟨(D : Module.End R A), D.property.1⟩

/-- Every `R`-derivation `D` commuting with `star` satisfies $[D, V_{x, y}] = V_{D(x), y} + V_{x,
D(y)}$ in $\mathrm{End}_R(A)$. -/
theorem lie_derivation_tripleOp {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Star A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (D : TauCeti.derivationLieAlgebra R A)
    (hD : ∀ u : A, (D : Module.End R A) (star u) = star ((D : Module.End R A) u)) (x y : A) :
    ⁅(D : Module.End R A), tripleOp R x y⁆ =
      tripleOp R ((D : Module.End R A) x) y + tripleOp R x ((D : Module.End R A) y) := by
  ext z; simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.add_apply,
    _root_.mul_apply_eq_comp, tripleOp_apply, map_sub, map_add,
    TauCeti.derivationLieAlgebra.leibniz, hD, add_mul]; abel

/-- Every `R`-derivation `D` of a unital algebra `A` commuting with `star` satisfies $D(1) = 0$
and $[D, T_x] = T_{D(x)}$. -/
theorem lie_derivation_leftOp {R A : Type*} [CommRing R] [NonAssocRing A] [StarRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (D : TauCeti.derivationLieAlgebra R A)
    (hD : ∀ u : A, (D : Module.End R A) (star u) = star ((D : Module.End R A) u)) (x : A) :
    ⁅(D : Module.End R A), leftOp R x⁆ = leftOp R ((D : Module.End R A) x) := by
  rw [leftOp_def, leftOp_def, lie_derivation_tripleOp D hD x 1,
    TauCeti.derivationLieAlgebra.apply_one_eq_zero D, tripleOp_zero_right, add_zero]

/-! ### 3. Associative algebras with involution and equivalence with Jordan algebras -/

/-- **Strong triple identity** in any associative `R`-algebra with involution: $[V_{u, v}, V_{x,
y}] = V_{V_{u, v}(x), y} - V_{x, V_{v, u}(y)}$. -/
theorem lie_tripleOp_tripleOp (R : Type*) {A : Type*} [Semiring R] [NonUnitalRing A] [StarRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (u v x y : A) :
    ⁅tripleOp R u v, tripleOp R x y⁆ =
      tripleOp R (tripleOp R u v x) y - tripleOp R x (tripleOp R v u y) := by
  ext w; simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, tripleOp_apply,
    star_add, star_sub, star_mul, star_star, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]; abel

/-- Every unital associative `R`-algebra equipped with an `R`-linear involution is structurable. -/
instance (priority := 100) instIsStructurableOfRing (R A : Type*) [CommRing R] [Ring A]
    [StarRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [IsLinearStar R A] :
    IsStructurable R A where
  lie_leftOp_tripleOp x y z := by
    simpa only [← leftOp_def R z, tripleOp_one_left] using lie_tripleOp_tripleOp R z 1 x y

section JordanEquivalence
variable (R : Type*) {J : Type*} [CommRing R] [NonAssocCommRing J] [StarRing J] [TrivialStar J]
  [Module R J] [SMulCommClass R J J] [IsScalarTower R J J]

/-- On a unital commutative algebra with trivial `star`, $T_z = L_z$. -/
theorem leftOp_eq_mulLeft (z : J) : leftOp R z = LinearMap.mulLeft R z := by ext w; simp

/-- On a unital commutative algebra with trivial `star`, $V_{x, y} = L_{x \circ y} + [L_x, L_y]$. -/
theorem tripleOp_eq_mulLeft_add_lie (x y : J) : tripleOp R x y =
      LinearMap.mulLeft R (x * y) + ⁅LinearMap.mulLeft R x, LinearMap.mulLeft R y⁆ := by
  ext z; simp only [tripleOp_apply, star_trivial, LinearMap.add_apply, Ring.lie_def,
    LinearMap.sub_apply, _root_.mul_apply_eq_comp, LinearMap.mulLeft_apply]
  rw [mul_comm z y, mul_comm (y * z) x, mul_comm z x, mul_comm (x * z) y]; abel

/-- When `3` is invertible in `R`, every structurable unital commutative `R`-algebra equipped with
the identity involution is a commutative Jordan algebra. -/
theorem isCommJordan_of_isStructurable [Invertible (3 : R)] [IsStructurable R J] :
    IsCommJordan J where
  lmul_comm_rmul_rmul x y := by
    have h := sub_eq_zero.mpr (IsStructurable.lie_leftOp_tripleOp (R := R) x x x)
    rw [star_trivial, leftOp_eq_mulLeft, tripleOp_eq_mulLeft_add_lie,
      tripleOp_eq_mulLeft_add_lie, tripleOp_eq_mulLeft_add_lie, LinearMap.mulLeft_apply,
      mul_comm (x * x) x] at h
    have hself : ⁅(LinearMap.mulLeft R x : Module.End R J), LinearMap.mulLeft R x⁆ = 0 := by
      rw [Ring.lie_def, sub_self]
    have hskew : ⁅(LinearMap.mulLeft R (x * x) : Module.End R J), LinearMap.mulLeft R x⁆ =
        -⁅LinearMap.mulLeft R x, LinearMap.mulLeft R (x * x)⁆ := by simp only [Ring.lie_def]; abel
    rw [hself, add_zero, hskew] at h
    have h3 : (3 : R) •
        ⁅(LinearMap.mulLeft R x : Module.End R J), LinearMap.mulLeft R (x * x)⁆ = 0 := by
      rw [← h]; module
    have h0 : ⁅(LinearMap.mulLeft R x : Module.End R J), LinearMap.mulLeft R (x * x)⁆ = 0 := by
      simpa only [smul_smul, invOf_mul_self, one_smul, smul_zero] using congrArg (⅟(3 : R) • ·) h3
    have hy := DFunLike.congr_fun h0 y
    simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
      LinearMap.mulLeft_apply, LinearMap.zero_apply, sub_eq_zero] at hy
    rw [mul_comm (x * y) (x * x), ← hy, mul_comm y (x * x)]

/-- When `2` is invertible in `R`, every unital commutative Jordan `R`-algebra equipped with the
identity involution is structurable. -/
theorem isStructurable_of_isCommJordan [Invertible (2 : R)] [IsCommJordan J] :
    IsStructurable R J where
  lie_leftOp_tripleOp x y z := by
    rw [star_trivial, leftOp_eq_mulLeft, tripleOp_eq_mulLeft_add_lie,
      tripleOp_eq_mulLeft_add_lie, tripleOp_eq_mulLeft_add_lie, LinearMap.mulLeft_apply,
      LinearMap.mulLeft_apply]
    have hcyc := CommJordan.lie_mulLeft_add_cyclic R x y z
    have hinner := CommJordan.lie_lie_mulLeft R x y z
    have h₁ : ⁅(LinearMap.mulLeft R z : Module.End R J), LinearMap.mulLeft R (x * y)⁆ =
        ⁅LinearMap.mulLeft R (z * x), LinearMap.mulLeft R y⁆ -
          ⁅LinearMap.mulLeft R x, LinearMap.mulLeft R (z * y)⁆ := by
      rw [mul_comm y z] at hcyc
      rw [← add_zero (_ - _), ← hcyc]
      simp only [Ring.lie_def]; abel
    have h₂ : ⁅(LinearMap.mulLeft R z : Module.End R J),
        ⁅LinearMap.mulLeft R x, LinearMap.mulLeft R y⁆⁆ =
          LinearMap.mulLeft R (z * x * y) - LinearMap.mulLeft R (x * (z * y)) := by
      ext u; have hu := DFunLike.congr_fun hinner u
      simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
        LinearMap.mulLeft_apply] at hu ⊢
      rw [sub_mul, mul_comm x z, mul_comm y (z * x), mul_comm y z] at hu
      rw [← add_zero (z * x * y * u - x * (z * y) * u), ← sub_eq_zero.mpr hu.symm]; abel
    have hlie : ⁅(LinearMap.mulLeft R z : Module.End R J),
        LinearMap.mulLeft R (x * y) + ⁅LinearMap.mulLeft R x, LinearMap.mulLeft R y⁆⁆ =
          ⁅LinearMap.mulLeft R z, LinearMap.mulLeft R (x * y)⁆ +
            ⁅LinearMap.mulLeft R z, ⁅LinearMap.mulLeft R x, LinearMap.mulLeft R y⁆⁆ := by
      simp only [Ring.lie_def, mul_add, add_mul]; abel
    rw [hlie, h₁, h₂]; abel

/-- **Jordan equivalence**: when $2, 3 \in R^\times$, a unital commutative `R`-algebra equipped
with the trivial involution is structurable if and only if it is a commutative Jordan algebra. -/
theorem isStructurable_iff_isCommJordan [Invertible (2 : R)] [Invertible (3 : R)] :
    IsStructurable R J ↔ IsCommJordan J :=
  ⟨fun _ ↦ isCommJordan_of_isStructurable R, fun _ ↦ isStructurable_of_isCommJordan R⟩

end JordanEquivalence
/-- Three-dimensional unital commutative `R`-algebra $R \cdot 1 \oplus R e_1 \oplus R e_2$ with
$e_1^2 = e_2$, $e_1 e_2 = e_1$, and $e_2^2 = 0$, witnessing `¬ IsCommJordan` and `¬ IsStructurable
R`. -/
@[ext] structure NonJordanCommAlg (R : Type*) where
  /-- Underlying coordinate triple `(c₀, c₁, c₂) : R × R × R`. -/
  val : R × R × R

namespace NonJordanCommAlg
section Coords
variable {R : Type*}
/-- Componentwise zero element on `NonJordanCommAlg R`. -/
instance instZero [Zero R] : Zero (NonJordanCommAlg R) := ⟨⟨0⟩⟩

/-- Multiplicative identity `(1, 0, 0)` on `NonJordanCommAlg R`. -/
instance instOne [Zero R] [One R] : One (NonJordanCommAlg R) := ⟨⟨(1, 0, 0)⟩⟩

/-- Componentwise addition on `NonJordanCommAlg R`. -/
instance instAdd [Add R] : Add (NonJordanCommAlg R) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Componentwise negation on `NonJordanCommAlg R`. -/
instance instNeg [Neg R] : Neg (NonJordanCommAlg R) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Componentwise subtraction on `NonJordanCommAlg R`. -/
instance instSub [Sub R] : Sub (NonJordanCommAlg R) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Componentwise scalar multiplication on `NonJordanCommAlg R`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (NonJordanCommAlg R) := ⟨fun s x ↦ ⟨s • x.val⟩⟩

/-- Underlying coordinate triple of `0 : NonJordanCommAlg R`. -/
@[simp, grind =] theorem val_zero [Zero R] : (0 : NonJordanCommAlg R).val = 0 := by rfl

/-- Underlying coordinate triple of `1 : NonJordanCommAlg R`. -/
@[simp, grind =] theorem val_one [Zero R] [One R] : (1 : NonJordanCommAlg R).val = (1, 0, 0) := by
  rfl

/-- Underlying coordinate triple of a sum in `NonJordanCommAlg R`. -/
@[simp, grind =] theorem val_add [Add R] (x y : NonJordanCommAlg R) :
    (x + y).val = x.val + y.val := by rfl

/-- Underlying coordinate triple of a scalar multiple in `NonJordanCommAlg R`. -/
@[simp, grind =] theorem val_smul {S : Type*} [SMul S R] (s : S) (x : NonJordanCommAlg R) :
    (s • x).val = s • x.val := by rfl
end Coords
variable {R : Type*} [CommRing R]
/-- Multiplication on `NonJordanCommAlg R` with $e_1^2 = e_2$, $e_1 e_2 = e_1$, and $e_2^2 = 0$. -/
instance instMul : Mul (NonJordanCommAlg R) :=
  ⟨fun x y ↦ ⟨(x.val.1 * y.val.1,
    x.val.1 * y.val.2.1 + x.val.2.1 * y.val.1 + x.val.2.1 * y.val.2.2 + x.val.2.2 * y.val.2.1,
    x.val.1 * y.val.2.2 + x.val.2.2 * y.val.1 + x.val.2.1 * y.val.2.1)⟩⟩

/-- Underlying coordinate triple of a product in `NonJordanCommAlg R`. -/
@[simp, grind =] theorem val_mul (x y : NonJordanCommAlg R) : (x * y).val = (x.val.1 * y.val.1,
      x.val.1 * y.val.2.1 + x.val.2.1 * y.val.1 + x.val.2.1 * y.val.2.2 + x.val.2.2 * y.val.2.1,
      x.val.1 * y.val.2.2 + x.val.2.2 * y.val.1 + x.val.2.1 * y.val.2.1) := by rfl

/-- Componentwise additive group structure on `NonJordanCommAlg R`. -/
instance instAddCommGroup : AddCommGroup (NonJordanCommAlg R) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ NonJordanCommAlg.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Commutative nonassociative ring structure on `NonJordanCommAlg R`. -/
instance instNonAssocCommRing : NonAssocCommRing (NonJordanCommAlg R) where
  left_distrib _ _ _ := by ext <;> simp only [val_mul, val_add, Prod.fst_add, Prod.snd_add] <;> ring
  right_distrib _ _ _ := by
    ext <;> simp only [val_mul, val_add, Prod.fst_add, Prod.snd_add] <;> ring
  zero_mul _ := by ext <;> simp only [val_mul, val_zero, Prod.fst_zero, Prod.snd_zero] <;> ring
  mul_zero _ := by ext <;> simp only [val_mul, val_zero, Prod.fst_zero, Prod.snd_zero] <;> ring
  one_mul _ := by ext <;> simp only [val_mul, val_one] <;> ring
  mul_one _ := by ext <;> simp only [val_mul, val_one] <;> ring
  mul_comm _ _ := by ext <;> simp only [val_mul] <;> ring

/-- Trivial involution on `NonJordanCommAlg R`. -/
instance instStarRing : StarRing (NonJordanCommAlg R) where
  star x := x; star_involutive _ := rfl; star_mul := mul_comm; star_add _ _ := rfl

/-- `NonJordanCommAlg R` carries the identity involution. -/
instance instTrivialStar : TrivialStar (NonJordanCommAlg R) := ⟨fun _ ↦ rfl⟩

/-- Componentwise `R`-module structure on `NonJordanCommAlg R`. -/
instance instModule : Module R (NonJordanCommAlg R) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ NonJordanCommAlg.ext)
    (fun _ _ ↦ rfl)

/-- Scalar multiplication commutes with multiplication in `NonJordanCommAlg R`. -/
instance instSMulCommClass : SMulCommClass R (NonJordanCommAlg R) (NonJordanCommAlg R) where
  smul_comm _ _ _ := by
    ext <;> simp only [smul_eq_mul, val_smul, val_mul, Prod.smul_fst, Prod.smul_snd] <;> ring

/-- Scalar multiplication forms a scalar tower on `NonJordanCommAlg R`. -/
instance instIsScalarTower : IsScalarTower R (NonJordanCommAlg R) (NonJordanCommAlg R) where
  smul_assoc _ _ _ := by
    ext <;> simp only [smul_eq_mul, val_smul, val_mul, Prod.smul_fst, Prod.smul_snd] <;> ring

/-- `NonJordanCommAlg R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (NonJordanCommAlg R) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg (fun x ↦ x.val.1) h)⟩⟩

/-- Over any nontrivial commutative ring `R`, `NonJordanCommAlg R` is not commutative Jordan. -/
theorem not_isCommJordan [Nontrivial R] : ¬ IsCommJordan (NonJordanCommAlg R) := by
  intro hJ; let e₁ : NonJordanCommAlg R := ⟨(0, 1, 0)⟩
  have h := congrArg (fun z ↦ z.val.2.2) (hJ.lmul_comm_rmul_rmul e₁ e₁)
  simp only [val_mul, e₁] at h; norm_num at h

/-- Over any nontrivial commutative ring `R` with `3` invertible, `NonJordanCommAlg R` is not
structurable over `R`. -/
theorem not_isStructurable [Nontrivial R] [Invertible (3 : R)] :
    ¬ IsStructurable R (NonJordanCommAlg R) :=
  fun _ ↦ not_isCommJordan (isCommJordan_of_isStructurable (J := NonJordanCommAlg R) R)

end NonJordanCommAlg

/-! ### 4. Allison's Hermitian structurable algebras $A(E, W, h)$ and matrix witnesses -/

/-- An `E`-hermitian form $h : W \times W \to E$ on an `E`-module `W` over a commutative ring `E`
with involution `star`, linear in the first variable and conjugate-symmetric. -/
@[ext] structure HermitianForm (E W : Type*) [CommRing E] [StarRing E] [AddCommGroup W]
    [Module E W] where
  /-- Underlying two-variable map $W \times W \to E$. -/
  toFun : W → W → E
  /-- Additivity in the first slot. -/
  add_left' (u₁ u₂ v : W) : toFun (u₁ + u₂) v = toFun u₁ v + toFun u₂ v
  /-- `E`-linearity in the first slot: $h(e u, v) = e \, h(u, v)$. -/
  smul_left' (e : E) (u v : W) : toFun (e • u) v = e * toFun u v
  /-- Hermitian symmetry: $\overline{h(u, v)} = h(v, u)$. -/
  conj_symm' (u v : W) : star (toFun u v) = toFun v u

namespace HermitianForm
variable {E W : Type*} [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
/-- Function coercion of a `HermitianForm`. -/
instance instCoeFun : CoeFun (HermitianForm E W) (fun _ ↦ W → W → E) := ⟨toFun⟩

/-- Additivity of a `HermitianForm` in its first argument. -/
@[simp, grind =] theorem add_left (h : HermitianForm E W) (u₁ u₂ v : W) :
    h (u₁ + u₂) v = h u₁ v + h u₂ v := h.add_left' u₁ u₂ v

/-- `E`-linearity of a `HermitianForm` in its first argument. -/
@[simp, grind =] theorem smul_left (h : HermitianForm E W) (e : E) (u v : W) :
    h (e • u) v = e * h u v := h.smul_left' e u v

/-- Conjugate symmetry $\overline{h(u, v)} = h(v, u)$ of a `HermitianForm`. -/
@[simp, grind =] theorem conj_symm (h : HermitianForm E W) (u v : W) : star (h u v) = h v u :=
  h.conj_symm' u v

/-- Additivity of a `HermitianForm` in its second argument. -/
@[simp, grind =] theorem add_right (h : HermitianForm E W) (u v₁ v₂ : W) :
    h u (v₁ + v₂) = h u v₁ + h u v₂ :=
  star_injective <| by rw [conj_symm, add_left, star_add, conj_symm, conj_symm]

/-- Conjugate `E`-linearity of a `HermitianForm` in its second argument. -/
@[simp, grind =] theorem smul_right (h : HermitianForm E W) (e : E) (u v : W) :
    h u (e • v) = h u v * star e :=
  star_injective <| by rw [conj_symm, smul_left, star_mul', star_star, conj_symm, mul_comm]

/-- A `HermitianForm` vanishes when its first argument is `0`. -/
@[simp] theorem zero_left (h : HermitianForm E W) (v : W) : h 0 v = 0 := by
  simpa only [zero_smul, zero_mul] using h.smul_left 0 0 v

/-- A `HermitianForm` vanishes when its second argument is `0`. -/
@[simp] theorem zero_right (h : HermitianForm E W) (u : W) : h u 0 = 0 := by
  simpa only [zero_smul, star_zero, mul_zero] using h.smul_right 0 u 0

/-- Negation compatibility of a `HermitianForm` in its first argument. -/
@[simp] theorem neg_left (h : HermitianForm E W) (u v : W) : h (-u) v = -h u v := by
  simpa only [neg_one_smul, neg_one_mul] using h.smul_left (-1) u v

/-- Negation compatibility of a `HermitianForm` in its second argument. -/
@[simp] theorem neg_right (h : HermitianForm E W) (u v : W) : h u (-v) = -h u v := by
  simpa only [neg_one_smul, star_neg, star_one, mul_neg, mul_one] using h.smul_right (-1) u v

/-- Subtraction compatibility of a `HermitianForm` in its first argument. -/
@[simp] theorem sub_left (h : HermitianForm E W) (u₁ u₂ v : W) :
    h (u₁ - u₂) v = h u₁ v - h u₂ v := by rw [sub_eq_add_neg, add_left, neg_left, ← sub_eq_add_neg]

/-- Subtraction compatibility of a `HermitianForm` in its second argument. -/
@[simp] theorem sub_right (h : HermitianForm E W) (u v₁ v₂ : W) :
    h u (v₁ - v₂) = h u v₁ - h u v₂ := by
  rw [sub_eq_add_neg, add_right, neg_right, ← sub_eq_add_neg]

/-- `R`-linearity in the first variable for any base ring `R` forming a scalar tower `R → E → W`. -/
theorem smul_left_of_tower {R : Type*} [CommRing R] [Algebra R E] [Module R W]
    [IsScalarTower R E W] (h : HermitianForm E W) (r : R) (u v : W) :
    h (r • u) v = r • h u v := by rw [← algebraMap_smul E r u, smul_left, ← Algebra.smul_def]

/-- `R`-linearity in the second variable when `star` on `E` is `R`-linear. -/
theorem smul_right_of_tower {R : Type*} [CommRing R] [Algebra R E] [IsLinearStar R E]
    [Module R W] [IsScalarTower R E W] (h : HermitianForm E W) (r : R) (u v : W) :
    h u (r • v) = r • h u v := by
  have hstar : star (algebraMap R E r) = algebraMap R E r := by
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
  rw [← algebraMap_smul E r v, smul_right, hstar, mul_comm, ← Algebra.smul_def]

end HermitianForm

/-- **Allison's Hermitian structurable algebra** $A(E, W, h) = E \oplus W$ with product $(a, u)(b,
v) = (a b + h(u, v), \bar{b} u + a v)$ and involution $\overline{(a, u)} = (\bar{a}, u)$. -/
@[ext] structure HermitianStructurable {E W : Type*} [CommRing E] [StarRing E] [AddCommGroup W]
    [Module E W] (h : HermitianForm E W) where
  /-- Scalar component in `E`. -/
  scalar : E
  /-- Vector component in `W`. -/
  vec : W

namespace HermitianStructurable

section RingAndJordan
variable {E W : Type*} [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
  {h : HermitianForm E W}

/-- Zero element `(0, 0)` of `HermitianStructurable h`. -/
instance instZero : Zero (HermitianStructurable h) := ⟨⟨0, 0⟩⟩

/-- Multiplicative identity `(1, 0)` of `HermitianStructurable h`. -/
instance instOne : One (HermitianStructurable h) := ⟨⟨1, 0⟩⟩

/-- Componentwise addition on `HermitianStructurable h`. -/
instance instAdd : Add (HermitianStructurable h) :=
  ⟨fun x y ↦ ⟨x.scalar + y.scalar, x.vec + y.vec⟩⟩

/-- Componentwise negation on `HermitianStructurable h`. -/
instance instNeg : Neg (HermitianStructurable h) := ⟨fun x ↦ ⟨-x.scalar, -x.vec⟩⟩

/-- Componentwise subtraction on `HermitianStructurable h`. -/
instance instSub : Sub (HermitianStructurable h) :=
  ⟨fun x y ↦ ⟨x.scalar - y.scalar, x.vec - y.vec⟩⟩

/-- Componentwise scalar action on `HermitianStructurable h`. -/
instance instSMul {S : Type*} [SMul S E] [SMul S W] : SMul S (HermitianStructurable h) :=
  ⟨fun s x ↦ ⟨s • x.scalar, s • x.vec⟩⟩

/-- Product $(a, u)(b, v) = (a b + h(u, v), \bar{b} u + a v)$ on `HermitianStructurable h`. -/
instance instMul : Mul (HermitianStructurable h) :=
  ⟨fun x y ↦ ⟨x.scalar * y.scalar + h x.vec y.vec, star y.scalar • x.vec + x.scalar • y.vec⟩⟩

/-- Involution $\overline{(a, u)} = (\bar{a}, u)$ on `HermitianStructurable h`. -/
instance instStar : Star (HermitianStructurable h) := ⟨fun x ↦ ⟨star x.scalar, x.vec⟩⟩

/-- The scalar component of `0 : HermitianStructurable h` is `0`. -/
@[simp, grind =] theorem zero_scalar : (0 : HermitianStructurable h).scalar = 0 := by rfl

/-- The vector component of `0 : HermitianStructurable h` is `0`. -/
@[simp, grind =] theorem zero_vec : (0 : HermitianStructurable h).vec = 0 := by rfl

/-- The scalar component of `1 : HermitianStructurable h` is `1`. -/
@[simp, grind =] theorem one_scalar : (1 : HermitianStructurable h).scalar = 1 := by rfl

/-- The vector component of `1 : HermitianStructurable h` is `0`. -/
@[simp, grind =] theorem one_vec : (1 : HermitianStructurable h).vec = 0 := by rfl

/-- The scalar component of a sum in `HermitianStructurable h`. -/
@[simp, grind =] theorem add_scalar (x y : HermitianStructurable h) :
    (x + y).scalar = x.scalar + y.scalar := by rfl

/-- The vector component of a sum in `HermitianStructurable h`. -/
@[simp, grind =] theorem add_vec (x y : HermitianStructurable h) : (x + y).vec = x.vec + y.vec :=
  by rfl

/-- The scalar component of a difference in `HermitianStructurable h`. -/
@[simp, grind =] theorem sub_scalar (x y : HermitianStructurable h) :
    (x - y).scalar = x.scalar - y.scalar := by rfl

/-- The vector component of a difference in `HermitianStructurable h`. -/
@[simp, grind =] theorem sub_vec (x y : HermitianStructurable h) : (x - y).vec = x.vec - y.vec :=
  by rfl

/-- The scalar component of a scalar multiple in `HermitianStructurable h`. -/
@[simp, grind =] theorem smul_scalar {S : Type*} [SMul S E] [SMul S W] (s : S)
    (x : HermitianStructurable h) : (s • x).scalar = s • x.scalar := by rfl

/-- The vector component of a scalar multiple in `HermitianStructurable h`. -/
@[simp, grind =] theorem smul_vec {S : Type*} [SMul S E] [SMul S W] (s : S)
    (x : HermitianStructurable h) : (s • x).vec = s • x.vec := by rfl

/-- The scalar component of a product in `HermitianStructurable h`. -/
@[simp, grind =] theorem mul_scalar (x y : HermitianStructurable h) :
    (x * y).scalar = x.scalar * y.scalar + h x.vec y.vec := by rfl

/-- The vector component of a product in `HermitianStructurable h`. -/
@[simp, grind =] theorem mul_vec (x y : HermitianStructurable h) :
    (x * y).vec = star y.scalar • x.vec + x.scalar • y.vec := by rfl

/-- The scalar component of `star x` in `HermitianStructurable h`. -/
@[simp, grind =] theorem star_scalar (x : HermitianStructurable h) :
    (star x).scalar = star x.scalar := by rfl

/-- The vector component of `star x` in `HermitianStructurable h` is unchanged. -/
@[simp, grind =] theorem star_vec (x : HermitianStructurable h) : (star x).vec = x.vec := by rfl

/-- Componentwise additive group structure on `HermitianStructurable h`. -/
instance instAddCommGroup : AddCommGroup (HermitianStructurable h) :=
  Function.Injective.addCommGroup (fun x : HermitianStructurable h ↦ (x.scalar, x.vec))
    (fun _ _ hxy ↦ HermitianStructurable.ext (congrArg Prod.fst hxy) (congrArg Prod.snd hxy))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Unital nonassociative ring structure on `HermitianStructurable h`. -/
instance instNonAssocRing : NonAssocRing (HermitianStructurable h) where
  left_distrib _ _ _ := HermitianStructurable.ext
    (by simp only [mul_scalar, add_scalar, add_vec, h.add_right]; ring)
    (by simp only [mul_vec, add_scalar, add_vec, star_add]; module)
  right_distrib _ _ _ := HermitianStructurable.ext
    (by simp only [mul_scalar, add_scalar, add_vec, h.add_left]; ring)
    (by simp only [mul_vec, add_scalar, add_vec]; module)
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp

/-- `StarRing` structure on `HermitianStructurable h`. -/
instance instStarRing : StarRing (HermitianStructurable h) where
  star_involutive x := HermitianStructurable.ext (star_star x.scalar) rfl
  star_mul _ _ := HermitianStructurable.ext
    (by simp only [star_scalar, star_vec, mul_scalar, star_add, star_mul', h.conj_symm, mul_comm])
    (by simp only [star_vec, mul_vec, star_scalar, star_star]; exact add_comm _ _)
  star_add x y := HermitianStructurable.ext (star_add x.scalar y.scalar) rfl

/-- `HermitianStructurable h` is nontrivial whenever `E` is nontrivial. -/
instance instNontrivial [Nontrivial E] : Nontrivial (HermitianStructurable h) :=
  ⟨⟨0, 1, fun h01 ↦ zero_ne_one (congrArg scalar h01)⟩⟩

/-- Explicit associator formula in $A(E, W, h)$: $[(a, u), (b, v), (c, w)] = (0, h(u, v) w - h(w,
v) u)$. -/
theorem associator_eq (x y z : HermitianStructurable h) :
    associator x y z = ⟨0, h x.vec y.vec • z.vec - h z.vec y.vec • x.vec⟩ :=
  HermitianStructurable.ext
    (by simp only [associator_apply, sub_scalar, mul_scalar, mul_vec, h.add_left, h.add_right,
          h.smul_left, h.smul_right, star_star]; ring)
    (by simp only [associator_apply, sub_vec, mul_vec, mul_scalar, star_add, star_mul',
          h.conj_symm]; module)

/-- Every Allison Hermitian algebra `HermitianStructurable h` is a noncommutative Jordan algebra
(and hence flexible via `IsJordan.toIsFlexible`). -/
instance instIsJordan : IsJordan (HermitianStructurable h) where
  lmul_comm_rmul a b := sub_eq_zero.mp <| by
    have h0 := associator_eq a b a; rw [associator_apply, sub_self] at h0; exact h0
  lmul_lmul_comm_lmul a b := HermitianStructurable.ext
    (by simp only [mul_scalar, mul_vec, h.add_left, h.add_right, h.smul_left, h.smul_right,
          star_add, star_mul', star_star, h.conj_symm]; ring)
    (by simp only [mul_vec, mul_scalar, h.add_left, h.smul_left, star_add, star_mul', star_star,
          h.conj_symm]; rw [← h.conj_symm a.vec b.vec]; module)
  lmul_lmul_comm_rmul a b := HermitianStructurable.ext
    (by simp only [mul_scalar, mul_vec, h.add_left, h.add_right, h.smul_left, h.smul_right,
          star_star]; ring)
    (by simp only [mul_vec, mul_scalar, h.add_left, h.smul_left, star_add, star_mul',
          h.conj_symm]; module)
  lmul_comm_rmul_rmul a b := sub_eq_zero.mp <| by
    have h0 := associator_eq a b (a * a)
    have hz : (⟨0, h a.vec b.vec • (a * a).vec - h (a * a).vec b.vec • a.vec⟩ :
        HermitianStructurable h) = 0 := HermitianStructurable.ext rfl
      (by simp only [zero_vec, mul_vec, h.add_left, h.smul_left]; module)
    rwa [associator_apply, hz] at h0
  rmul_comm_rmul_rmul a b := HermitianStructurable.ext
    (by simp only [mul_scalar, mul_vec, h.add_left, h.add_right, h.smul_left, h.smul_right,
          star_add, star_mul', star_star, h.conj_symm]; ring)
    (by simp only [mul_vec, mul_scalar, h.add_right, h.smul_right, star_add, star_mul',
          star_star, h.conj_symm]; rw [← h.conj_symm a.vec b.vec]; module)

end RingAndJordan

section AlgebraStructure
variable (R : Type*) {E W : Type*} [CommRing R] [CommRing E] [StarRing E] [Algebra R E]
  [AddCommGroup W] [Module R W] [Module E W] [IsScalarTower R E W] {h : HermitianForm E W}

/-- Componentwise `R`-module structure on `HermitianStructurable h`. -/
instance instModule : Module R (HermitianStructurable h) :=
  Function.Injective.module R ⟨⟨fun x ↦ (x.scalar, x.vec), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ hxy ↦ HermitianStructurable.ext (congrArg Prod.fst hxy) (congrArg Prod.snd hxy))
    (fun _ _ ↦ rfl)

/-- Scalar tower compatibility $(r \cdot x) y = r \cdot (x y)$ on `HermitianStructurable h`. -/
instance instIsScalarTower :
    IsScalarTower R (HermitianStructurable h) (HermitianStructurable h) where
  smul_assoc r x y := HermitianStructurable.ext
    (by simp only [smul_eq_mul, mul_scalar, smul_scalar, smul_vec, smul_mul_assoc,
          h.smul_left_of_tower, smul_add])
    (by simp only [smul_eq_mul, mul_vec, smul_scalar, smul_vec, smul_add]; rw [← algebraMap_smul E
          r x.vec, ← algebraMap_smul E r (star y.scalar • x.vec), ← algebraMap_smul E r x.scalar,
          ← algebraMap_smul E r (x.scalar • y.vec)]; module)

/-- Right scalar commutativity $x (r \cdot y) = r \cdot (x y)$ when `star` on `E` is `R`-linear. -/
instance instSMulCommClass [IsLinearStar R E] :
    SMulCommClass R (HermitianStructurable h) (HermitianStructurable h) where
  smul_comm r x y := HermitianStructurable.ext
    (by simp only [smul_eq_mul, mul_scalar, smul_scalar, smul_vec, mul_smul_comm,
          h.smul_right_of_tower, smul_add])
    (by simp only [smul_eq_mul, mul_vec, smul_scalar, smul_vec, star_smul, smul_add]
        rw [← algebraMap_smul E r (star y.scalar), ← algebraMap_smul E r y.vec,
          ← algebraMap_smul E r (star y.scalar • x.vec), ← algebraMap_smul E r (x.scalar • y.vec)]
        module)

/-- `R`-linearity of `star` on `HermitianStructurable h`. -/
instance instIsLinearStar [IsLinearStar R E] : IsLinearStar R (HermitianStructurable h) where
  star_smul r x := HermitianStructurable.ext (star_smul r x.scalar) rfl

/-- Explicit component formula for Allison's triple operator $V_{x, y}(z)$ on
`HermitianStructurable h`. -/
theorem tripleOp_apply [IsLinearStar R E] (x y z : HermitianStructurable h) :
    StructurableAlgebra.tripleOp R x y z =
      ⟨(2 * x.scalar * star y.scalar - star x.scalar * y.scalar) * z.scalar +
          z.scalar * h y.vec x.vec + y.scalar * h x.vec z.vec + x.scalar * h y.vec z.vec,
        (star x.scalar * y.scalar + h x.vec y.vec) • z.vec +
          (y.scalar * star z.scalar + h z.vec y.vec) • x.vec +
          (x.scalar * star z.scalar - h z.vec x.vec) • y.vec⟩ := by
  ext
  · simp only [StructurableAlgebra.tripleOp_apply, sub_scalar, add_scalar, mul_scalar, mul_vec,
      star_scalar, star_vec, h.add_left, h.smul_left, star_star]
    rw [← h.conj_symm x.vec z.vec, ← h.conj_symm y.vec z.vec]; ring
  · simp only [StructurableAlgebra.tripleOp_apply, sub_vec, add_vec, mul_vec, mul_scalar,
      star_scalar, star_vec, star_star]; module

/-- Explicit component formula for $T_x(z) = V_{x, 1}(z)$ on `HermitianStructurable h`. -/
theorem leftOp_apply [IsLinearStar R E] (x z : HermitianStructurable h) :
    StructurableAlgebra.leftOp R x z = ⟨(2 * x.scalar - star x.scalar) * z.scalar + h x.vec z.vec,
        star x.scalar • z.vec + star z.scalar • x.vec⟩ := by
  rw [StructurableAlgebra.leftOp_def, tripleOp_apply]
  exact HermitianStructurable.ext (by simp only [one_scalar, one_vec, star_one, h.zero_left]; ring)
    (by simp only [one_scalar, one_vec, h.zero_right]; module)

/-- **Allison's Hermitian structurability theorem**: `HermitianStructurable h` is structurable. -/
instance instIsStructurable [IsLinearStar R E] : IsStructurable R (HermitianStructurable h) where
  lie_leftOp_tripleOp x y z := LinearMap.ext fun ⟨c, w⟩ ↦ by
      rcases x with ⟨a, u⟩; rcases y with ⟨b, v⟩; rcases z with ⟨d, r⟩
      have hwu : h w u = star (h u w) := (h.conj_symm u w).symm
      have hwv : h w v = star (h v w) := (h.conj_symm v w).symm
      have hur : h u r = star (h r u) := (h.conj_symm r u).symm
      have hvr : h v r = star (h r v) := (h.conj_symm r v).symm
      have hwr : h w r = star (h r w) := (h.conj_symm r w).symm
      simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
        leftOp_apply, tripleOp_apply]
      ext
      · simp only [sub_scalar, h.add_left, h.add_right, h.smul_left, h.smul_right, star_scalar,
          star_vec, star_add, star_sub, star_mul', star_star, star_ofNat, h.conj_symm]
        rw [hur, hvr]; ring
      · simp only [sub_vec, h.add_left, h.add_right, h.smul_left, h.smul_right, star_scalar,
          star_vec, star_add, star_sub, star_mul', star_star, star_ofNat, h.conj_symm]
        rw [hwu, hwv, hur, hwr]; module

end AlgebraStructure

end HermitianStructurable

/-- The split quadratic `R`-algebra $E = R \times R$ with exchange involution $\overline{(r_1,
r_2)} = (r_2, r_1)$. -/
@[ext] structure SplitQuad (R : Type*) where
  /-- Underlying scalar pair `(r₁, r₂) : R × R`. -/
  val : R × R

namespace SplitQuad
section StarCoords
variable {R : Type*}
/-- Componentwise scalar multiplication on `SplitQuad R`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (SplitQuad R) := ⟨fun s x ↦ ⟨s • x.val⟩⟩

/-- Exchange involution `(r₁, r₂) ↦ (r₂, r₁)` on `SplitQuad R`. -/
instance instStar : Star (SplitQuad R) := ⟨fun x ↦ ⟨(x.val.2, x.val.1)⟩⟩

/-- Underlying pair of `star x` in `SplitQuad R`. -/
@[simp, grind =] theorem val_star (x : SplitQuad R) : (star x).val = (x.val.2, x.val.1) := by rfl
end StarCoords
variable {R : Type*} [CommRing R]
/-- Componentwise zero element on `SplitQuad R`. -/
instance instZero : Zero (SplitQuad R) := ⟨⟨0⟩⟩

/-- Componentwise multiplicative identity on `SplitQuad R`. -/
instance instOne : One (SplitQuad R) := ⟨⟨1⟩⟩

/-- Componentwise addition on `SplitQuad R`. -/
instance instAdd : Add (SplitQuad R) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Componentwise negation on `SplitQuad R`. -/
instance instNeg : Neg (SplitQuad R) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Componentwise subtraction on `SplitQuad R`. -/
instance instSub : Sub (SplitQuad R) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Componentwise multiplication on `SplitQuad R`. -/
instance instMul : Mul (SplitQuad R) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

/-- Componentwise natural-number power on `SplitQuad R`. -/
instance instPow : Pow (SplitQuad R) ℕ := ⟨fun x n ↦ ⟨x.val ^ n⟩⟩

/-- Diagonal natural-number cast on `SplitQuad R`. -/
instance instNatCast : NatCast (SplitQuad R) := ⟨fun n ↦ ⟨n⟩⟩

/-- Diagonal integer cast on `SplitQuad R`. -/
instance instIntCast : IntCast (SplitQuad R) := ⟨fun z ↦ ⟨z⟩⟩

/-- Underlying pair of `0 : SplitQuad R`. -/
@[simp, grind =] theorem val_zero : (0 : SplitQuad R).val = 0 := by rfl

/-- Underlying pair of `1 : SplitQuad R`. -/
@[simp, grind =] theorem val_one : (1 : SplitQuad R).val = 1 := by rfl

/-- Underlying pair of a product in `SplitQuad R`. -/
@[simp, grind =] theorem val_mul (x y : SplitQuad R) : (x * y).val = x.val * y.val := by rfl

/-- Componentwise commutative ring structure on `SplitQuad R`. -/
instance instCommRing : CommRing (SplitQuad R) :=
  Function.Injective.commRing val (fun _ _ ↦ SplitQuad.ext) rfl rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Exchange involution `(r₁, r₂) ↦ (r₂, r₁)` as a `StarRing` on `SplitQuad R`. -/
instance instStarRing : StarRing (SplitQuad R) where
  star_involutive _ := SplitQuad.ext (Prod.ext rfl rfl)
  star_mul x y := SplitQuad.ext (Prod.ext (mul_comm x.val.2 y.val.2) (mul_comm x.val.1 y.val.1))
  star_add _ _ := SplitQuad.ext (Prod.ext rfl rfl)

/-- Componentwise `R`-module structure on `SplitQuad R`. -/
instance instModule : Module R (SplitQuad R) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ SplitQuad.ext) (fun _ _ ↦ rfl)

/-- Diagonal `R`-algebra structure $r \mapsto (r, r)$ on `SplitQuad R`. -/
instance instAlgebra : Algebra R (SplitQuad R) where
  algebraMap :=
    { toFun := fun r ↦ ⟨(r, r)⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  commutes' r x := SplitQuad.ext (Prod.ext (mul_comm r x.val.1) (mul_comm r x.val.2))
  smul_def' _ _ := rfl

/-- The exchange involution on `SplitQuad R` is `R`-linear. -/
instance instIsLinearStar : IsLinearStar R (SplitQuad R) :=
  ⟨fun _ _ ↦ SplitQuad.ext (Prod.ext rfl rfl)⟩

/-- `SplitQuad R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (SplitQuad R) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg (fun x ↦ x.val.1) h)⟩⟩

/-- Over a nontrivial ring `R`, the exchange involution on `SplitQuad R` is not `SplitQuad
R`-linear (negative witness for `IsLinearStar`). -/
theorem not_isLinearStar_self [Nontrivial R] : ¬ IsLinearStar (SplitQuad R) (SplitQuad R) := by
  intro hlin; let e : SplitQuad R := ⟨(1, 0)⟩
  have h := congrArg (fun z ↦ z.val.2) (hlin.star_smul e e)
  change (star (e * e)).val.2 = (e * star e).val.2 at h
  simp only [val_star, val_mul, Prod.snd_mul, Prod.fst_mul, mul_one, mul_zero, e] at h
  exact one_ne_zero h

end SplitQuad

/-- The standard unimodular `SplitQuad R`-hermitian form $h((x_1, x_2), (y_1, y_2)) = x_1
\bar{y}_1 + x_2 \bar{y}_2$ on `SplitQuad R × SplitQuad R`. -/
def splitHermitianForm (R : Type*) [CommRing R] :
    HermitianForm (SplitQuad R) (SplitQuad R × SplitQuad R) where
  toFun x y := x.1 * star y.1 + x.2 * star y.2
  add_left' _ _ _ := by dsimp; ring
  smul_left' _ _ _ := by dsimp; ring
  conj_symm' _ _ := by simp only [star_add, star_mul', star_star, mul_comm]

/-- Evaluation of `splitHermitianForm`. -/
theorem splitHermitianForm_def (R : Type*) [CommRing R] (x y : SplitQuad R × SplitQuad R) :
    splitHermitianForm R x y = x.1 * star y.1 + x.2 * star y.2 := by rfl

/-- Pointwise evaluation formula for `splitHermitianForm`. -/
@[simp, grind =] theorem splitHermitianForm_apply {R : Type*} [CommRing R]
    (x y : SplitQuad R × SplitQuad R) :
    splitHermitianForm R x y = x.1 * star y.1 + x.2 * star y.2 := by rfl

/-- Concrete 6-dimensional Allison Hermitian structurable algebra $A(E, E^2, h)$ over `E =
SplitQuad R`. -/
abbrev SplitHermitianAlgebra (R : Type*) [CommRing R] : Type _ :=
  HermitianStructurable (splitHermitianForm R)

section SplitHermitianSeparation
variable (R : Type*) [CommRing R] [Nontrivial R]
/-- Over any nontrivial commutative ring `R`, multiplication in `SplitHermitianAlgebra R` is not
commutative. -/
theorem not_commutative_splitHermitianAlgebra :
    ¬ Std.Commutative ((· * ·) : SplitHermitianAlgebra R → SplitHermitianAlgebra R → _) := by
  intro hcomm; let x : SplitHermitianAlgebra R := ⟨⟨(1, 0)⟩, (0, 0)⟩
  let y : SplitHermitianAlgebra R := ⟨0, (1, 0)⟩
  have h := congrArg (fun z ↦ z.vec.1.val.1) (hcomm.comm x y)
  simp only [HermitianStructurable.mul_vec, Prod.smul_fst, Prod.fst_add, smul_eq_mul,
    star_zero, mul_zero, mul_one, zero_add, add_zero, SplitQuad.val_star, x, y] at h
  exact one_ne_zero h

/-- Over any nontrivial commutative ring `R`, `SplitHermitianAlgebra R` is not left alternative. -/
theorem not_isLeftAlternative_splitHermitianAlgebra :
    ¬ IsLeftAlternative (SplitHermitianAlgebra R) := by
  intro halt; let e₁ : SplitHermitianAlgebra R := ⟨0, (1, 0)⟩
  let e₂ : SplitHermitianAlgebra R := ⟨0, (0, 1)⟩
  have h0 : associator e₁ e₁ e₂ = 0 := associator_self_left e₁ e₂
  rw [HermitianStructurable.associator_eq] at h0
  have h := congrArg (fun z ↦ z.vec.2.val.1) h0
  simp only [HermitianStructurable.zero_vec, splitHermitianForm_apply, e₁, e₂, star_one,
    star_zero, mul_one, mul_zero, add_zero, one_smul, zero_smul, sub_zero, Prod.snd_zero,
    SplitQuad.val_zero, SplitQuad.val_one, Prod.fst_zero, Prod.fst_one] at h; exact one_ne_zero h

/-- Over any nontrivial commutative ring `R`, `SplitHermitianAlgebra R` is not alternative. -/
theorem not_isAlternative_splitHermitianAlgebra : ¬ IsAlternative (SplitHermitianAlgebra R) :=
  fun _ ↦ not_isLeftAlternative_splitHermitianAlgebra R inferInstance

end SplitHermitianSeparation
/-- **Allison's 4-dimensional matrix structurable algebra** $\mathcal{M}(R)$ of $2 \times 2$
Zorn-type matrices `((d₁, v₁), (v₂, d₂))` over `R` with diagonal-exchange involution and product
$(d_1, v_1, v_2, d_2)(e_1, w_1, w_2, e_2) = (d_1 e_1 + 3 v_1 w_2,\; d_1 w_1 + e_2 v_1 + 2 v_2
w_2,\; d_2 w_2 + e_1 v_2 + 2 v_1 w_1,\; d_2 e_2 + 3 v_2 w_1)$, witnessing `IsStructurable R` with
`¬ IsFlexible`, `¬ IsJordan`, and `¬ IsAlternative`. -/
@[ext] structure ZornMatrix (R : Type*) where
  /-- Underlying entry tuple `((d₁, v₁), (v₂, d₂)) : (R × R) × (R × R)`. -/
  val : (R × R) × (R × R)

namespace ZornMatrix
section Coords
variable {R : Type*}
/-- Componentwise zero matrix in `ZornMatrix R`. -/
instance instZero [Zero R] : Zero (ZornMatrix R) := ⟨⟨0⟩⟩

/-- Diagonal identity matrix `((1, 0), (0, 1))` in `ZornMatrix R`. -/
instance instOne [Zero R] [One R] : One (ZornMatrix R) := ⟨⟨((1, 0), (0, 1))⟩⟩

/-- Componentwise addition on `ZornMatrix R`. -/
instance instAdd [Add R] : Add (ZornMatrix R) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Componentwise negation on `ZornMatrix R`. -/
instance instNeg [Neg R] : Neg (ZornMatrix R) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Componentwise subtraction on `ZornMatrix R`. -/
instance instSub [Sub R] : Sub (ZornMatrix R) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Componentwise scalar multiplication on `ZornMatrix R`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (ZornMatrix R) := ⟨fun s x ↦ ⟨s • x.val⟩⟩

/-- Diagonal-exchange involution `((d₁, v₁), (v₂, d₂)) ↦ ((d₂, v₁), (v₂, d₁))` on `ZornMatrix R`. -/
instance instStar : Star (ZornMatrix R) :=
  ⟨fun x ↦ ⟨((x.val.2.2, x.val.1.2), (x.val.2.1, x.val.1.1))⟩⟩

/-- Underlying entry tuple of `0 : ZornMatrix R`. -/
@[simp, grind =] theorem val_zero [Zero R] : (0 : ZornMatrix R).val = 0 := by rfl

/-- Underlying entry tuple of `1 : ZornMatrix R`. -/
@[simp, grind =] theorem val_one [Zero R] [One R] :
    (1 : ZornMatrix R).val = ((1, 0), (0, 1)) := by rfl

/-- Underlying entry tuple of a sum in `ZornMatrix R`. -/
@[simp, grind =] theorem val_add [Add R] (x y : ZornMatrix R) :
    (x + y).val = x.val + y.val := by rfl

/-- Underlying entry tuple of a difference in `ZornMatrix R`. -/
@[simp, grind =] theorem val_sub [Sub R] (x y : ZornMatrix R) :
    (x - y).val = x.val - y.val := by rfl

/-- Underlying entry tuple of a scalar multiple in `ZornMatrix R`. -/
@[simp, grind =] theorem val_smul {S : Type*} [SMul S R] (s : S) (x : ZornMatrix R) :
    (s • x).val = s • x.val := by rfl

/-- Underlying entry tuple of `star x` in `ZornMatrix R`. -/
@[simp, grind =] theorem val_star (x : ZornMatrix R) :
    (star x).val = ((x.val.2.2, x.val.1.2), (x.val.2.1, x.val.1.1)) := by rfl
end Coords
variable {R : Type*} [CommRing R]
/-- Allison's matrix product on `ZornMatrix R`. -/
instance instMul : Mul (ZornMatrix R) :=
  ⟨fun x y ↦ ⟨((x.val.1.1 * y.val.1.1 + 3 * x.val.1.2 * y.val.2.1,
      x.val.1.1 * y.val.1.2 + y.val.2.2 * x.val.1.2 + 2 * x.val.2.1 * y.val.2.1),
    (x.val.2.2 * y.val.2.1 + y.val.1.1 * x.val.2.1 + 2 * x.val.1.2 * y.val.1.2,
      x.val.2.2 * y.val.2.2 + 3 * x.val.2.1 * y.val.1.2))⟩⟩

/-- Underlying entry tuple of a product in `ZornMatrix R`. -/
@[simp, grind =] theorem val_mul (x y : ZornMatrix R) :
    (x * y).val = ((x.val.1.1 * y.val.1.1 + 3 * x.val.1.2 * y.val.2.1,
        x.val.1.1 * y.val.1.2 + y.val.2.2 * x.val.1.2 + 2 * x.val.2.1 * y.val.2.1),
      (x.val.2.2 * y.val.2.1 + y.val.1.1 * x.val.2.1 + 2 * x.val.1.2 * y.val.1.2,
        x.val.2.2 * y.val.2.2 + 3 * x.val.2.1 * y.val.1.2)) := by rfl

/-- Componentwise additive group structure on `ZornMatrix R`. -/
instance instAddCommGroup : AddCommGroup (ZornMatrix R) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ ZornMatrix.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Unital nonassociative ring structure on `ZornMatrix R`. -/
instance instNonAssocRing : NonAssocRing (ZornMatrix R) where
  left_distrib _ _ _ := by ext <;> simp only [val_mul, val_add, Prod.fst_add, Prod.snd_add] <;> ring
  right_distrib _ _ _ := by
    ext <;> simp only [val_mul, val_add, Prod.fst_add, Prod.snd_add] <;> ring
  zero_mul _ := by ext <;> simp only [val_mul, val_zero, Prod.fst_zero, Prod.snd_zero] <;> ring
  mul_zero _ := by ext <;> simp only [val_mul, val_zero, Prod.fst_zero, Prod.snd_zero] <;> ring
  one_mul _ := by ext <;> simp only [val_mul, val_one] <;> ring
  mul_one _ := by ext <;> simp only [val_mul, val_one] <;> ring

/-- Diagonal-exchange involution as a `StarRing` on `ZornMatrix R`. -/
instance instStarRing : StarRing (ZornMatrix R) where
  star_involutive _ := ZornMatrix.ext (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl))
  star_mul _ _ := by ext <;> simp only [val_star, val_mul] <;> ring
  star_add _ _ := ZornMatrix.ext (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl))

/-- Componentwise `R`-module structure on `ZornMatrix R`. -/
instance instModule : Module R (ZornMatrix R) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ ZornMatrix.ext)
    (fun _ _ ↦ rfl)

/-- Scalar multiplication commutes with multiplication in `ZornMatrix R`. -/
instance instSMulCommClass : SMulCommClass R (ZornMatrix R) (ZornMatrix R) where
  smul_comm _ _ _ := by
    ext <;> simp only [smul_eq_mul, val_smul, val_mul, Prod.smul_fst, Prod.smul_snd] <;> ring

/-- Scalar multiplication forms a scalar tower on `ZornMatrix R`. -/
instance instIsScalarTower : IsScalarTower R (ZornMatrix R) (ZornMatrix R) where
  smul_assoc _ _ _ := by
    ext <;> simp only [smul_eq_mul, val_smul, val_mul, Prod.smul_fst, Prod.smul_snd] <;> ring

/-- `R`-linearity of `star` on `ZornMatrix R`. -/
instance instIsLinearStar : IsLinearStar R (ZornMatrix R) :=
  ⟨fun _ _ ↦ ZornMatrix.ext (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl))⟩

/-- `ZornMatrix R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (ZornMatrix R) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg (fun z ↦ z.val.1.1) h)⟩⟩

/-- `ZornMatrix R` is a structurable `R`-algebra over every commutative ring `R`. -/
instance instIsStructurable : IsStructurable R (ZornMatrix R) where
  lie_leftOp_tripleOp x y z := by
    ext w <;>
      simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
        leftOp_apply, tripleOp_apply, val_sub, val_add, val_mul, val_star,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- Over any nontrivial commutative ring `R` with `2` invertible, `ZornMatrix R` is not flexible. -/
theorem not_isFlexible [Nontrivial R] [Invertible (2 : R)] : ¬ IsFlexible (ZornMatrix R) := by
  intro hflex; let x : ZornMatrix R := ⟨((0, 1), (0, 0))⟩
  let y : ZornMatrix R := ⟨((1, 0), (0, 0))⟩
  have h := congrArg (fun z ↦ z.val.2.1) (hflex.flexible x y)
  simp only [val_mul, x, y] at h; norm_num at h
  exact one_ne_zero <| by
    simpa only [mul_assoc, mul_invOf_self, mul_one, zero_mul] using congrArg (· * ⅟(2 : R)) h.symm

/-- Over any nontrivial commutative ring `R` with `2` invertible, `ZornMatrix R` is not Jordan. -/
theorem not_isJordan [Nontrivial R] [Invertible (2 : R)] : ¬ IsJordan (ZornMatrix R) :=
  fun _ ↦ not_isFlexible (R := R) inferInstance

/-- Over any nontrivial commutative ring `R` with `2` invertible, `ZornMatrix R` is not
alternative. -/
theorem not_isAlternative [Nontrivial R] [Invertible (2 : R)] : ¬ IsAlternative (ZornMatrix R) :=
  fun _ ↦ not_isFlexible (R := R) inferInstance

/-- Over any nontrivial commutative ring `R`, multiplication in `ZornMatrix R` is not commutative.
-/
theorem not_commutative [Nontrivial R] :
    ¬ Std.Commutative ((· * ·) : ZornMatrix R → ZornMatrix R → _) := by
  intro hcomm; let x : ZornMatrix R := ⟨((1, 0), (0, 0))⟩
  let y : ZornMatrix R := ⟨((0, 1), (0, 0))⟩
  have h := congrArg (fun z ↦ z.val.1.2) (hcomm.comm x y)
  simp only [val_mul, x, y] at h; norm_num at h

end ZornMatrix

end PaperLib.StructurableAlgebra
