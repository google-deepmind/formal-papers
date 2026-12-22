module

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import PaperLib.Geometry.Lie.ComplexProduct
public import Mathlib.Algebra.Polynomial.Derivation

/-!
# Transposed Poisson Algebras, Unital Derivation Bijection, and $F$-Manifold Compatibility

Coordinate-free theory of ungraded transposed Poisson algebras over a commutative ring `R`,
following Bai--Bai--Guo--Wu and Sartayev--Kaygorodov. A transposed Poisson bracket on a (not
necessarily unital) commutative associative `R`-algebra `A` is `B : A →ₗ[R] A →ₗ[R] A` satisfying
`LinearMap.IsLieBracket` and `(2 : ℕ) • (z * B x y) = B (z * x) y + B x (z * y)`.

## Main declarations

- `LinearMap.IsTransposedLeibniz`, `LinearMap.IsTransposedPoissonBracket`,
  `LinearMap.IsMulDerivation`, `LinearMap.wronskianPreLie`, `LinearMap.wronskianBracket`,
  `LinearMap.IsPreLieCom`, `LinearMap.hertlingManinDefect`, `LinearMap.IsFManifoldAlgebra`,
  `Derivation.transposedPreLie`, `Derivation.transposedBracket`
- `LinearMap.IsTransposedLeibniz.derivationAtOne`, `LinearMap.transposedPoissonSubmodule`,
  `Derivation.transposedBracketEquiv`, `LinearMap.rescaleBracket`, `Derivation.tensorAdd`,
  `LinearMap.tensorTransposedBracket`
- `LinearMap.IsTransposedPoissonBracket.cyclic_mul_apply`,
  `LinearMap.IsTransposedPoissonBracket.cyclic_bracket_mul_left`,
  `LinearMap.IsTransposedPoissonBracket.homLie_jacobi`,
  `LinearMap.IsTransposedPoissonBracket.cyclic_mul_bracket`,
  `LinearMap.IsTransposedPoissonBracket.mixed_mul_bracket`,
  `LinearMap.rightLeibniz_and_isTransposedPoissonBracket_iff`,
  `LinearMap.isPoissonBracket_and_isTransposedPoissonBracket_iff`,
  `LinearMap.IsLieBracket.isTransposedLeibniz_iff_hertlingManinDefect`,
  `LinearMap.IsTransposedPoissonBracket.isFManifoldAlgebra`,
  `LinearMap.IsPoissonBracket.isFManifoldAlgebra`
-/

@[expose] public section

open scoped TensorProduct Polynomial

namespace LinearMap

/-! ### 1. Predicates, Wronskian Construction, Pre-Lie-Com Products, and Defect Tensor -/

section NonUnitalDefs

private lemma eq_zero_of_two_nsmul_eq_zero (R : Type*) {A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [Invertible (2 : R)] {x : A} (hx : (2 : ℕ) • x = 0) : x = 0 := by
  have h2 : (2 : R) • x = 0 := by
    rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul]; exact hx
  calc x = ⅟(2 : R) • ((2 : R) • x) := (invOf_smul_smul (2 : R) x).symm
    _ = 0 := by rw [h2, smul_zero]

section Base
variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A]

/-- `B : A →ₗ[R] A →ₗ[R] A` satisfies `(2 : ℕ) • (z * B x y) = B (z * x) y + B x (z * y)`. -/
def IsTransposedLeibniz (B : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∀ x y z : A, (2 : ℕ) • (z * B x y) = B (z * x) y + B x (z * y)

/-- Definitional unfolding of `LinearMap.IsTransposedLeibniz`. -/
theorem isTransposedLeibniz_def (B : A →ₗ[R] A →ₗ[R] A) :
    B.IsTransposedLeibniz = ∀ x y z : A, (2 : ℕ) • (z * B x y) = B (z * x) y + B x (z * y) := rfl

/-- Characterization of `LinearMap.IsTransposedLeibniz`. -/
@[simp, grind =] theorem isTransposedLeibniz_iff {B : A →ₗ[R] A →ₗ[R] A} :
    B.IsTransposedLeibniz ↔ ∀ x y z : A, (2 : ℕ) • (z * B x y) = B (z * x) y + B x (z * y) :=
  Iff.rfl

/-- Equivalent `R`-scalar form of `LinearMap.IsTransposedLeibniz` using `(2 : R) •`. -/
theorem isTransposedLeibniz_iff_smul_two {B : A →ₗ[R] A →ₗ[R] A} :
    B.IsTransposedLeibniz ↔ ∀ x y z : A, (2 : R) • (z * B x y) = B (z * x) y + B x (z * y) := by
  simp only [isTransposedLeibniz_iff]
  exact forall₃_congr fun _ _ _ ↦ by
    rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul]

/-- Characterization of `LinearMap.IsTransposedLeibniz` when `2` is invertible in `R`. -/
theorem isTransposedLeibniz_iff_invOf_two [Invertible (2 : R)] {B : A →ₗ[R] A →ₗ[R] A} :
    B.IsTransposedLeibniz ↔ ∀ x y z : A, z * B x y = ⅟(2 : R) • (B (z * x) y + B x (z * y)) := by
  rw [isTransposedLeibniz_iff_smul_two]
  exact forall₃_congr fun _ _ _ ↦ ⟨fun h ↦ by rw [← h, invOf_smul_smul],
    fun h ↦ by rw [h, smul_invOf_smul]⟩

/-- The zero bilinear map satisfies the transposed Leibniz rule. -/
theorem isTransposedLeibniz_zero : (0 : A →ₗ[R] A →ₗ[R] A).IsTransposedLeibniz :=
  fun _ _ _ ↦ by simp

/-- Closure of `LinearMap.IsTransposedLeibniz` under addition. -/
theorem IsTransposedLeibniz.add {B₁ B₂ : A →ₗ[R] A →ₗ[R] A}
    (h₁ : B₁.IsTransposedLeibniz) (h₂ : B₂.IsTransposedLeibniz) :
    (B₁ + B₂).IsTransposedLeibniz := fun x y z ↦ by
  simp only [LinearMap.add_apply, mul_add, smul_add, h₁ x y z, h₂ x y z]; abel

/-- Closure of `LinearMap.IsTransposedLeibniz` under negation. -/
theorem IsTransposedLeibniz.neg {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsTransposedLeibniz) :
    (-B).IsTransposedLeibniz := fun x y z ↦ by
  simp only [LinearMap.neg_apply, mul_neg, smul_neg, hB x y z]; abel

/-- A *transposed Poisson bracket* on `A` is a Lie bracket satisfying `IsTransposedLeibniz`. -/
def IsTransposedPoissonBracket (B : A →ₗ[R] A →ₗ[R] A) : Prop :=
  B.IsLieBracket ∧ B.IsTransposedLeibniz

/-- Definitional unfolding of `LinearMap.IsTransposedPoissonBracket`. -/
theorem isTransposedPoissonBracket_def (B : A →ₗ[R] A →ₗ[R] A) :
    B.IsTransposedPoissonBracket = (B.IsLieBracket ∧ B.IsTransposedLeibniz) := rfl

/-- Characterization of `LinearMap.IsTransposedPoissonBracket`. -/
@[simp, grind =] theorem isTransposedPoissonBracket_iff {B : A →ₗ[R] A →ₗ[R] A} :
    B.IsTransposedPoissonBracket ↔ B.IsLieBracket ∧ B.IsTransposedLeibniz := Iff.rfl

/-- Underlying Lie bracket property of a transposed Poisson bracket. -/
theorem IsTransposedPoissonBracket.isLieBracket {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsTransposedPoissonBracket) : B.IsLieBracket := hB.1

/-- Alternating property `B x x = 0` of a transposed Poisson bracket. -/
theorem IsTransposedPoissonBracket.apply_self {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsTransposedPoissonBracket) (x : A) : B x x = 0 := hB.1.1 x

/-- Skew-symmetry `B x y = -B y x` of a transposed Poisson bracket. -/
theorem IsTransposedPoissonBracket.skew {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsTransposedPoissonBracket) (x y : A) : B x y = -B y x := hB.1.skew y x

/-- Cyclic Jacobi identity of a transposed Poisson bracket. -/
theorem IsTransposedPoissonBracket.jacobi {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsTransposedPoissonBracket) (x y z : A) :
    B x (B y z) + B y (B z x) + B z (B x y) = 0 := hB.1.2 x y z

/-- Transposed Leibniz rule for a transposed Poisson bracket. -/
theorem IsTransposedPoissonBracket.transposedLeibniz {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsTransposedPoissonBracket) (x y z : A) :
    (2 : ℕ) • (z * B x y) = B (z * x) y + B x (z * y) := hB.2 x y z

/-- The zero `R`-bilinear map is a transposed Poisson bracket. -/
theorem isTransposedPoissonBracket_zero : (0 : A →ₗ[R] A →ₗ[R] A).IsTransposedPoissonBracket :=
  ⟨⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩, isTransposedLeibniz_zero⟩

/-- A *multiplicative derivation* on `A` satisfies `D (x * y) = x * D y + y * D x`. -/
def IsMulDerivation (D : A →ₗ[R] A) : Prop := ∀ x y : A, D (x * y) = x * D y + y * D x

/-- Definitional unfolding of `LinearMap.IsMulDerivation`. -/
theorem isMulDerivation_def (D : A →ₗ[R] A) :
    D.IsMulDerivation = ∀ x y : A, D (x * y) = x * D y + y * D x := rfl

/-- Characterization of `LinearMap.IsMulDerivation`. -/
@[simp, grind =] theorem isMulDerivation_iff {D : A →ₗ[R] A} :
    D.IsMulDerivation ↔ ∀ x y : A, D (x * y) = x * D y + y * D x := Iff.rfl

/-- The zero endomorphism is a multiplicative derivation. -/
theorem isMulDerivation_zero : (0 : A →ₗ[R] A).IsMulDerivation := fun _ _ ↦ by simp

/-- Closure of `LinearMap.IsMulDerivation` under addition. -/
theorem IsMulDerivation.add {D₁ D₂ : A →ₗ[R] A}
    (h₁ : D₁.IsMulDerivation) (h₂ : D₂.IsMulDerivation) : (D₁ + D₂).IsMulDerivation :=
  fun x y ↦ by simp only [LinearMap.add_apply, h₁ x y, h₂ x y, mul_add]; abel

/-- A *(left) pre-Lie-com product* on `A` is left-symmetric with each `star x` a derivation. -/
def IsPreLieCom (star : A →ₗ[R] A →ₗ[R] A) : Prop :=
  star.IsLeftSymmetric ∧ ∀ x y z : A, star x (y * z) = star x y * z + y * star x z

/-- Definitional unfolding of `LinearMap.IsPreLieCom`. -/
theorem isPreLieCom_def (star : A →ₗ[R] A →ₗ[R] A) :
    star.IsPreLieCom =
      (star.IsLeftSymmetric ∧ ∀ x y z : A, star x (y * z) = star x y * z + y * star x z) := rfl

/-- Characterization of `LinearMap.IsPreLieCom`. -/
@[simp, grind =] theorem isPreLieCom_iff {star : A →ₗ[R] A →ₗ[R] A} :
    star.IsPreLieCom ↔
      star.IsLeftSymmetric ∧ ∀ x y z : A, star x (y * z) = star x y * z + y * star x z := Iff.rfl

/-- The *Hertling--Manin defect tensor* `P_x(y, z) = B x (y * z) - B x y * z - y * B x z`. -/
def hertlingManinDefect (B : A →ₗ[R] A →ₗ[R] A) (x y z : A) : A :=
  B x (y * z) - B x y * z - y * B x z

/-- Definitional unfolding of `LinearMap.hertlingManinDefect`. -/
theorem hertlingManinDefect_def (B : A →ₗ[R] A →ₗ[R] A) (x y z : A) :
    B.hertlingManinDefect x y z = B x (y * z) - B x y * z - y * B x z := rfl

/-- Pointwise evaluation of `LinearMap.hertlingManinDefect`. -/
@[simp, grind =] theorem hertlingManinDefect_apply (B : A →ₗ[R] A →ₗ[R] A) (x y z : A) :
    B.hertlingManinDefect x y z = B x (y * z) - B x y * z - y * B x z := rfl

/-- Symmetry of the Hertling--Manin defect tensor in its last two arguments. -/
theorem hertlingManinDefect_comm (B : A →ₗ[R] A →ₗ[R] A) (x y z : A) :
    B.hertlingManinDefect x y z = B.hertlingManinDefect x z y := by
  simp only [hertlingManinDefect_apply, mul_comm y z, mul_comm (B x y) z, mul_comm (B x z) y]; abel

/-- Vanishing of the Hertling--Manin defect tensor is equivalent to the right Leibniz rule. -/
theorem hertlingManinDefect_eq_zero_iff (B : A →ₗ[R] A →ₗ[R] A) :
    (∀ x y z : A, B.hertlingManinDefect x y z = 0) ↔
      ∀ x y z : A, B x (y * z) = B x y * z + y * B x z :=
  forall₃_congr fun _ _ _ ↦ by simp only [hertlingManinDefect_apply, sub_sub, sub_eq_zero]

/-- An *$F$-manifold algebra* bracket is a Lie bracket whose Hertling--Manin defect is a
derivation in its first argument. -/
def IsFManifoldAlgebra (B : A →ₗ[R] A →ₗ[R] A) : Prop :=
  B.IsLieBracket ∧ ∀ x y z w : A, B.hertlingManinDefect (x * y) z w =
    x * B.hertlingManinDefect y z w + y * B.hertlingManinDefect x z w

/-- Definitional unfolding of `LinearMap.IsFManifoldAlgebra`. -/
theorem isFManifoldAlgebra_def (B : A →ₗ[R] A →ₗ[R] A) :
    B.IsFManifoldAlgebra = (B.IsLieBracket ∧ ∀ x y z w : A, B.hertlingManinDefect (x * y) z w =
      x * B.hertlingManinDefect y z w + y * B.hertlingManinDefect x z w) := rfl

/-- Characterization of `LinearMap.IsFManifoldAlgebra`. -/
@[simp, grind =] theorem isFManifoldAlgebra_iff {B : A →ₗ[R] A →ₗ[R] A} :
    B.IsFManifoldAlgebra ↔ B.IsLieBracket ∧ ∀ x y z w : A, B.hertlingManinDefect (x * y) z w =
      x * B.hertlingManinDefect y z w + y * B.hertlingManinDefect x z w := Iff.rfl

/-- The zero `R`-bilinear map defines an $F$-manifold algebra structure on `A`. -/
theorem isFManifoldAlgebra_zero : (0 : A →ₗ[R] A →ₗ[R] A).IsFManifoldAlgebra :=
  ⟨⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩, fun _ _ _ _ ↦ by simp⟩
end Base

section SMulMul
variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A] [SMulCommClass R A A]

/-- Closure of `LinearMap.IsTransposedLeibniz` under scalar multiplication. -/
theorem IsTransposedLeibniz.smul {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsTransposedLeibniz) (r : R) :
    (r • B).IsTransposedLeibniz := fun x y z ↦ by
  simp only [LinearMap.smul_apply, mul_smul_comm, smul_comm (2 : ℕ) r, hB x y z, smul_add]

/-- Closure of `LinearMap.IsTransposedPoissonBracket` under scalar multiplication. -/
theorem IsTransposedPoissonBracket.smul {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsTransposedPoissonBracket) (r : R) : (r • B).IsTransposedPoissonBracket := by
  refine ⟨⟨fun x ↦ by simp [hB.apply_self x], fun x y z ↦ ?_⟩, hB.2.smul r⟩
  simp only [cyclicSum_apply, LinearMap.smul_apply, map_smul]
  rw [← smul_add, ← smul_add, ← smul_add, ← smul_add, hB.jacobi x y z, smul_zero, smul_zero]

/-- Closure of `LinearMap.IsTransposedPoissonBracket` under negation. -/
theorem IsTransposedPoissonBracket.neg {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsTransposedPoissonBracket) : (-B).IsTransposedPoissonBracket := by
  simpa using hB.smul (-1 : R)

/-- Closure of `LinearMap.IsMulDerivation` under scalar multiplication. -/
theorem IsMulDerivation.smul {D : A →ₗ[R] A} (hD : D.IsMulDerivation) (r : R) :
    (r • D).IsMulDerivation := fun x y ↦ by
  simp only [LinearMap.smul_apply, hD x y, mul_smul_comm, smul_add]

/-- The *rescaled bracket* `[x, y]_h = h * B x y` attached to `h : A` and `B`. -/
def rescaleBracket (h : A) (B : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ h * B x y)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, mul_add])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, mul_smul_comm])
    (fun _ _ _ ↦ by simp only [map_add, mul_add])
    (fun _ _ _ ↦ by simp only [map_smul, mul_smul_comm])

/-- Definitional unfolding of `LinearMap.rescaleBracket`. -/
theorem rescaleBracket_def (h : A) (B : A →ₗ[R] A →ₗ[R] A) :
    rescaleBracket h B = LinearMap.mk₂ R (fun x y ↦ h * B x y)
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, mul_add])
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, mul_smul_comm])
      (fun _ _ _ ↦ by simp only [map_add, mul_add])
      (fun _ _ _ ↦ by simp only [map_smul, mul_smul_comm]) := rfl

/-- Pointwise evaluation `rescaleBracket h B x y = h * B x y`. -/
@[simp, grind =] theorem rescaleBracket_apply (h : A) (B : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    rescaleBracket h B x y = h * B x y := rfl
end SMulMul

section Wronskian
variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The *Wronskian pre-Lie product* `x * y = x * D y` attached to `D : A →ₗ[R] A`. -/
def wronskianPreLie (D : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ x * D y)
    (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ smul_mul_assoc _ _ _)
    (fun _ _ _ ↦ by simp only [map_add, mul_add])
    (fun _ _ _ ↦ by simp only [map_smul, mul_smul_comm])

/-- Definitional unfolding of `LinearMap.wronskianPreLie`. -/
theorem wronskianPreLie_def (D : A →ₗ[R] A) :
    wronskianPreLie D = LinearMap.mk₂ R (fun x y ↦ x * D y)
      (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ smul_mul_assoc _ _ _)
      (fun _ _ _ ↦ by simp only [map_add, mul_add])
      (fun _ _ _ ↦ by simp only [map_smul, mul_smul_comm]) := rfl

/-- Pointwise evaluation `wronskianPreLie D x y = x * D y`. -/
@[simp, grind =] theorem wronskianPreLie_apply (D : A →ₗ[R] A) (x y : A) :
    wronskianPreLie D x y = x * D y := rfl

/-- The *Wronskian bracket* `[x, y]_D = x * D y - y * D x` attached to `D : A →ₗ[R] A`. -/
def wronskianBracket (D : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A := commBracket (wronskianPreLie D)

/-- Definitional unfolding of `LinearMap.wronskianBracket`. -/
theorem wronskianBracket_def (D : A →ₗ[R] A) :
    wronskianBracket D = commBracket (wronskianPreLie D) := rfl

/-- Pointwise evaluation `wronskianBracket D x y = x * D y - y * D x`. -/
@[simp, grind =] theorem wronskianBracket_apply (D : A →ₗ[R] A) (x y : A) :
    wronskianBracket D x y = x * D y - y * D x := rfl

/-- The commutator of `wronskianPreLie D` equals `wronskianBracket D`. -/
@[simp, grind =] theorem commBracket_wronskianPreLie (D : A →ₗ[R] A) :
    commBracket (wronskianPreLie D) = wronskianBracket D := rfl

/-- `wronskianPreLie D` is a pre-Lie-com product on `A` for any multiplicative derivation `D`. -/
theorem IsMulDerivation.isPreLieCom_wronskianPreLie {D : A →ₗ[R] A} (hD : D.IsMulDerivation) :
    (wronskianPreLie D).IsPreLieCom := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [mulAssociator_apply, wronskianPreLie_apply, hD y (D z), hD x (D z),
      mul_add, mul_assoc]
    rw [mul_comm (D z) (D y), mul_comm (D z) (D x), mul_left_comm x y (D (D z))]; abel
  · simp only [wronskianPreLie_apply, hD y z, mul_add]
    rw [mul_left_comm x z (D y), mul_comm z (x * D y), mul_left_comm x y (D z), add_comm]

/-- `wronskianBracket D` is a transposed Poisson bracket on `A` for any multiplicative derivation
`D` (characteristic-free and without assuming a unit). -/
theorem IsMulDerivation.isTransposedPoissonBracket_wronskianBracket {D : A →ₗ[R] A}
    (hD : D.IsMulDerivation) : (wronskianBracket D).IsTransposedPoissonBracket := by
  refine ⟨hD.isPreLieCom_wronskianPreLie.1.isLieAdmissible.isLieBracket_commBracket, fun x y z ↦ ?_⟩
  simp only [wronskianBracket_apply, hD z x, hD z y, two_nsmul, mul_sub, mul_add, mul_assoc]
  rw [mul_left_comm z x (D y), mul_left_comm z y (D x), mul_left_comm y x (D z)]; abel
end Wronskian

/-! ### 2. Bai--Bai--Guo--Wu Identities, Rescaling, Orthogonality, and $F$-Manifold Inclusion -/

section Identities
variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A]

/-- **Bai--Bai--Guo--Wu mixed-product identity** (characteristic-free, requiring only
`IsTransposedLeibniz`): `B (x * u) (y * v) + B (x * v) (y * u) = (2 : ℕ) • (u * v * B x y)`. -/
theorem IsTransposedLeibniz.mixed_mul_bracket {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsTransposedLeibniz) (x y u v : A) :
    B (x * u) (y * v) + B (x * v) (y * u) = (2 : ℕ) • (u * v * B x y) := by
  refine add_right_cancel (b := (2 : ℕ) • (u * v * B x y)) ?_
  calc (B (x * u) (y * v) + B (x * v) (y * u)) + (2 : ℕ) • (u * v * B x y)
      = (B (u * x) (y * v) + B x (u * (y * v))) + (B (u * (x * v)) y + B (x * v) (u * y)) := by
        rw [hB x y (u * v), mul_comm x u, mul_comm y u, mul_assoc u v x, mul_comm v x,
          mul_assoc u v y, mul_comm v y]; abel
    _ = (2 : ℕ) • (u * ((2 : ℕ) • (v * B x y))) := by
        rw [← hB x (y * v) u, ← hB (x * v) y u, ← smul_add, ← mul_add, mul_comm x v, mul_comm y v,
          add_comm, hB x y v]
    _ = (2 : ℕ) • (u * v * B x y) + (2 : ℕ) • (u * v * B x y) := by
        simp only [two_nsmul, mul_add, mul_assoc]

/-- **Bai--Bai--Guo--Wu mixed-product identity** for a transposed Poisson bracket. -/
theorem IsTransposedPoissonBracket.mixed_mul_bracket {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsTransposedPoissonBracket) (x y u v : A) :
    B (x * u) (y * v) + B (x * v) (y * u) = (2 : ℕ) • (u * v * B x y) :=
  hB.2.mixed_mul_bracket x y u v

/-- Characteristic-free `2`-scaled cyclic identity:
`(2 : ℕ) • (x * B y z + y * B z x + z * B x y) = 0`. -/
theorem IsTransposedPoissonBracket.two_nsmul_cyclic_mul_apply {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsTransposedPoissonBracket) (x y z : A) :
    (2 : ℕ) • (x * B y z + y * B z x + z * B x y) = 0 := by
  rw [smul_add, smul_add, hB.transposedLeibniz y z x, hB.transposedLeibniz z x y,
    hB.transposedLeibniz x y z, mul_comm y x, mul_comm x z, mul_comm z y,
    hB.skew z (x * y), hB.skew y (z * x), hB.skew x (y * z)]; abel

/-- **Bai--Bai--Guo--Wu cyclic identity**: `x * B y z + y * B z x + z * B x y = 0`. -/
theorem IsTransposedPoissonBracket.cyclic_mul_apply [Invertible (2 : R)] {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsTransposedPoissonBracket) (x y z : A) :
    x * B y z + y * B z x + z * B x y = 0 :=
  eq_zero_of_two_nsmul_eq_zero R (hB.two_nsmul_cyclic_mul_apply x y z)

private lemma IsTransposedPoissonBracket.cyclic_bracket_mul_left_eq_homLie_jacobi
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsTransposedPoissonBracket) (h x y z : A) :
    B (h * B x y) z + B (h * B y z) x + B (h * B z x) y =
      B (h * x) (B y z) + B (h * y) (B z x) + B (h * z) (B x y) := by
  have step : ∀ a b c : A,
      B (h * B a b) c - B (h * c) (B a b) = -((2 : ℕ) • (h * B c (B a b))) := fun a b c ↦ by
    have htl := hB.transposedLeibniz (B a b) c h
    rw [hB.skew (B a b) c, mul_neg, smul_neg, hB.skew (B a b) (h * c)] at htl
    exact (sub_eq_add_neg _ _).trans htl.symm
  refine sub_eq_zero.mp ?_
  calc (B (h * B x y) z + B (h * B y z) x + B (h * B z x) y) -
        (B (h * x) (B y z) + B (h * y) (B z x) + B (h * z) (B x y))
      = (B (h * B x y) z - B (h * z) (B x y)) + (B (h * B y z) x - B (h * x) (B y z)) +
          (B (h * B z x) y - B (h * y) (B z x)) := by abel
    _ = -((2 : ℕ) • (h * (B x (B y z) + B y (B z x) + B z (B x y)))) := by
        rw [step x y z, step y z x, step z x y]; simp only [mul_add, smul_add]; abel
    _ = 0 := by rw [hB.jacobi x y z, mul_zero, smul_zero, neg_zero]

private lemma IsTransposedPoissonBracket.two_nsmul_cyclic_mul_bracket_eq
    [Invertible (2 : R)] {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsTransposedPoissonBracket)
    (h x y z : A) :
    (2 : ℕ) • (B h x * B y z + B h y * B z x + B h z * B x y) =
      B (h * B x y) z + B (h * B y z) x + B (h * B z x) y := by
  have step : ∀ a b c : A, (2 : ℕ) • (B h a * B b c) = B (h * B b c) a + B h (a * B b c) :=
    fun a b c ↦ by
      have htl := hB.transposedLeibniz h a (B b c)
      rwa [mul_comm (B b c) (B h a), mul_comm (B b c) h, mul_comm (B b c) a] at htl
  rw [smul_add, smul_add, step x y z, step y z x, step z x y]
  calc B (h * B y z) x + B h (x * B y z) + (B (h * B z x) y + B h (y * B z x)) +
        (B (h * B x y) z + B h (z * B x y))
      = (B (h * B x y) z + B (h * B y z) x + B (h * B z x) y) +
          B h (x * B y z + y * B z x + z * B x y) := by simp only [map_add]; abel
    _ = B (h * B x y) z + B (h * B y z) x + B (h * B z x) y := by
        rw [hB.cyclic_mul_apply x y z, map_zero, add_zero]

private lemma IsTransposedPoissonBracket.neg_two_nsmul_cyclic_mul_bracket_eq
    [Invertible (2 : R)] {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsTransposedPoissonBracket)
    (h x y z : A) :
    -((2 : ℕ) • (B h x * B y z + B h y * B z x + B h z * B x y)) =
      B (h * x) (B y z) + B (h * y) (B z x) + B (h * z) (B x y) := by
  have hjac : ∀ a b : A, B h (B a b) = B (B h a) b + B a (B h b) := fun a b ↦ by
    have hj := hB.jacobi h a b; rw [hB.skew b h, map_neg, hB.skew b (B h a)] at hj
    exact eq_of_sub_eq_zero (by rw [← hj]; abel)
  have hgroup : ∀ a b c : A, a * B (B h b) c + c * B a (B h b) = -(B h b * B c a) := fun a b c ↦
    eq_neg_of_add_eq_zero_left (by rw [← hB.cyclic_mul_apply a (B h b) c]; abel)
  have hlhs : x * B h (B y z) + y * B h (B z x) + z * B h (B x y) =
      -(B h x * B y z + B h y * B z x + B h z * B x y) := by
    rw [hjac y z, hjac z x, hjac x y, mul_add, mul_add, mul_add]
    calc x * B (B h y) z + x * B y (B h z) + (y * B (B h z) x + y * B z (B h x)) +
          (z * B (B h x) y + z * B x (B h y))
        = (z * B (B h x) y + y * B z (B h x)) + (x * B (B h y) z + z * B x (B h y)) +
            (y * B (B h z) x + x * B y (B h z)) := by abel
      _ = -(B h x * B y z + B h y * B z x + B h z * B x y) := by
          rw [hgroup z x y, hgroup x y z, hgroup y z x]; abel
  have step : ∀ a b c : A, (2 : ℕ) • (a * B h (B b c)) = B (h * a) (B b c) + B h (a * B b c) :=
    fun a b c ↦ by have htl := hB.transposedLeibniz h (B b c) a; rwa [mul_comm a h] at htl
  calc -((2 : ℕ) • (B h x * B y z + B h y * B z x + B h z * B x y))
      = (2 : ℕ) • (x * B h (B y z) + y * B h (B z x) + z * B h (B x y)) := by rw [hlhs, smul_neg]
    _ = (B (h * x) (B y z) + B (h * y) (B z x) + B (h * z) (B x y)) +
          B h (x * B y z + y * B z x + z * B x y) := by
        rw [smul_add, smul_add, step x y z, step y z x, step z x y]; simp only [map_add]; abel
    _ = B (h * x) (B y z) + B (h * y) (B z x) + B (h * z) (B x y) := by
        rw [hB.cyclic_mul_apply x y z, map_zero, add_zero]

/-- **Bai--Bai--Guo--Wu rescaled Jacobi identity**:
`B (h * B x y) z + B (h * B y z) x + B (h * B z x) y = 0`. -/
theorem IsTransposedPoissonBracket.cyclic_bracket_mul_left [Invertible (2 : R)]
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsTransposedPoissonBracket) (h x y z : A) :
    B (h * B x y) z + B (h * B y z) x + B (h * B z x) y = 0 := by
  apply eq_zero_of_two_nsmul_eq_zero R; rw [two_nsmul]
  calc (B (h * B x y) z + B (h * B y z) x + B (h * B z x) y) +
        (B (h * B x y) z + B (h * B y z) x + B (h * B z x) y)
      = (B (h * B x y) z + B (h * B y z) x + B (h * B z x) y) +
          (B (h * x) (B y z) + B (h * y) (B z x) + B (h * z) (B x y)) := by
        rw [← hB.cyclic_bracket_mul_left_eq_homLie_jacobi h x y z]
    _ = 0 := by rw [← hB.two_nsmul_cyclic_mul_bracket_eq h x y z,
        ← hB.neg_two_nsmul_cyclic_mul_bracket_eq h x y z, add_neg_cancel]

/-- **Bai--Bai--Guo--Wu Hom-Lie Jacobi identity**:
`B (h * x) (B y z) + B (h * y) (B z x) + B (h * z) (B x y) = 0`. -/
theorem IsTransposedPoissonBracket.homLie_jacobi [Invertible (2 : R)]
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsTransposedPoissonBracket) (h x y z : A) :
    B (h * x) (B y z) + B (h * y) (B z x) + B (h * z) (B x y) = 0 := by
  rw [← hB.cyclic_bracket_mul_left_eq_homLie_jacobi h x y z]
  exact hB.cyclic_bracket_mul_left h x y z

/-- **Bai--Bai--Guo--Wu quadratic cyclic identity**:
`B h x * B y z + B h y * B z x + B h z * B x y = 0`. -/
theorem IsTransposedPoissonBracket.cyclic_mul_bracket [Invertible (2 : R)]
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsTransposedPoissonBracket) (h x y z : A) :
    B h x * B y z + B h y * B z x + B h z * B x y = 0 := by
  apply eq_zero_of_two_nsmul_eq_zero R
  rw [hB.two_nsmul_cyclic_mul_bracket_eq h x y z]
  exact hB.cyclic_bracket_mul_left h x y z

/-- Rescaling a transposed Poisson bracket by any `h : A` yields a transposed Poisson bracket. -/
theorem IsTransposedPoissonBracket.rescaleBracket [SMulCommClass R A A] [Invertible (2 : R)]
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsTransposedPoissonBracket) (h : A) :
    (B.rescaleBracket h).IsTransposedPoissonBracket := by
  refine ⟨⟨fun x ↦ by simp [hB.apply_self x], fun x y z ↦ ?_⟩, fun x y z ↦ ?_⟩
  · simp only [cyclicSum_apply, rescaleBracket_apply]
    rw [hB.skew x (h * B y z), hB.skew y (h * B z x), hB.skew z (h * B x y)]; simp only [mul_neg]
    calc -(h * B (h * B y z) x) + -(h * B (h * B z x) y) + -(h * B (h * B x y) z)
        = -(h * (B (h * B x y) z + B (h * B y z) x + B (h * B z x) y)) := by
          simp only [mul_add]; abel
      _ = 0 := by rw [hB.cyclic_bracket_mul_left h x y z, mul_zero, neg_zero]
  · simp only [rescaleBracket_apply]
    rw [mul_left_comm z h (B x y), ← mul_add, ← hB.transposedLeibniz x y z, two_nsmul, two_nsmul,
      mul_add]

/-- **Non-unital orthogonality with Poisson brackets**: when `2` is invertible in `R`, `B`
satisfies both the right Leibniz rule and `IsTransposedPoissonBracket` iff `B` is a Lie bracket
with `x * B y z = 0` and `B (x * y) z = 0` for all `x, y, z : A`. -/
theorem rightLeibniz_and_isTransposedPoissonBracket_iff [Invertible (2 : R)]
    (B : A →ₗ[R] A →ₗ[R] A) :
    ((∀ x y z : A, B x (y * z) = B x y * z + y * B x z) ∧ B.IsTransposedPoissonBracket) ↔
      B.IsLieBracket ∧ ∀ x y z : A, x * B y z = 0 ∧ B (x * y) z = 0 := by
  constructor
  · rintro ⟨hR, hTP⟩
    refine ⟨hTP.isLieBracket, fun x y z ↦ ?_⟩
    have hL : ∀ a b c : A, B (a * b) c = a * B b c + b * B a c := fun a b c ↦ by
      rw [hTP.skew (a * b) c, hR c a b, hTP.skew c a, hTP.skew c b, neg_mul, mul_neg,
        mul_comm (B a c) b]; abel
    have hsymm : ∀ a b c : A, a * B b c = b * B a c := fun a b c ↦ by
      have htl := hTP.transposedLeibniz a b c
      rw [hL c a b, hR a c b, two_nsmul, mul_comm (B a c) b, hTP.skew c b, mul_neg] at htl
      exact sub_eq_zero.mp (by rw [← sub_eq_zero.mpr htl.symm]; abel) |>.symm
    have hmul : ∀ a b c : A, a * B b c = 0 := fun a b c ↦ by
      have hcyc := hTP.cyclic_mul_apply b c a
      rw [hTP.skew a b, mul_neg, hsymm c b a] at hcyc
      have hre : b * B c a + -(b * B c a) + a * B b c = a * B b c := by abel
      rwa [hre] at hcyc
    exact ⟨hmul x y z, by rw [hL x y z, hmul x y z, hmul y x z, add_zero]⟩
  · rintro ⟨hLie, h0⟩
    refine ⟨fun x y z ↦ ?_, hLie, fun x y z ↦ ?_⟩
    · rw [hLie.skew (y * z) x, (h0 y z x).2, neg_zero, mul_comm (B x y) z, (h0 z x y).1,
        (h0 y x z).1, add_zero]
    · rw [(h0 z x y).1, smul_zero, (h0 z x y).2, hLie.skew (z * y) x, (h0 z y x).2, neg_zero,
        add_zero]

/-- **Hertling--Manin characterization of the transposed Leibniz rule** (characteristic-free):
for any Lie bracket `B`, `B.IsTransposedLeibniz` holds iff
`P_x(z, y) - P_y(z, x) = x * B y z - y * B x z` for all `x, y, z : A`. -/
theorem IsLieBracket.isTransposedLeibniz_iff_hertlingManinDefect {B : A →ₗ[R] A →ₗ[R] A}
    (hLie : B.IsLieBracket) :
    B.IsTransposedLeibniz ↔ ∀ x y z : A,
      B.hertlingManinDefect x z y - B.hertlingManinDefect y z x = x * B y z - y * B x z := by
  simp only [isTransposedLeibniz_iff, hertlingManinDefect_apply]
  refine forall₃_congr fun x y z ↦ ?_
  have hrel : (B x (z * y) - B x z * y - z * B x y) - (B y (z * x) - B y z * x - z * B y x) -
      (x * B y z - y * B x z) = (B (z * x) y + B x (z * y)) - (2 : ℕ) • (z * B x y) := by
    rw [hLie.skew (z * x) y, hLie.skew x y, mul_neg, mul_comm (B x z) y, mul_comm (B y z) x,
      two_nsmul]; abel
  exact ⟨fun h ↦ sub_eq_zero.mp (by rw [hrel, h, sub_self]),
    fun h ↦ (sub_eq_zero.mp (by rw [← hrel, h, sub_self])).symm⟩

/-- Every transposed Poisson algebra over a commutative ring with invertible `2` is an
$F$-manifold algebra (even without a unit). -/
theorem IsTransposedPoissonBracket.isFManifoldAlgebra [Invertible (2 : R)]
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsTransposedPoissonBracket) : B.IsFManifoldAlgebra := by
  refine ⟨hB.isLieBracket, fun x y z w ↦ sub_eq_zero.mp ?_⟩
  apply eq_zero_of_two_nsmul_eq_zero R; apply eq_zero_of_two_nsmul_eq_zero R
  have hp1 : (2 : ℕ) • (B (x * y) (z * w) - x * B y (z * w) - y * B x (z * w)) =
      -(B y (x * (z * w)) + B x (y * (z * w))) := by
    have h2 := hB.transposedLeibniz x (z * w) y; rw [mul_comm y x] at h2
    rw [smul_sub, smul_sub, hB.transposedLeibniz y (z * w) x, h2, two_nsmul]; abel
  have hp2 : ∀ s t : A, (2 : ℕ) • (s * (-B (x * y) t + x * B y t + y * B x t)) =
      s * B y (x * t) + s * B x (y * t) := fun s t ↦ by
    have h2 := hB.transposedLeibniz x t y; rw [mul_comm y x] at h2
    have hsum : (2 : ℕ) • (x * B y t + y * B x t - B (x * y) t) = B y (x * t) + B x (y * t) := by
      rw [smul_sub, smul_add, hB.transposedLeibniz y t x, h2, two_nsmul]; abel
    calc (2 : ℕ) • (s * (-B (x * y) t + x * B y t + y * B x t))
        = s * ((2 : ℕ) • (x * B y t + y * B x t - B (x * y) t)) := by
          simp only [two_nsmul, mul_add, mul_sub, mul_neg]; abel
      _ = s * B y (x * t) + s * B x (y * t) := by rw [hsum, mul_add]
  have hpair : ∀ a b : A, (2 : ℕ) • (w * B a (b * z) + z * B a (b * w)) =
      (2 : ℕ) • (w * z * B a b) + (2 : ℕ) • B a (b * (z * w)) := fun a b ↦ by
    have hbwz : w * (b * z) = b * (z * w) := by rw [mul_comm w (b * z), mul_assoc, mul_comm z w]
    rw [smul_add, hB.transposedLeibniz a (b * z) w, hB.transposedLeibniz a (b * w) z, hbwz,
      mul_left_comm z b w, mul_comm w a, mul_comm z a]
    calc B (a * w) (b * z) + B a (b * (z * w)) + (B (a * z) (b * w) + B a (b * (z * w)))
        = (B (a * w) (b * z) + B (a * z) (b * w)) + (2 : ℕ) • B a (b * (z * w)) := by
          rw [two_nsmul]; abel
      _ = (2 : ℕ) • (w * z * B a b) + (2 : ℕ) • B a (b * (z * w)) := by
          rw [hB.mixed_mul_bracket a b w z]
  have hdecomp : B.hertlingManinDefect (x * y) z w -
      (x * B.hertlingManinDefect y z w + y * B.hertlingManinDefect x z w) =
      (B (x * y) (z * w) - x * B y (z * w) - y * B x (z * w)) +
        w * (-B (x * y) z + x * B y z + y * B x z) +
        z * (-B (x * y) w + x * B y w + y * B x w) := by
    simp only [hertlingManinDefect_apply, mul_sub, mul_add, mul_neg]
    rw [mul_comm (B (x * y) z) w, mul_comm (B y z) w, mul_comm (B x z) w,
      mul_left_comm x w (B y z), mul_left_comm y w (B x z), mul_left_comm x z (B y w),
      mul_left_comm y z (B x w)]; abel
  have hstep1 : (2 : ℕ) • (B.hertlingManinDefect (x * y) z w -
      (x * B.hertlingManinDefect y z w + y * B.hertlingManinDefect x z w)) =
      -(B y (x * (z * w)) + B x (y * (z * w))) +
        (w * B y (x * z) + z * B y (x * w)) + (w * B x (y * z) + z * B x (y * w)) := by
    rw [hdecomp, smul_add, smul_add, hp1, hp2 w z, hp2 z w]; abel
  rw [hstep1, smul_add, smul_add, smul_neg, smul_add, hpair y x, hpair x y, hB.skew y x, mul_neg,
    smul_neg]; abel
end Identities
end NonUnitalDefs

/-! ### 3. Unital Derivations, Classification Bijection, Tensor Closure, and Poisson Comparison -/

section UnitalTheory
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Every ordinary Poisson bracket has vanishing Hertling--Manin defect tensor. -/
theorem IsPoissonBracket.hertlingManinDefect_eq_zero {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsPoissonBracket) (x y z : A) : B.hertlingManinDefect x y z = 0 := by
  rw [hertlingManinDefect_apply, hB.leibniz_right x y z]; abel

/-- Every Poisson bracket on a commutative `R`-algebra satisfies `LinearMap.IsLieBracket`. -/
theorem IsPoissonBracket.isLieBracket {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsPoissonBracket) :
    B.IsLieBracket := ⟨hB.apply_self, hB.jacobi⟩

/-- Every Poisson algebra is an $F$-manifold algebra (characteristic-free). -/
theorem IsPoissonBracket.isFManifoldAlgebra {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsPoissonBracket) :
    B.IsFManifoldAlgebra :=
  ⟨hB.isLieBracket, fun _ _ _ _ ↦ by simp only [hB.hertlingManinDefect_eq_zero, mul_zero, add_zero]⟩

/-- **Unital orthogonality with Poisson brackets**: over a unital commutative `R`-algebra `A` with
invertible `2`, `B` is both a Poisson and a transposed Poisson bracket iff `B = 0`. -/
theorem isPoissonBracket_and_isTransposedPoissonBracket_iff [Invertible (2 : R)]
    (B : A →ₗ[R] A →ₗ[R] A) :
    B.IsPoissonBracket ∧ B.IsTransposedPoissonBracket ↔ B = 0 := by
  refine ⟨fun ⟨hP, hTP⟩ ↦ ?_, fun h ↦ h ▸ ⟨isPoissonBracket_zero, isTransposedPoissonBracket_zero⟩⟩
  have h0 := (rightLeibniz_and_isTransposedPoissonBracket_iff B).mp ⟨hP.leibniz_right, hTP⟩
  ext x y; simpa using (h0.2 1 x y).1
end UnitalTheory
end LinearMap

namespace Derivation
section TransposedBracket
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Every `Derivation R A A` is a multiplicative derivation as an `R`-linear map. -/
theorem isMulDerivation (D : Derivation R A A) : D.toLinearMap.IsMulDerivation := fun x y ↦ by
  simp [smul_eq_mul]

/-- The pre-Lie-com product `x * y = x * D y` attached to `D : Derivation R A A`. -/
def transposedPreLie (D : Derivation R A A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.wronskianPreLie D.toLinearMap

/-- Definitional unfolding of `Derivation.transposedPreLie`. -/
theorem transposedPreLie_def (D : Derivation R A A) :
    D.transposedPreLie = LinearMap.wronskianPreLie D.toLinearMap := rfl

/-- Pointwise evaluation `D.transposedPreLie x y = x * D y`. -/
@[simp, grind =] theorem transposedPreLie_apply (D : Derivation R A A) (x y : A) :
    D.transposedPreLie x y = x * D y := rfl

/-- For every `D : Derivation R A A`, `D.transposedPreLie` is a pre-Lie-com product on `A`. -/
theorem isPreLieCom_transposedPreLie (D : Derivation R A A) : D.transposedPreLie.IsPreLieCom :=
  D.isMulDerivation.isPreLieCom_wronskianPreLie

/-- The Wronskian transposed Poisson bracket `[x, y]_D = x * D y - y * D x` attached to `D`. -/
def transposedBracket (D : Derivation R A A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.wronskianBracket D.toLinearMap

/-- Definitional unfolding of `Derivation.transposedBracket`. -/
theorem transposedBracket_def (D : Derivation R A A) :
    D.transposedBracket = LinearMap.wronskianBracket D.toLinearMap := rfl

/-- Pointwise evaluation `D.transposedBracket x y = x * D y - y * D x`. -/
@[simp, grind =] theorem transposedBracket_apply (D : Derivation R A A) (x y : A) :
    D.transposedBracket x y = x * D y - y * D x := rfl

/-- The commutator of `D.transposedPreLie` equals `D.transposedBracket`. -/
@[simp, grind =] theorem commBracket_transposedPreLie (D : Derivation R A A) :
    LinearMap.commBracket D.transposedPreLie = D.transposedBracket := rfl

/-- Evaluating `D.transposedBracket` at `1` recovers `D`. -/
@[grind =] theorem transposedBracket_one_left (D : Derivation R A A) (x : A) :
    D.transposedBracket 1 x = D x := by simp [transposedBracket_apply]

/-- `D.transposedBracket` is a transposed Poisson bracket on `A` in arbitrary characteristic. -/
theorem isTransposedPoissonBracket_transposedBracket (D : Derivation R A A) :
    D.transposedBracket.IsTransposedPoissonBracket :=
  D.isMulDerivation.isTransposedPoissonBracket_wronskianBracket

/-- `Derivation.transposedBracket` preserves `0`. -/
@[simp, grind =] theorem transposedBracket_zero : (0 : Derivation R A A).transposedBracket = 0 := by
  ext x y; simp

/-- `Derivation.transposedBracket` preserves addition of derivations. -/
theorem transposedBracket_add (D₁ D₂ : Derivation R A A) :
    (D₁ + D₂).transposedBracket = D₁.transposedBracket + D₂.transposedBracket := by
  ext x y; simp only [transposedBracket_apply, add_apply, LinearMap.add_apply, mul_add]; abel

/-- `Derivation.transposedBracket` preserves `R`-scalar multiplication. -/
theorem transposedBracket_smul (r : R) (D : Derivation R A A) :
    (r • D).transposedBracket = r • D.transposedBracket := by
  ext x y
  simp only [transposedBracket_apply, smul_apply, LinearMap.smul_apply, mul_smul_comm, smul_sub]
end TransposedBracket
end Derivation

namespace LinearMap
section UnitalClassification
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Invertible (2 : R)]

/-- On a unital commutative `R`-algebra `A` with invertible `2`, any skew-symmetric `R`-bilinear
map `B` satisfying `IsTransposedLeibniz` determines a derivation `x ↦ B 1 x`. -/
def IsTransposedLeibniz.derivationAtOne {B : A →ₗ[R] A →ₗ[R] A} (hTL : B.IsTransposedLeibniz)
    (hskew : ∀ x y : A, B x y = -B y x) : Derivation R A A where
  toLinearMap := B 1
  map_one_eq_zero' := by
    apply eq_zero_of_two_nsmul_eq_zero R; rw [two_nsmul]
    conv_rhs => rw [← add_neg_cancel (B 1 1)]
    rw [← hskew 1 1]
  leibniz' x y := by
    simp only [smul_eq_mul]
    have hxy := hTL 1 y x; have hyx := hTL 1 x y; rw [mul_one] at hxy hyx
    have hsum : (2 : ℕ) • (x * B 1 y + y * B 1 x - B 1 (x * y)) = 0 := by
      rw [smul_sub, smul_add, hxy, hyx, mul_comm y x, hskew y x, two_nsmul]; abel
    rw [← sub_eq_zero.mp (eq_zero_of_two_nsmul_eq_zero R hsum), add_comm]

/-- Definitional characterization of `IsTransposedLeibniz.derivationAtOne`. -/
theorem IsTransposedLeibniz.derivationAtOne_def {B : A →ₗ[R] A →ₗ[R] A}
    (hTL : B.IsTransposedLeibniz) (hskew : ∀ x y : A, B x y = -B y x) :
    (hTL.derivationAtOne hskew).toLinearMap = B 1 := rfl

/-- Pointwise evaluation `hTL.derivationAtOne hskew x = B 1 x`. -/
@[simp, grind =] theorem IsTransposedLeibniz.derivationAtOne_apply {B : A →ₗ[R] A →ₗ[R] A}
    (hTL : B.IsTransposedLeibniz) (hskew : ∀ x y : A, B x y = -B y x) (x : A) :
    hTL.derivationAtOne hskew x = B 1 x := rfl

/-- **Unital Wronskian representation**: on a unital commutative `R`-algebra with invertible `2`,
every skew-symmetric `B` satisfying `IsTransposedLeibniz` equals the Wronskian bracket of `B 1`. -/
theorem IsTransposedLeibniz.eq_transposedBracket_derivationAtOne {B : A →ₗ[R] A →ₗ[R] A}
    (hTL : B.IsTransposedLeibniz) (hskew : ∀ x y : A, B x y = -B y x) :
    B = (hTL.derivationAtOne hskew).transposedBracket := by
  ext x y
  have h1 := hTL 1 y x; rw [mul_one] at h1
  have hleib := (hTL.derivationAtOne hskew).leibniz x y
  simp only [derivationAtOne_apply, smul_eq_mul] at hleib
  rw [Derivation.transposedBracket_apply, derivationAtOne_apply, derivationAtOne_apply]
  have h2 : B x y + B 1 (x * y) = (2 : ℕ) • (x * B 1 y) := h1.symm
  rw [hleib, two_nsmul] at h2
  calc B x y = (B x y + (x * B 1 y + y * B 1 x)) - (x * B 1 y + y * B 1 x) := by abel
    _ = x * B 1 y - y * B 1 x := by rw [h2]; abel

/-- **Automatic Jacobi over unital algebras**: when `A` is unital and `2` is invertible in `R`,
skew-symmetry plus `IsTransposedLeibniz` implies `IsTransposedPoissonBracket`. -/
theorem isTransposedPoissonBracket_of_skew_of_isTransposedLeibniz {B : A →ₗ[R] A →ₗ[R] A}
    (hskew : ∀ x y : A, B x y = -B y x) (hTL : B.IsTransposedLeibniz) :
    B.IsTransposedPoissonBracket := by
  rw [hTL.eq_transposedBracket_derivationAtOne hskew]
  exact (hTL.derivationAtOne hskew).isTransposedPoissonBracket_transposedBracket

/-- Over a unital commutative `R`-algebra with invertible `2`, `IsTransposedPoissonBracket` is
equivalent to skew-symmetry plus `IsTransposedLeibniz` (Jacobi is automatic). -/
theorem isTransposedPoissonBracket_iff_skew_and_isTransposedLeibniz (B : A →ₗ[R] A →ₗ[R] A) :
    B.IsTransposedPoissonBracket ↔ (∀ x y : A, B x y = -B y x) ∧ B.IsTransposedLeibniz :=
  ⟨fun hB ↦ ⟨hB.skew, hB.2⟩,
    fun ⟨hskew, hTL⟩ ↦ isTransposedPoissonBracket_of_skew_of_isTransposedLeibniz hskew hTL⟩

variable (R A) in
/-- The `R`-submodule of transposed Poisson brackets on a unital commutative `R`-algebra `A` when
`2` is invertible in `R`. -/
def transposedPoissonSubmodule : Submodule R (A →ₗ[R] A →ₗ[R] A) where
  carrier := {B | B.IsTransposedPoissonBracket}
  zero_mem' := isTransposedPoissonBracket_zero
  add_mem' {B₁ B₂} h₁ h₂ := by
    rw [h₁.2.eq_transposedBracket_derivationAtOne h₁.skew,
      h₂.2.eq_transposedBracket_derivationAtOne h₂.skew, ← Derivation.transposedBracket_add]
    exact Derivation.isTransposedPoissonBracket_transposedBracket _
  smul_mem' r _ hB := hB.smul r

/-- Definitional carrier equality for `LinearMap.transposedPoissonSubmodule`. -/
theorem transposedPoissonSubmodule_def :
    (transposedPoissonSubmodule R A : Set (A →ₗ[R] A →ₗ[R] A)) =
      {B | B.IsTransposedPoissonBracket} := rfl

/-- Membership in `LinearMap.transposedPoissonSubmodule R A` iff `IsTransposedPoissonBracket`. -/
@[simp, grind =] theorem mem_transposedPoissonSubmodule_iff {B : A →ₗ[R] A →ₗ[R] A} :
    B ∈ transposedPoissonSubmodule R A ↔ B.IsTransposedPoissonBracket := Iff.rfl
end UnitalClassification
end LinearMap

namespace Derivation
section UnitalBijection
variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Invertible (2 : R)]

/-- **Unital transposed Poisson classification**: when `2` is invertible in `R`, sending
`D : Derivation R A A` to `D.transposedBracket` is an `R`-linear isomorphism onto
`LinearMap.transposedPoissonSubmodule R A`, with inverse `B ↦ B 1`. -/
def transposedBracketEquiv : Derivation R A A ≃ₗ[R] LinearMap.transposedPoissonSubmodule R A where
  toFun D := ⟨D.transposedBracket, D.isTransposedPoissonBracket_transposedBracket⟩
  map_add' D₁ D₂ := Subtype.ext (transposedBracket_add D₁ D₂)
  map_smul' r D := Subtype.ext (transposedBracket_smul r D)
  invFun B := B.property.2.derivationAtOne B.property.skew
  left_inv D := by ext x; simp
  right_inv B := Subtype.ext
      (B.property.2.eq_transposedBracket_derivationAtOne B.property.skew).symm

/-- Definitional evaluation of `Derivation.transposedBracketEquiv`. -/
theorem transposedBracketEquiv_def (D : Derivation R A A) :
    transposedBracketEquiv R A D =
      ⟨D.transposedBracket, D.isTransposedPoissonBracket_transposedBracket⟩ := rfl

/-- Underlying bilinear map of `transposedBracketEquiv R A D`. -/
@[simp, grind =] theorem coe_transposedBracketEquiv_apply (D : Derivation R A A) :
    (transposedBracketEquiv R A D : A →ₗ[R] A →ₗ[R] A) = D.transposedBracket := rfl

/-- Pointwise evaluation of `(transposedBracketEquiv R A).symm B` recovers `B 1 x`. -/
@[simp, grind =] theorem transposedBracketEquiv_symm_apply_apply
    (B : LinearMap.transposedPoissonSubmodule R A) (x : A) :
    (transposedBracketEquiv R A).symm B x = (B : A →ₗ[R] A →ₗ[R] A) 1 x := rfl
end UnitalBijection

section TensorDerivation
variable {R A₁ A₂ : Type*} [CommRing R] [CommRing A₁] [Algebra R A₁] [CommRing A₂] [Algebra R A₂]

/-- The tensor sum derivation `D₁ ⊗ id + id ⊗ D₂` on `A₁ ⊗[R] A₂`. -/
noncomputable def tensorAdd (D₁ : Derivation R A₁ A₁) (D₂ : Derivation R A₂ A₂) :
    Derivation R (A₁ ⊗[R] A₂) (A₁ ⊗[R] A₂) where
  toLinearMap :=
    TensorProduct.map D₁.toLinearMap LinearMap.id + TensorProduct.map LinearMap.id D₂.toLinearMap
  map_one_eq_zero' := by
    change TensorProduct.map D₁.toLinearMap LinearMap.id (1 ⊗ₜ[R] 1) +
      TensorProduct.map LinearMap.id D₂.toLinearMap (1 ⊗ₜ[R] 1) = 0; simp
  leibniz' x y := by
    simp only [smul_eq_mul]
    refine TensorProduct.inductionOn x (fun x₁ x₂ ↦ ?_) (fun _ _ hu hv ↦ by
      simp only [add_mul, map_add, mul_add, hu, hv]; abel)
    refine TensorProduct.inductionOn y (fun y₁ y₂ ↦ ?_) (fun _ _ hu hv ↦ by
      simp only [mul_add, map_add, add_mul, hu, hv]; abel)
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, coeFn_coe, D₁.leibniz, D₂.leibniz, smul_eq_mul,
      mul_add, TensorProduct.add_tmul, TensorProduct.tmul_add, mul_comm y₂ x₂, mul_comm y₁ x₁]; abel

/-- Definitional underlying linear map of `Derivation.tensorAdd`. -/
theorem tensorAdd_def (D₁ : Derivation R A₁ A₁) (D₂ : Derivation R A₂ A₂) :
    (D₁.tensorAdd D₂).toLinearMap = TensorProduct.map D₁.toLinearMap LinearMap.id +
      TensorProduct.map LinearMap.id D₂.toLinearMap := rfl

/-- Evaluation of `Derivation.tensorAdd` on a pure tensor `x₁ ⊗ₜ x₂`. -/
@[simp, grind =] theorem tensorAdd_tmul (D₁ : Derivation R A₁ A₁) (D₂ : Derivation R A₂ A₂)
    (x₁ : A₁) (x₂ : A₂) :
    D₁.tensorAdd D₂ (x₁ ⊗ₜ[R] x₂) = D₁ x₁ ⊗ₜ[R] x₂ + x₁ ⊗ₜ[R] D₂ x₂ := rfl
end TensorDerivation
end Derivation

namespace LinearMap
section TensorClosure
variable {R A₁ A₂ : Type*} [CommRing R] [CommRing A₁] [Algebra R A₁] [CommRing A₂] [Algebra R A₂]

/-- The tensor product bracket on `A₁ ⊗[R] A₂` sending `(x₁ ⊗ₜ x₂, y₁ ⊗ₜ y₂)` to
`B₁ x₁ y₁ ⊗ₜ (x₂ * y₂) + (x₁ * y₁) ⊗ₜ B₂ x₂ y₂`. -/
noncomputable def tensorTransposedBracket
    (B₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (B₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) :=
  TensorProduct.lift
      ((TensorProduct.mapBilinear (RingHom.id R) A₁ A₂ A₁ A₂).compl₁₂ B₁ (LinearMap.mul R A₂)) +
    TensorProduct.lift
      ((TensorProduct.mapBilinear (RingHom.id R) A₁ A₂ A₁ A₂).compl₁₂ (LinearMap.mul R A₁) B₂)

/-- Definitional unfolding of `LinearMap.tensorTransposedBracket`. -/
theorem tensorTransposedBracket_def (B₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (B₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    tensorTransposedBracket B₁ B₂ =
      TensorProduct.lift
          ((TensorProduct.mapBilinear (RingHom.id R) A₁ A₂ A₁ A₂).compl₁₂ B₁ (LinearMap.mul R A₂)) +
        TensorProduct.lift
          ((TensorProduct.mapBilinear (RingHom.id R) A₁ A₂ A₁ A₂).compl₁₂
            (LinearMap.mul R A₁) B₂) := rfl

/-- Evaluation of `LinearMap.tensorTransposedBracket` on pure tensors. -/
@[simp, grind =] theorem tensorTransposedBracket_tmul
    (B₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (B₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (x₁ y₁ : A₁) (x₂ y₂ : A₂) :
    tensorTransposedBracket B₁ B₂ (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) =
      B₁ x₁ y₁ ⊗ₜ[R] (x₂ * y₂) + (x₁ * y₁) ⊗ₜ[R] B₂ x₂ y₂ := rfl

/-- Tensor product of Wronskian brackets equals `(D₁.tensorAdd D₂).transposedBracket`. -/
theorem tensorTransposedBracket_transposedBracket
    (D₁ : Derivation R A₁ A₁) (D₂ : Derivation R A₂ A₂) :
    tensorTransposedBracket D₁.transposedBracket D₂.transposedBracket =
      (D₁.tensorAdd D₂).transposedBracket := by
  refine TensorProduct.ext' fun x₁ x₂ ↦ TensorProduct.ext' fun y₁ y₂ ↦ ?_
  simp only [tensorTransposedBracket_tmul, Derivation.transposedBracket_apply,
    Derivation.tensorAdd_tmul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub, mul_comm y₂ x₂, mul_comm y₁ x₁]; abel

/-- **Tensor product closure**: over a commutative ring with invertible `2`, the tensor product of
two unital commutative transposed Poisson `R`-algebras is again a transposed Poisson `R`-algebra. -/
theorem IsTransposedPoissonBracket.tensorTransposedBracket [Invertible (2 : R)]
    {B₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {B₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂}
    (h₁ : B₁.IsTransposedPoissonBracket) (h₂ : B₂.IsTransposedPoissonBracket) :
    (LinearMap.tensorTransposedBracket B₁ B₂).IsTransposedPoissonBracket := by
  rw [h₁.2.eq_transposedBracket_derivationAtOne h₁.skew,
    h₂.2.eq_transposedBracket_derivationAtOne h₂.skew, tensorTransposedBracket_transposedBracket]
  exact Derivation.isTransposedPoissonBracket_transposedBracket _
end TensorClosure
end LinearMap

/-! ### 4. `[Nontrivial R]` Positive and Negative Separation Witnesses -/

section SeparationWitnesses
namespace Polynomial
variable (R : Type*) [CommRing R]

/-- On `R[X]`, `(Polynomial.derivative').transposedBracket` is a transposed Poisson bracket. -/
theorem isTransposedPoissonBracket_transposedBracket_derivative' :
    (Polynomial.derivative' (R := R)).transposedBracket.IsTransposedPoissonBracket :=
  Derivation.isTransposedPoissonBracket_transposedBracket _

/-- On `R[X]` with `[Invertible (2 : R)]`, `(Polynomial.derivative').transposedBracket` defines an
$F$-manifold algebra structure. -/
theorem isFManifoldAlgebra_transposedBracket_derivative' [Invertible (2 : R)] :
    (Polynomial.derivative' (R := R)).transposedBracket.IsFManifoldAlgebra :=
  (isTransposedPoissonBracket_transposedBracket_derivative' R).isFManifoldAlgebra

/-- On `R[X]`, `Polynomial.derivative'.transposedPreLie` is a pre-Lie-com product. -/
theorem isPreLieCom_transposedPreLie_derivative' :
    (Polynomial.derivative' (R := R)).transposedPreLie.IsPreLieCom :=
  Derivation.isPreLieCom_transposedPreLie _

variable [Nontrivial R]

/-- Positive witness: over `[Nontrivial R]`, `Polynomial.derivative'.toLinearMap` is nonzero. -/
theorem derivative'_toLinearMap_ne_zero :
    (Polynomial.derivative' (R := R)).toLinearMap ≠ 0 := fun h ↦ by
  have hx := LinearMap.congr_fun h (Polynomial.X : R[X]); simp at hx

/-- Positive witness: over `[Nontrivial R]`, `(Polynomial.derivative').transposedBracket ≠ 0`. -/
theorem transposedBracket_derivative'_ne_zero :
    (Polynomial.derivative' (R := R)).transposedBracket ≠ 0 := fun h ↦ by
  have h1X : (Polynomial.derivative' (R := R)).transposedBracket 1 Polynomial.X = 0 := by
    rw [h]; rfl
  simp at h1X

/-- Positive witness: over `[Nontrivial R]`, `(Polynomial.derivative').transposedPreLie ≠ 0`. -/
theorem transposedPreLie_derivative'_ne_zero :
    (Polynomial.derivative' (R := R)).transposedPreLie ≠ 0 := fun h ↦ by
  have h1X : (Polynomial.derivative' (R := R)).transposedPreLie 1 Polynomial.X = 0 := by
    rw [h]; rfl
  simp at h1X

/-- Over `[Nontrivial R]` with `[Invertible (2 : R)]`, `(Polynomial.derivative').transposedBracket`
is not an ordinary Poisson bracket. -/
theorem not_isPoissonBracket_transposedBracket_derivative' [Invertible (2 : R)] :
    ¬ (Polynomial.derivative' (R := R)).transposedBracket.IsPoissonBracket := fun hP ↦
  transposedBracket_derivative'_ne_zero R
    ((LinearMap.isPoissonBracket_and_isTransposedPoissonBracket_iff _).mp
      ⟨hP, isTransposedPoissonBracket_transposedBracket_derivative' R⟩)
end Polynomial

namespace SymmetricAlgebra
variable (R : Type*) [CommRing R]

/-- The Lie--Poisson bracket on `SymmetricAlgebra R (TauCeti.heisenberg R)` is an $F$-manifold
algebra structure. -/
theorem isFManifoldAlgebra_liePoissonBracket_heisenberg :
    (liePoissonBracket R (TauCeti.heisenberg R)).IsFManifoldAlgebra :=
  isPoissonBracket_liePoissonBracket.isFManifoldAlgebra

/-- Negative separation witness: over `[Nontrivial R]` with `[Invertible (2 : R)]`, the
Lie--Poisson bracket on `SymmetricAlgebra R (TauCeti.heisenberg R)` fails
`IsTransposedPoissonBracket`. -/
theorem not_isTransposedPoissonBracket_liePoissonBracket_heisenberg
    [Nontrivial R] [Invertible (2 : R)] :
    ¬ (liePoissonBracket R (TauCeti.heisenberg R)).IsTransposedPoissonBracket := fun hTP ↦
  liePoissonBracket_heisenberg_ne_zero R
    ((LinearMap.isPoissonBracket_and_isTransposedPoissonBracket_iff _).mp
      ⟨isPoissonBracket_liePoissonBracket, hTP⟩)

/-- Negative separation witness: over `[Nontrivial R]` with `[Invertible (2 : R)]`, the
Lie--Poisson bracket on `SymmetricAlgebra R (TauCeti.heisenberg R)` fails `IsTransposedLeibniz`. -/
theorem not_isTransposedLeibniz_liePoissonBracket_heisenberg
    [Nontrivial R] [Invertible (2 : R)] :
    ¬ (liePoissonBracket R (TauCeti.heisenberg R)).IsTransposedLeibniz := fun hTL ↦
  not_isTransposedPoissonBracket_liePoissonBracket_heisenberg R
    ⟨isPoissonBracket_liePoissonBracket.isLieBracket, hTL⟩
end SymmetricAlgebra

namespace LinearMap
variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Negative witness: over `[Nontrivial R]`, `LinearMap.id : R →ₗ[R] R` fails `IsMulDerivation`. -/
theorem not_isMulDerivation_id : ¬ (LinearMap.id : R →ₗ[R] R).IsMulDerivation := by
  intro h; have h1 := h 1 1; simp only [LinearMap.id_apply, mul_one] at h1
  exact one_ne_zero (by linear_combination -h1)

/-- Negative witness: over `[Nontrivial R]`, `LinearMap.mul R R` fails `IsPreLieCom`. -/
theorem not_isPreLieCom_mul : ¬ (LinearMap.mul R R).IsPreLieCom := by
  intro h; have h1 := h.2 1 1 1; simp only [LinearMap.mul_apply', mul_one] at h1
  exact one_ne_zero (by linear_combination -h1)

/-- Negative witness: over `[Nontrivial R]`, `LinearMap.mul R R` fails `IsFManifoldAlgebra`. -/
theorem not_isFManifoldAlgebra_mul : ¬ (LinearMap.mul R R).IsFManifoldAlgebra := fun h ↦
  one_ne_zero (α := R) (by simpa using h.1.1 1)
end LinearMap
end SeparationWitnesses
