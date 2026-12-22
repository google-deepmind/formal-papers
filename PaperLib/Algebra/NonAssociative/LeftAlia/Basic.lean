module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.Algebra.Lie.YangBaxter
public import PaperLib.Algebra.NonAssociative.Leibniz.Right

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Left-Alia Algebras, Basic Properties, Twisted Derivations, and Lie Triple Systems

This module defines left-Alia (left anti-Lie-admissible) and right-Alia algebras over an arbitrary
commutative ring `R`, develops their symmetric Jacobi operator and multiplication operators, proves
the fundamental examples and characterizations (Lie algebras, commutative operations, opposite
duality with right-Alia algebras, special left-Alia brackets on commutative algebras, right Leibniz
algebras, rank-2 modules, and finite-basis structure constants), establishes the connections with
twisted derivations, anti-pre-Lie algebras, and Lie triple systems, and supplies nontrivial
3-dimensional positive and negative witnesses over `ℚ`.

## Main declarations

- `PaperLib.LeftAlia.symJacobi`, `PaperLib.LeftAlia.IsLeftAlia`,
  `PaperLib.LeftAlia.isLeftAlia_iff_symJacobi_eq_zero`, `PaperLib.LeftAlia.leftMul`,
  `PaperLib.LeftAlia.rightMul`, `PaperLib.LeftAlia.IsRightAlia`,
  `PaperLib.LeftAlia.isRightAlia_iff_isLeftAlia_flip`, `PaperLib.LeftAlia.isLeftAlia_zero`.
- `PaperLib.LeftAlia.lieBracket`, `PaperLib.LeftAlia.isLeftAlia_lieBracket`,
  `PaperLib.LeftAlia.jacobi_of_isLeftAlia_alternating`,
  `PaperLib.LeftAlia.jacobi_of_isLeftAlia_alternating_of_invertible_two`,
  `PaperLib.LeftAlia.isLeftAlia_of_comm`.
- `PaperLib.LeftAlia.specialBracket`, `PaperLib.LeftAlia.isLeftAlia_specialBracket`.
- `PaperLib.LeftAlia.rightLeibnizBracket`, `PaperLib.LeftAlia.rightLeibniz_jacobi_eq_symJacobi`,
  `PaperLib.LeftAlia.isLeftAlia_rightLeibnizBracket_iff`.
- `PaperLib.LeftAlia.isLeftAlia_of_basis_fin_two`,
  `PaperLib.LeftAlia.isLeftAlia_of_finrank_eq_two`.
- `PaperLib.LeftAlia.structConst`, `PaperLib.LeftAlia.isLeftAlia_iff_structConst`.
- `PaperLib.LeftAlia.IsTwistedDerivation`, `PaperLib.LeftAlia.isTwistedDerivation_id_iff`,
  `PaperLib.LeftAlia.IsTwistedDerivation.comm_identity`, `PaperLib.LeftAlia.twistedBracket`,
  `PaperLib.LeftAlia.IsTwistedDerivation.twistedBracket_eq_specialBracket`,
  `PaperLib.LeftAlia.IsTwistedDerivation.isLeftAlia_twistedBracket`.
- `PaperLib.LeftAlia.IsAntiPreLie`, `PaperLib.LeftAlia.isAntiPreLie_iff_of_isLeftAlia`,
  `PaperLib.LeftAlia.commTriple`, `PaperLib.LeftAlia.halfCommTriple`,
  `PaperLib.LeftAlia.IsLeftAlia.isLieTripleSystem_commTriple_of_fundamental`,
  `PaperLib.LeftAlia.IsLeftAlia.isLieTripleSystem_halfCommTriple_of_fundamental`.
- `PaperLib.LeftAlia.witnessBracketRat`, `PaperLib.LeftAlia.isLeftAlia_witnessBracketRat`,
  `PaperLib.LeftAlia.not_comm_witnessBracketRat`,
  `PaperLib.LeftAlia.not_alternating_witnessBracketRat`,
  `PaperLib.LeftAlia.nonLeftAliaBracketRat`,
  `PaperLib.LeftAlia.not_isLeftAlia_nonLeftAliaBracketRat`.

## References

* Kang Chuangchuang, Liu Guilai, Wang Zhuo, Yu Shizhuo, *Manin triples and bialgebras of
  Left-Alia algebras associated to invariant theory*, arXiv:2403.05339 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.LeftAlia

/-! ### Core definitions: symmetric Jacobiator, left/right-Alia algebras, and multiplications -/

section Core

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The symmetric Jacobiator of an `R`-bilinear operation `μ` on `A`, given by
`μ (μ x y - μ y x) z + μ (μ y z - μ z y) x + μ (μ z x - μ x z) y`. -/
@[expose] def symJacobi (μ : A →ₗ[R] A →ₗ[R] A) (x y z : A) : A :=
  μ (μ x y - μ y x) z + μ (μ y z - μ z y) x + μ (μ z x - μ x z) y

/-- Definitional unfolding of `PaperLib.LeftAlia.symJacobi`. -/
theorem symJacobi_def (μ : A →ₗ[R] A →ₗ[R] A) (x y z : A) :
    symJacobi μ x y z =
      μ (μ x y - μ y x) z + μ (μ y z - μ z y) x + μ (μ z x - μ x z) y :=
  rfl

@[simp, grind =] theorem symJacobi_apply (μ : A →ₗ[R] A →ₗ[R] A) (x y z : A) :
    symJacobi μ x y z =
      μ (μ x y - μ y x) z + μ (μ y z - μ z y) x + μ (μ z x - μ x z) y :=
  rfl

/-- `symJacobi` is additive in its first argument. -/
theorem symJacobi_add_left (μ : A →ₗ[R] A →ₗ[R] A) (x₁ x₂ y z : A) :
    symJacobi μ (x₁ + x₂) y z = symJacobi μ x₁ y z + symJacobi μ x₂ y z := by
  simp only [symJacobi_apply, map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply]; abel

/-- `symJacobi` is additive in its second argument. -/
theorem symJacobi_add_mid (μ : A →ₗ[R] A →ₗ[R] A) (x y₁ y₂ z : A) :
    symJacobi μ x (y₁ + y₂) z = symJacobi μ x y₁ z + symJacobi μ x y₂ z := by
  simp only [symJacobi_apply, map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply]; abel

/-- `symJacobi` is additive in its third argument. -/
theorem symJacobi_add_right (μ : A →ₗ[R] A →ₗ[R] A) (x y z₁ z₂ : A) :
    symJacobi μ x y (z₁ + z₂) = symJacobi μ x y z₁ + symJacobi μ x y z₂ := by
  simp only [symJacobi_apply, map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply]; abel

/-- `symJacobi` is `R`-homogeneous in its first argument. -/
theorem symJacobi_smul_left (μ : A →ₗ[R] A →ₗ[R] A) (r : R) (x y z : A) :
    symJacobi μ (r • x) y z = r • symJacobi μ x y z := by
  simp only [symJacobi_apply, map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply,
    smul_add, smul_sub]

/-- `symJacobi` is `R`-homogeneous in its second argument. -/
theorem symJacobi_smul_mid (μ : A →ₗ[R] A →ₗ[R] A) (r : R) (x y z : A) :
    symJacobi μ x (r • y) z = r • symJacobi μ x y z := by
  simp only [symJacobi_apply, map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply,
    smul_add, smul_sub]

/-- `symJacobi` is `R`-homogeneous in its third argument. -/
theorem symJacobi_smul_right (μ : A →ₗ[R] A →ₗ[R] A) (r : R) (x y z : A) :
    symJacobi μ x y (r • z) = r • symJacobi μ x y z := by
  simp only [symJacobi_apply, map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply,
    smul_add, smul_sub]

/-- `symJacobi` vanishes when its first two arguments coincide. -/
theorem symJacobi_self_left (μ : A →ₗ[R] A →ₗ[R] A) (x z : A) : symJacobi μ x x z = 0 := by
  simp only [symJacobi_apply, sub_self, map_zero, LinearMap.zero_apply, zero_add, map_sub,
    LinearMap.sub_apply]
  abel

/-- `symJacobi` vanishes when its last two arguments coincide. -/
theorem symJacobi_self_right (μ : A →ₗ[R] A →ₗ[R] A) (x y : A) : symJacobi μ x y y = 0 := by
  simp only [symJacobi_apply, sub_self, map_zero, LinearMap.zero_apply, add_zero, map_sub,
    LinearMap.sub_apply]
  abel

/-- `symJacobi` vanishes when its first and third arguments coincide. -/
theorem symJacobi_self_mid (μ : A →ₗ[R] A →ₗ[R] A) (x y : A) : symJacobi μ x y x = 0 := by
  simp only [symJacobi_apply, sub_self, map_zero, LinearMap.zero_apply, add_zero, map_sub,
    LinearMap.sub_apply]
  abel

/-- An `R`-bilinear operation `μ : A →ₗ[R] A →ₗ[R] A` defines a *left-Alia algebra* over `R` if it
satisfies the symmetric Jacobi identity
`μ (μ x y) z + μ (μ y z) x + μ (μ z x) y = μ (μ y x) z + μ (μ z y) x + μ (μ x z) y`. -/
@[expose] def IsLeftAlia (μ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∀ x y z : A,
    μ (μ x y) z + μ (μ y z) x + μ (μ z x) y = μ (μ y x) z + μ (μ z y) x + μ (μ x z) y

/-- Definitional unfolding of `PaperLib.LeftAlia.IsLeftAlia`. -/
theorem isLeftAlia_def (μ : A →ₗ[R] A →ₗ[R] A) :
    IsLeftAlia μ ↔
      ∀ x y z : A,
        μ (μ x y) z + μ (μ y z) x + μ (μ z x) y = μ (μ y x) z + μ (μ z y) x + μ (μ x z) y :=
  Iff.rfl

@[grind =] theorem isLeftAlia_iff (μ : A →ₗ[R] A →ₗ[R] A) :
    IsLeftAlia μ ↔
      ∀ x y z : A,
        μ (μ x y) z + μ (μ y z) x + μ (μ z x) y = μ (μ y x) z + μ (μ z y) x + μ (μ x z) y :=
  Iff.rfl

/-- An `R`-bilinear operation `μ` is left-Alia if and only if its symmetric Jacobiator `symJacobi μ`
vanishes identically. -/
theorem isLeftAlia_iff_symJacobi_eq_zero (μ : A →ₗ[R] A →ₗ[R] A) :
    IsLeftAlia μ ↔ ∀ x y z : A, symJacobi μ x y z = 0 := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have hxyz := h x y z
    simp only [symJacobi_apply, map_sub, LinearMap.sub_apply]
    have hsub :
        (μ (μ x y) z - μ (μ y x) z) + (μ (μ y z) x - μ (μ z y) x) +
          (μ (μ z x) y - μ (μ x z) y) =
        (μ (μ x y) z + μ (μ y z) x + μ (μ z x) y) -
          (μ (μ y x) z + μ (μ z y) x + μ (μ x z) y) := by abel
    rw [hsub, hxyz, sub_self]
  · have hxyz := h x y z
    simp only [symJacobi_apply, map_sub, LinearMap.sub_apply] at hxyz
    apply sub_eq_zero.mp
    have hsub :
        (μ (μ x y) z + μ (μ y z) x + μ (μ z x) y) -
          (μ (μ y x) z + μ (μ z y) x + μ (μ x z) y) =
        (μ (μ x y) z - μ (μ y x) z) + (μ (μ y z) x - μ (μ z y) x) +
          (μ (μ z x) y - μ (μ x z) y) := by abel
    rw [hsub, hxyz]

/-- Left multiplication operator `x ↦ (y ↦ μ x y)` associated to an `R`-bilinear operation `μ`. -/
@[expose] def leftMul (μ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] Module.End R A := μ

/-- Definitional unfolding of `PaperLib.LeftAlia.leftMul`. -/
theorem leftMul_def (μ : A →ₗ[R] A →ₗ[R] A) : leftMul μ = μ := rfl

@[simp, grind =] theorem leftMul_apply (μ : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    leftMul μ x y = μ x y := rfl

/-- Right multiplication operator `y ↦ (x ↦ μ x y)` associated to an `R`-bilinear operation `μ`. -/
@[expose] def rightMul (μ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] Module.End R A := μ.flip

/-- Definitional unfolding of `PaperLib.LeftAlia.rightMul`. -/
theorem rightMul_def (μ : A →ₗ[R] A →ₗ[R] A) : rightMul μ = μ.flip := rfl

@[simp, grind =] theorem rightMul_apply (μ : A →ₗ[R] A →ₗ[R] A) (y x : A) :
    rightMul μ y x = μ x y := rfl

/-- An `R`-bilinear operation `μ : A →ₗ[R] A →ₗ[R] A` defines a *right-Alia algebra* over `R` if it
satisfies
`μ x (μ y z) + μ y (μ z x) + μ z (μ x y) = μ x (μ z y) + μ y (μ x z) + μ z (μ y x)`. -/
@[expose] def IsRightAlia (μ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∀ x y z : A,
    μ x (μ y z) + μ y (μ z x) + μ z (μ x y) = μ x (μ z y) + μ y (μ x z) + μ z (μ y x)

/-- Definitional unfolding of `PaperLib.LeftAlia.IsRightAlia`. -/
theorem isRightAlia_def (μ : A →ₗ[R] A →ₗ[R] A) :
    IsRightAlia μ ↔
      ∀ x y z : A,
        μ x (μ y z) + μ y (μ z x) + μ z (μ x y) = μ x (μ z y) + μ y (μ x z) + μ z (μ y x) :=
  Iff.rfl

@[grind =] theorem isRightAlia_iff (μ : A →ₗ[R] A →ₗ[R] A) :
    IsRightAlia μ ↔
      ∀ x y z : A,
        μ x (μ y z) + μ y (μ z x) + μ z (μ x y) = μ x (μ z y) + μ y (μ x z) + μ z (μ y x) :=
  Iff.rfl

/-- Opposite duality between right-Alia and left-Alia algebras: `μ` is right-Alia if and only if
its opposite `μ.flip` is left-Alia. -/
theorem isRightAlia_iff_isLeftAlia_flip (μ : A →ₗ[R] A →ₗ[R] A) :
    IsRightAlia μ ↔ IsLeftAlia μ.flip := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · simp only [LinearMap.flip_apply]; have h' := h z y x; abel_nf at h' ⊢; exact h'
  · have h' := h z y x; simp only [LinearMap.flip_apply] at h'; abel_nf at h' ⊢; exact h'

/-- The zero `R`-bilinear map defines a left-Alia algebra on any `R`-module. -/
theorem isLeftAlia_zero : IsLeftAlia (0 : A →ₗ[R] A →ₗ[R] A) :=
  fun _ _ _ ↦ rfl

end Core

/-! ### Basic properties: Lie algebras, commutativity, special brackets, and right Leibniz -/

section BasicProperties

/-- The Lie bracket of a Lie `R`-algebra `L`, bundled as an `R`-bilinear map `L →ₗ[R] L →ₗ[R] L`. -/
@[expose]
def lieBracket (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] : L →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R (fun x y : L ↦ ⁅x, y⁆)
    (fun x₁ x₂ y ↦ add_lie x₁ x₂ y)
    (fun r x y ↦ smul_lie r x y)
    (fun x y₁ y₂ ↦ lie_add x y₁ y₂)
    (fun r x y ↦ lie_smul r x y)

/-- Definitional unfolding of `PaperLib.LeftAlia.lieBracket`. -/
theorem lieBracket_def (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    lieBracket R L =
      LinearMap.mk₂ R (fun x y : L ↦ ⁅x, y⁆)
        (fun x₁ x₂ y ↦ add_lie x₁ x₂ y)
        (fun r x y ↦ smul_lie r x y)
        (fun x y₁ y₂ ↦ lie_add x y₁ y₂)
        (fun r x y ↦ lie_smul r x y) :=
  rfl

@[simp, grind =] theorem lieBracket_apply (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y : L) : lieBracket R L x y = ⁅x, y⁆ := rfl

/-- Every Lie `R`-algebra is a left-Alia `R`-algebra under its Lie bracket. -/
theorem isLeftAlia_lieBracket (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    IsLeftAlia (lieBracket R L) := by
  rw [isLeftAlia_iff_symJacobi_eq_zero]
  intro x y z
  simp only [symJacobi_apply, lieBracket_apply]
  have hskew : ∀ a b : L, ⁅a, b⁆ - ⁅b, a⁆ = ⁅a, b⁆ + ⁅a, b⁆ := fun a b ↦ by
    rw [← lie_skew b a, sub_neg_eq_add]
  rw [hskew x y, hskew y z, hskew z x, add_lie, add_lie, add_lie]
  have hjac : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
    have h1 := lie_jacobi x y z
    rw [← lie_skew x ⁅y, z⁆, ← lie_skew y ⁅z, x⁆, ← lie_skew z ⁅x, y⁆] at h1
    have hneg : -(⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆) =
        -⁅⁅y, z⁆, x⁆ + -⁅⁅z, x⁆, y⁆ + -⁅⁅x, y⁆, z⁆ := by abel
    exact neg_eq_zero.mp (hneg.trans h1)
  have hsum :
      (⁅⁅x, y⁆, z⁆ + ⁅⁅x, y⁆, z⁆) + (⁅⁅y, z⁆, x⁆ + ⁅⁅y, z⁆, x⁆) + (⁅⁅z, x⁆, y⁆ + ⁅⁅z, x⁆, y⁆) =
        (⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆) +
          (⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆) := by abel
  rw [hsum, hjac, add_zero]

/-- An alternating left-Alia bracket over a ring `R` where multiplication by `2 : R` is injective
on `A` is skew-symmetric and satisfies the Jacobi identity. -/
theorem jacobi_of_isLeftAlia_alternating {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ) (halt : ∀ x : A, μ x x = 0)
    (h2 : ∀ a : A, (2 : R) • a = 0 → a = 0) :
    (∀ x y : A, μ y x = -μ x y) ∧
      (∀ x y z : A, μ (μ x y) z + μ (μ y z) x + μ (μ z x) y = 0) := by
  have hskew : ∀ x y : A, μ y x = -μ x y := fun x y ↦ by
    have h := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨hskew, fun x y z ↦ h2 _ ?_⟩
  have hsym := (isLeftAlia_iff_symJacobi_eq_zero μ).mp hμ x y z
  simp only [symJacobi_apply] at hsym
  rw [hskew x y, hskew y z, hskew z x] at hsym
  simp only [sub_neg_eq_add, map_add, LinearMap.add_apply] at hsym
  rw [two_smul]
  have hrearr :
      (μ (μ x y) z + μ (μ y z) x + μ (μ z x) y) +
        (μ (μ x y) z + μ (μ y z) x + μ (μ z x) y) =
      (μ (μ x y) z + μ (μ x y) z) + (μ (μ y z) x + μ (μ y z) x) +
        (μ (μ z x) y + μ (μ z x) y) := by
    abel
  rw [hrearr, hsym]

/-- Corollary of `jacobi_of_isLeftAlia_alternating` when `2` is invertible in `R`. -/
theorem jacobi_of_isLeftAlia_alternating_of_invertible_two {R A : Type*} [CommRing R]
    [Invertible (2 : R)] [AddCommGroup A] [Module R A] {μ : A →ₗ[R] A →ₗ[R] A}
    (hμ : IsLeftAlia μ) (halt : ∀ x : A, μ x x = 0) :
    (∀ x y : A, μ y x = -μ x y) ∧
      (∀ x y z : A, μ (μ x y) z + μ (μ y z) x + μ (μ z x) y = 0) :=
  jacobi_of_isLeftAlia_alternating hμ halt fun a ha ↦ by
    have := congrArg (fun u : A ↦ (⅟(2 : R)) • u) ha
    simpa [smul_smul] using this

/-- Every commutative `R`-bilinear operation defines a left-Alia algebra. -/
theorem isLeftAlia_of_comm {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {μ : A →ₗ[R] A →ₗ[R] A} (hcomm : ∀ x y : A, μ x y = μ y x) : IsLeftAlia μ := by
  intro x y z
  rw [hcomm y x, hcomm z y, hcomm x z]

/-- The special left-Alia bracket `[x, y] = x * f y + g (x * y)` on a commutative associative
`R`-algebra `A` associated to `R`-linear maps `f, g : A →ₗ[R] A`. -/
@[expose] def specialBracket {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f g : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y : A ↦ x * f y + g (x * y))
    (fun x₁ x₂ y ↦ by rw [add_mul, add_mul, map_add]; abel)
    (fun r x y ↦ by rw [smul_mul_assoc, smul_mul_assoc, map_smul, smul_add])
    (fun x y₁ y₂ ↦ by rw [map_add, mul_add, mul_add, map_add]; abel)
    (fun r x y ↦ by rw [map_smul, mul_smul_comm, mul_smul_comm, map_smul, smul_add])

/-- Definitional unfolding of `PaperLib.LeftAlia.specialBracket`. -/
theorem specialBracket_def {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f g : A →ₗ[R] A) :
    specialBracket f g =
      LinearMap.mk₂ R (fun x y : A ↦ x * f y + g (x * y))
        (fun x₁ x₂ y ↦ by rw [add_mul, add_mul, map_add]; abel)
        (fun r x y ↦ by rw [smul_mul_assoc, smul_mul_assoc, map_smul, smul_add])
        (fun x y₁ y₂ ↦ by rw [map_add, mul_add, mul_add, map_add]; abel)
        (fun r x y ↦ by rw [map_smul, mul_smul_comm, mul_smul_comm, map_smul, smul_add]) :=
  rfl

@[simp, grind =] theorem specialBracket_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f g : A →ₗ[R] A) (x y : A) : specialBracket f g x y = x * f y + g (x * y) := rfl

/-- Every special bracket `x * f y + g (x * y)` on a commutative associative `R`-algebra defines a
left-Alia `R`-algebra. -/
theorem isLeftAlia_specialBracket {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f g : A →ₗ[R] A) : IsLeftAlia (specialBracket f g) := by
  rw [isLeftAlia_iff_symJacobi_eq_zero]
  intro x y z
  have hcomm : ∀ a b : A,
      specialBracket f g a b - specialBracket f g b a = a * f b - b * f a := fun a b ↦ by
    simp only [specialBracket_apply, mul_comm b a]; abel
  rw [symJacobi_apply, hcomm x y, hcomm y z, hcomm z x]
  simp only [specialBracket_apply, map_sub, LinearMap.sub_apply]
  have h1 : x * f y * z = z * x * f y := by ring
  have h2 : y * f x * z = y * z * f x := by ring
  have h3 : y * f z * x = x * y * f z := by ring
  have h4 : z * f y * x = z * x * f y := by ring
  have h5 : z * f x * y = y * z * f x := by ring
  have h6 : x * f z * y = x * y * f z := by ring
  rw [h1, h2, h3, h4, h5, h6]
  ring

/-- The bracket of a right Leibniz `R`-algebra `A`, bundled as an `R`-bilinear map
`A →ₗ[R] A →ₗ[R] A`. -/
@[expose] def rightLeibnizBracket (R A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y : A ↦ ⁅x, y⁆)
    (fun x₁ x₂ y ↦ RightLeibnizRing.add_lie x₁ x₂ y)
    (fun r x y ↦ RightLeibnizAlgebra.smul_lie r x y)
    (fun x y₁ y₂ ↦ RightLeibnizRing.lie_add x y₁ y₂)
    (fun r x y ↦ RightLeibnizAlgebra.lie_smul r x y)

/-- Definitional unfolding of `PaperLib.LeftAlia.rightLeibnizBracket`. -/
theorem rightLeibnizBracket_def (R A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] :
    rightLeibnizBracket R A =
      LinearMap.mk₂ R (fun x y : A ↦ ⁅x, y⁆)
        (fun x₁ x₂ y ↦ RightLeibnizRing.add_lie x₁ x₂ y)
        (fun r x y ↦ RightLeibnizAlgebra.smul_lie r x y)
        (fun x y₁ y₂ ↦ RightLeibnizRing.lie_add x y₁ y₂)
        (fun r x y ↦ RightLeibnizAlgebra.lie_smul r x y) := rfl

@[simp, grind =] theorem rightLeibnizBracket_apply (R A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] (x y : A) : rightLeibnizBracket R A x y = ⁅x, y⁆ := rfl

/-- In any right Leibniz `R`-algebra `A`, the cyclic right-nested Jacobi sum equals the symmetric
Jacobiator `symJacobi (rightLeibnizBracket R A)`. -/
theorem rightLeibniz_jacobi_eq_symJacobi (R A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] (x y z : A) :
    ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ =
      symJacobi (rightLeibnizBracket R A) x y z := by
  simp only [symJacobi_apply, rightLeibnizBracket_apply, RightLeibnizRing.sub_lie]
  rw [RightLeibnizRing.lie_right_leibniz x y z, RightLeibnizRing.lie_right_leibniz y z x,
    RightLeibnizRing.lie_right_leibniz z x y]
  abel

/-- A right Leibniz `R`-algebra is left-Alia if and only if its right-nested cyclic Jacobi sum
vanishes identically. -/
theorem isLeftAlia_rightLeibnizBracket_iff (R A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] :
    IsLeftAlia (rightLeibnizBracket R A) ↔
      ∀ x y z : A, ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := by
  rw [isLeftAlia_iff_symJacobi_eq_zero]
  exact forall₃_congr fun x y z ↦ by rw [← rightLeibniz_jacobi_eq_symJacobi R A x y z]

end BasicProperties

/-! ### Rank-2 modules and structure constants -/

section RankTwoAndStructConst

/-- Helper: `symJacobi μ` distributes over finite sums in its first argument. -/
private theorem symJacobi_sum_left {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (μ : A →ₗ[R] A →ₗ[R] A) (s : Finset ι) (f : ι → A) (y z : A) :
    symJacobi μ (∑ i ∈ s, f i) y z = ∑ i ∈ s, symJacobi μ (f i) y z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, symJacobi_apply, map_zero, LinearMap.zero_apply,
      sub_self, add_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, symJacobi_add_left, ih]

/-- Helper: `symJacobi μ` distributes over finite sums in its second argument. -/
private theorem symJacobi_sum_mid {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (μ : A →ₗ[R] A →ₗ[R] A) (x : A) (s : Finset ι) (f : ι → A) (z : A) :
    symJacobi μ x (∑ i ∈ s, f i) z = ∑ i ∈ s, symJacobi μ x (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, symJacobi_apply, map_zero, LinearMap.zero_apply,
      sub_self, add_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, symJacobi_add_mid, ih]

/-- Helper: `symJacobi μ` distributes over finite sums in its third argument. -/
private theorem symJacobi_sum_right {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (μ : A →ₗ[R] A →ₗ[R] A) (x y : A) (s : Finset ι) (f : ι → A) :
    symJacobi μ x y (∑ i ∈ s, f i) = ∑ i ∈ s, symJacobi μ x y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, symJacobi_apply, map_zero, LinearMap.zero_apply,
      sub_self, add_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, symJacobi_add_right, ih]

/-- Helper: expansion of `symJacobi μ` along a finite basis. -/
private theorem symJacobi_eq_sum_basis {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [Fintype ι] (b : Module.Basis ι R A) (μ : A →ₗ[R] A →ₗ[R] A) (x y z : A) :
    symJacobi μ x y z =
      ∑ i : ι, ∑ j : ι, ∑ l : ι,
        (b.repr x i * b.repr y j * b.repr z l) • symJacobi μ (b i) (b j) (b l) := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y, ← b.sum_repr z]
  rw [symJacobi_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [symJacobi_smul_left, symJacobi_sum_mid, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [symJacobi_smul_mid, symJacobi_sum_right, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [symJacobi_smul_right, smul_smul, smul_smul, mul_assoc]

/-- On any free `R`-module of rank `2`, every `R`-bilinear operation defines a left-Alia algebra. -/
theorem isLeftAlia_of_basis_fin_two {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (b : Module.Basis (Fin 2) R A) (μ : A →ₗ[R] A →ₗ[R] A) : IsLeftAlia μ := by
  rw [isLeftAlia_iff_symJacobi_eq_zero]
  intro x y z
  rw [symJacobi_eq_sum_basis b μ x y z]
  have hbasis : ∀ i j l : Fin 2, symJacobi μ (b i) (b j) (b l) = 0 := by
    intro i j l
    fin_cases i <;> fin_cases j <;> fin_cases l
    · exact symJacobi_self_left μ (b 0) (b 0)
    · exact symJacobi_self_left μ (b 0) (b 1)
    · exact symJacobi_self_mid μ (b 0) (b 1)
    · exact symJacobi_self_right μ (b 0) (b 1)
    · exact symJacobi_self_right μ (b 1) (b 0)
    · exact symJacobi_self_mid μ (b 1) (b 0)
    · exact symJacobi_self_left μ (b 1) (b 0)
    · exact symJacobi_self_left μ (b 1) (b 1)
  simp only [hbasis, smul_zero, Finset.sum_const_zero]

/-- Over a field `K`, every `K`-bilinear operation on a `2`-dimensional vector space defines a
left-Alia algebra. -/
theorem isLeftAlia_of_finrank_eq_two {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (h : Module.finrank K A = 2) (μ : A →ₗ[K] A →ₗ[K] A) : IsLeftAlia μ := by
  have hfin : Module.Finite K A := Module.finite_of_finrank_pos (by rw [h]; norm_num)
  exact isLeftAlia_of_basis_fin_two (Module.finBasisOfFinrankEq K A h) μ

/-- The structure constants `C_{ij}^t` of an `R`-bilinear operation `μ` with respect to a basis
`b : Module.Basis ι R A`, defined by `μ (b i) (b j) = ∑ t, structConst b μ i j t • b t`. -/
@[expose] noncomputable def structConst {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (b : Module.Basis ι R A) (μ : A →ₗ[R] A →ₗ[R] A) (i j t : ι) : R :=
  b.repr (μ (b i) (b j)) t

/-- Definitional unfolding of `PaperLib.LeftAlia.structConst`. -/
theorem structConst_def {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (b : Module.Basis ι R A) (μ : A →ₗ[R] A →ₗ[R] A) (i j t : ι) :
    structConst b μ i j t = b.repr (μ (b i) (b j)) t := rfl

@[simp, grind =] theorem structConst_apply {R A ι : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (b : Module.Basis ι R A) (μ : A →ₗ[R] A →ₗ[R] A) (i j t : ι) :
    structConst b μ i j t = b.repr (μ (b i) (b j)) t := rfl

/-- Characterization of the left-Alia identity in terms of structure constants on a finite basis. -/
theorem isLeftAlia_iff_structConst {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [Fintype ι] (b : Module.Basis ι R A) (μ : A →ₗ[R] A →ₗ[R] A) :
    IsLeftAlia μ ↔
      ∀ i j l m : ι,
        ∑ k : ι,
          ((structConst b μ i j k - structConst b μ j i k) * structConst b μ k l m +
            (structConst b μ j l k - structConst b μ l j k) * structConst b μ k i m +
            (structConst b μ l i k - structConst b μ i l k) * structConst b μ k j m) = 0 := by
  have hcoord : ∀ i j l m : ι,
      b.repr (symJacobi μ (b i) (b j) (b l)) m =
        ∑ k : ι,
          ((structConst b μ i j k - structConst b μ j i k) * structConst b μ k l m +
            (structConst b μ j l k - structConst b μ l j k) * structConst b μ k i m +
            (structConst b μ l i k - structConst b μ i l k) * structConst b μ k j m) := by
    intro i j l m
    have hterm : ∀ p q r : ι,
        b.repr (μ (μ (b p) (b q) - μ (b q) (b p)) (b r)) m =
          ∑ k : ι, (structConst b μ p q k - structConst b μ q p k) * structConst b μ k r m := by
      intro p q r
      conv_lhs => rw [← b.sum_repr (μ (b p) (b q) - μ (b q) (b p))]
      rw [map_sum, LinearMap.sum_apply, map_sum]
      change FunLike.evalAddMonoidHom (ι →₀ R) m _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [FunLike.evalAddMonoidHom_apply, map_sub, sub_apply, map_smul,
        LinearMap.smul_apply, smul_apply, smul_eq_mul, structConst_apply]
    simp only [symJacobi_apply, map_add, add_apply, hterm, Finset.sum_add_distrib]
  rw [isLeftAlia_iff_symJacobi_eq_zero]
  constructor
  · intro h i j l m
    rw [← hcoord i j l m, h (b i) (b j) (b l), map_zero, zero_apply]
  · intro h x y z
    rw [symJacobi_eq_sum_basis b μ x y z]
    have hbasis : ∀ i j l : ι, symJacobi μ (b i) (b j) (b l) = 0 := fun i j l ↦ by
      apply b.repr.injective
      ext m
      rw [hcoord i j l m, h i j l m, map_zero, zero_apply]
    simp only [hbasis, smul_zero, Finset.sum_const_zero]

end RankTwoAndStructConst

/-! ### Twisted derivations, anti-pre-Lie algebras, and Lie triple systems -/

section TwistedDerivAndTriple

variable {R : Type*} [CommRing R]

/-- An `R`-linear map `D : A →ₗ[R] A` on a commutative associative `R`-algebra `A` is a
*twisted derivation* (or `σ`-derivation) with respect to `σ : A →ₗ[R] A` if
`D (x * y) = D x * y + σ x * D y` for all `x, y : A`. -/
@[expose] def IsTwistedDerivation {A : Type*} [CommRing A] [Algebra R A] (σ D : A →ₗ[R] A) : Prop :=
  ∀ x y : A, D (x * y) = D x * y + σ x * D y

/-- Definitional unfolding of `PaperLib.LeftAlia.IsTwistedDerivation`. -/
theorem isTwistedDerivation_def {A : Type*} [CommRing A] [Algebra R A] (σ D : A →ₗ[R] A) :
    IsTwistedDerivation σ D ↔ ∀ x y : A, D (x * y) = D x * y + σ x * D y := Iff.rfl

@[grind =] theorem isTwistedDerivation_iff {A : Type*} [CommRing A] [Algebra R A]
    (σ D : A →ₗ[R] A) :
    IsTwistedDerivation σ D ↔ ∀ x y : A, D (x * y) = D x * y + σ x * D y := Iff.rfl

/-- A twisted derivation with respect to `LinearMap.id` is an ordinary derivation. -/
theorem isTwistedDerivation_id_iff {A : Type*} [CommRing A] [Algebra R A] (D : A →ₗ[R] A) :
    IsTwistedDerivation (LinearMap.id : A →ₗ[R] A) D ↔
      ∀ x y : A, D (x * y) = D x * y + x * D y := Iff.rfl

/-- Commutation identity for a twisted derivation `D` with respect to `σ` on a commutative algebra:
`x * D y - D x * y = σ x * D y - D x * σ y`. -/
theorem IsTwistedDerivation.comm_identity {A : Type*} [CommRing A] [Algebra R A] {σ D : A →ₗ[R] A}
    (hD : IsTwistedDerivation σ D) (x y : A) :
    x * D y - D x * y = σ x * D y - D x * σ y := by
  have h1 := hD x y
  have h2 := hD y x
  rw [mul_comm y x] at h2
  have heq : D x * y + σ x * D y = D y * x + σ y * D x := h1.symm.trans h2
  have hsub :
      (x * D y - D x * y) - (σ x * D y - D x * σ y) =
        (D y * x + σ y * D x) - (D x * y + σ x * D y) := by ring
  exact sub_eq_zero.mp (by rw [hsub, heq, sub_self])

/-- The bilinear bracket `[x, y]_σ = x * D y - σ y * D x` associated to `R`-linear maps
`σ, D : A →ₗ[R] A` on a commutative associative `R`-algebra `A`. -/
@[expose] def twistedBracket {A : Type*} [CommRing A] [Algebra R A] (σ D : A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y : A ↦ x * D y - σ y * D x)
    (fun x₁ x₂ y ↦ by rw [add_mul, map_add, mul_add]; abel)
    (fun r x y ↦ by rw [smul_mul_assoc, map_smul, mul_smul_comm, smul_sub])
    (fun x y₁ y₂ ↦ by rw [map_add, mul_add, map_add, add_mul]; abel)
    (fun r x y ↦ by rw [map_smul, mul_smul_comm, map_smul, smul_mul_assoc, smul_sub])

/-- Definitional unfolding of `PaperLib.LeftAlia.twistedBracket`. -/
theorem twistedBracket_def {A : Type*} [CommRing A] [Algebra R A] (σ D : A →ₗ[R] A) :
    twistedBracket σ D =
      LinearMap.mk₂ R (fun x y : A ↦ x * D y - σ y * D x)
        (fun x₁ x₂ y ↦ by rw [add_mul, map_add, mul_add]; abel)
        (fun r x y ↦ by rw [smul_mul_assoc, map_smul, mul_smul_comm, smul_sub])
        (fun x y₁ y₂ ↦ by rw [map_add, mul_add, map_add, add_mul]; abel)
        (fun r x y ↦ by rw [map_smul, mul_smul_comm, map_smul, smul_mul_assoc, smul_sub]) := rfl

@[simp, grind =] theorem twistedBracket_apply {A : Type*} [CommRing A] [Algebra R A]
    (σ D : A →ₗ[R] A) (x y : A) : twistedBracket σ D x y = x * D y - σ y * D x := rfl

/-- For any twisted derivation `D` with respect to `σ`, the twisted bracket agrees with the special
left-Alia bracket `specialBracket ((2 : R) • D) (-D)`. -/
theorem IsTwistedDerivation.twistedBracket_eq_specialBracket {A : Type*} [CommRing A] [Algebra R A]
    {σ D : A →ₗ[R] A} (hD : IsTwistedDerivation σ D) :
    twistedBracket σ D = specialBracket ((2 : R) • D) (-D) := by
  ext x y
  simp only [twistedBracket_apply, specialBracket_apply, LinearMap.neg_apply, two_smul,
    LinearMap.add_apply]
  have hyx := hD y x
  rw [mul_comm y x] at hyx
  rw [hyx]
  ring

/-- Every twisted derivation `D` with respect to `σ` on a commutative associative `R`-algebra
induces a left-Alia algebra structure via `twistedBracket σ D`. -/
theorem IsTwistedDerivation.isLeftAlia_twistedBracket {A : Type*} [CommRing A] [Algebra R A]
    {σ D : A →ₗ[R] A} (hD : IsTwistedDerivation σ D) :
    IsLeftAlia (twistedBracket σ D) := by
  rw [hD.twistedBracket_eq_specialBracket]
  exact isLeftAlia_specialBracket ((2 : R) • D) (-D)

variable {A : Type*} [AddCommGroup A] [Module R A]

/-- An `R`-bilinear operation `μ : A →ₗ[R] A →ₗ[R] A` defines an *anti-pre-Lie algebra* over `R`
if `μ x (μ y z) - μ y (μ x z) = μ (μ y x - μ x y) z` and
`μ (μ x y - μ y x) z + μ (μ y z - μ z y) x + μ (μ z x - μ x z) y = 0` for all `x, y, z : A`. -/
@[expose] def IsAntiPreLie (μ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y z : A, μ x (μ y z) - μ y (μ x z) = μ (μ y x - μ x y) z) ∧
    (∀ x y z : A, μ (μ x y - μ y x) z + μ (μ y z - μ z y) x + μ (μ z x - μ x z) y = 0)

/-- Definitional unfolding of `PaperLib.LeftAlia.IsAntiPreLie`. -/
theorem isAntiPreLie_def (μ : A →ₗ[R] A →ₗ[R] A) :
    IsAntiPreLie μ ↔
      (∀ x y z : A, μ x (μ y z) - μ y (μ x z) = μ (μ y x - μ x y) z) ∧
        (∀ x y z : A, μ (μ x y - μ y x) z + μ (μ y z - μ z y) x + μ (μ z x - μ x z) y = 0) :=
  Iff.rfl

@[grind =] theorem isAntiPreLie_iff (μ : A →ₗ[R] A →ₗ[R] A) :
    IsAntiPreLie μ ↔
      (∀ x y z : A, μ x (μ y z) - μ y (μ x z) = μ (μ y x - μ x y) z) ∧
        (∀ x y z : A, μ (μ x y - μ y x) z + μ (μ y z - μ z y) x + μ (μ z x - μ x z) y = 0) :=
  Iff.rfl

/-- Every anti-pre-Lie algebra is a left-Alia algebra. -/
theorem IsAntiPreLie.isLeftAlia {μ : A →ₗ[R] A →ₗ[R] A} (h : IsAntiPreLie μ) : IsLeftAlia μ :=
  (isLeftAlia_iff_symJacobi_eq_zero μ).mpr h.2

/-- A left-Alia algebra `(A, μ)` is an anti-pre-Lie algebra if and only if
`μ x (μ y z) - μ y (μ x z) = μ (μ y x - μ x y) z` for all `x, y, z : A`. -/
theorem isAntiPreLie_iff_of_isLeftAlia {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ) :
    IsAntiPreLie μ ↔ ∀ x y z : A, μ x (μ y z) - μ y (μ x z) = μ (μ y x - μ x y) z :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, (isLeftAlia_iff_symJacobi_eq_zero μ).mp hμ⟩⟩

/-- The commutator ternary bracket `T x y z = μ (μ x y - μ y x) z` associated to an `R`-bilinear
operation `μ`. -/
@[expose] def commTriple (μ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    LinearMap.mk₂ R (fun y z : A ↦ μ (μ x y - μ y x) z)
      (fun y₁ y₂ z ↦ by
        simp only [map_add, LinearMap.add_apply]
        have : μ x y₁ + μ x y₂ - (μ y₁ x + μ y₂ x) = (μ x y₁ - μ y₁ x) + (μ x y₂ - μ y₂ x) := by
          abel
        rw [this, map_add, LinearMap.add_apply])
      (fun r y z ↦ by
        simp only [map_smul, LinearMap.smul_apply, ← smul_sub])
      (fun y z₁ z₂ ↦ by rw [map_add])
      (fun r y z ↦ by rw [map_smul])
  map_add' x₁ x₂ := by
    ext y z
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add]
    have : μ x₁ y + μ x₂ y - (μ y x₁ + μ y x₂) = (μ x₁ y - μ y x₁) + (μ x₂ y - μ y x₂) := by abel
    rw [this, map_add, LinearMap.add_apply]
  map_smul' r x := by
    ext y z
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, RingHom.id_apply, map_smul, ← smul_sub]

/-- Definitional unfolding of `PaperLib.LeftAlia.commTriple`. -/
theorem commTriple_def (μ : A →ₗ[R] A →ₗ[R] A) (x y z : A) :
    commTriple μ x y z = μ (μ x y - μ y x) z := rfl

@[simp, grind =] theorem commTriple_apply (μ : A →ₗ[R] A →ₗ[R] A) (x y z : A) :
    commTriple μ x y z = μ (μ x y - μ y x) z := rfl

/-- `commTriple μ` is alternating in its first two arguments. -/
theorem commTriple_self_left (μ : A →ₗ[R] A →ₗ[R] A) (x y : A) : commTriple μ x x y = 0 := by
  simp only [commTriple_apply, sub_self, map_zero, LinearMap.zero_apply]

/-- For a left-Alia algebra `(A, μ)`, `commTriple μ` satisfies the cyclic identity. -/
theorem IsLeftAlia.commTriple_cyclic {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ) (x y z : A) :
    commTriple μ x y z + commTriple μ y z x + commTriple μ z x y = 0 :=
  (isLeftAlia_iff_symJacobi_eq_zero μ).mp hμ x y z

/-- If `μ` is left-Alia and `commTriple μ` satisfies the fundamental identity, then `commTriple μ`
defines a Lie triple system. -/
theorem IsLeftAlia.isLieTripleSystem_commTriple_of_fundamental {μ : A →ₗ[R] A →ₗ[R] A}
    (hμ : IsLeftAlia μ)
    (hfund : ∀ a b x y z : A,
      commTriple μ a b (commTriple μ x y z) =
        commTriple μ (commTriple μ a b x) y z +
        commTriple μ x (commTriple μ a b y) z +
        commTriple μ x y (commTriple μ a b z)) :
    LinearMap.IsLieTripleSystem (commTriple μ) :=
  ⟨commTriple_self_left μ, hμ.commTriple_cyclic, hfund⟩

/-- The half-scaled commutator ternary bracket `(1/2) • commTriple μ`, defined when `2` is
invertible in `R`. -/
@[expose]
def halfCommTriple [Invertible (2 : R)] (μ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
  (⅟(2 : R)) • commTriple μ

/-- Definitional unfolding of `PaperLib.LeftAlia.halfCommTriple`. -/
theorem halfCommTriple_def [Invertible (2 : R)] (μ : A →ₗ[R] A →ₗ[R] A) :
    halfCommTriple μ = (⅟(2 : R)) • commTriple μ := rfl

@[simp, grind =] theorem halfCommTriple_apply [Invertible (2 : R)] (μ : A →ₗ[R] A →ₗ[R] A)
    (x y z : A) : halfCommTriple μ x y z = (⅟(2 : R)) • μ (μ x y - μ y x) z := rfl

/-- If `2` is invertible in `R`, `μ` is left-Alia, and `halfCommTriple μ` satisfies the fundamental
identity, then `halfCommTriple μ` defines a Lie triple system. -/
theorem IsLeftAlia.isLieTripleSystem_halfCommTriple_of_fundamental [Invertible (2 : R)]
    {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ)
    (hfund : ∀ a b x y z : A,
      halfCommTriple μ a b (halfCommTriple μ x y z) =
        halfCommTriple μ (halfCommTriple μ a b x) y z +
        halfCommTriple μ x (halfCommTriple μ a b y) z +
        halfCommTriple μ x y (halfCommTriple μ a b z)) :
    LinearMap.IsLieTripleSystem (halfCommTriple μ) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_, hfund⟩
  · simp only [halfCommTriple_apply, sub_self, map_zero, LinearMap.zero_apply, smul_zero]
  · simp only [halfCommTriple_apply, ← smul_add]
    have hc := hμ.commTriple_cyclic x y z
    simp only [commTriple_apply] at hc
    rw [hc, smul_zero]

end TwistedDerivAndTriple

/-! ### Nontrivial 3-dimensional positive and negative witnesses over `ℚ` -/

section Witnesses

/-- A concrete 3-dimensional non-commutative, non-alternating left-Alia algebra bracket on
`Fin 3 → ℚ`, defined on the standard basis by `[e₀, e₁] = [e₀, e₂] = e₀`, `[e₁, e₀] = e₁`,
`[e₂, e₀] = e₂`, and `[e₀, e₀] = [e₁, e₁] = [e₂, e₂] = [e₁, e₂] = [e₂, e₁] = e₀ + e₁ + e₂`. -/
@[expose] def witnessBracketRat : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y k ↦
      let s : ℚ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 1 * y 2 + x 2 * y 1
      match k with
      | 0 => s + x 0 * y 1 + x 0 * y 2
      | 1 => s + x 1 * y 0
      | 2 => s + x 2 * y 0)
    (fun x₁ x₂ y ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun r x y ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun r x y ↦ by ext k; fin_cases k <;> simp <;> ring)

/-- Definitional unfolding of `PaperLib.LeftAlia.witnessBracketRat`. -/
theorem witnessBracketRat_def (x y : Fin 3 → ℚ) (k : Fin 3) :
    witnessBracketRat x y k =
      match k with
      | 0 => (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 1 * y 2 + x 2 * y 1) +
          x 0 * y 1 + x 0 * y 2
      | 1 => (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 1 * y 2 + x 2 * y 1) + x 1 * y 0
      | 2 => (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 1 * y 2 + x 2 * y 1) + x 2 * y 0 := by
  fin_cases k <;> rfl

@[simp, grind =] theorem witnessBracketRat_apply_zero (x y : Fin 3 → ℚ) :
    witnessBracketRat x y 0 =
      x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 1 * y 2 + x 2 * y 1 + x 0 * y 1 + x 0 * y 2 := rfl

@[simp, grind =] theorem witnessBracketRat_apply_one (x y : Fin 3 → ℚ) :
    witnessBracketRat x y 1 =
      x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 1 * y 2 + x 2 * y 1 + x 1 * y 0 := rfl

@[simp, grind =] theorem witnessBracketRat_apply_two (x y : Fin 3 → ℚ) :
    witnessBracketRat x y 2 =
      x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 1 * y 2 + x 2 * y 1 + x 2 * y 0 := rfl

/-- Helper: coordinate-level left-Alia check for `witnessBracketRat`. -/
private theorem isLeftAlia_witnessBracketRat_coord (k : Fin 3) (x y z : Fin 3 → ℚ) :
    witnessBracketRat (witnessBracketRat x y) z k +
      witnessBracketRat (witnessBracketRat y z) x k +
      witnessBracketRat (witnessBracketRat z x) y k =
    witnessBracketRat (witnessBracketRat y x) z k +
      witnessBracketRat (witnessBracketRat z y) x k +
      witnessBracketRat (witnessBracketRat x z) y k := by
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, witnessBracketRat_apply_zero,
      witnessBracketRat_apply_one, witnessBracketRat_apply_two] <;>
    ring

/-- `witnessBracketRat` defines a left-Alia algebra on `Fin 3 → ℚ`. -/
theorem isLeftAlia_witnessBracketRat : IsLeftAlia witnessBracketRat := fun x y z ↦
  funext fun k ↦ isLeftAlia_witnessBracketRat_coord k x y z

/-- `witnessBracketRat` is not commutative. -/
theorem not_comm_witnessBracketRat :
    ¬ ∀ x y : Fin 3 → ℚ, witnessBracketRat x y = witnessBracketRat y x := by
  intro h
  have h0 := congrFun (h ![1, 0, 0] ![0, 1, 0]) 0
  simp at h0

/-- `witnessBracketRat` is not alternating (hence not a Lie bracket). -/
theorem not_alternating_witnessBracketRat :
    ¬ ∀ x : Fin 3 → ℚ, witnessBracketRat x x = 0 := by
  intro h
  have h0 := congrFun (h ![1, 0, 0]) 0
  simp at h0

/-- A concrete 3-dimensional `ℚ`-bilinear map on `Fin 3 → ℚ`, defined on the standard basis by
`[e₀, e₁] = e₀`, `[e₀, e₂] = e₁`, and all other basis products zero, failing the left-Alia
identity. -/
@[expose] def nonLeftAliaBracketRat : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y k ↦
      match k with
      | 0 => x 0 * y 1
      | 1 => x 0 * y 2
      | 2 => 0)
    (fun x₁ x₂ y ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun r x y ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun r x y ↦ by ext k; fin_cases k <;> simp <;> ring)

/-- Definitional unfolding of `PaperLib.LeftAlia.nonLeftAliaBracketRat`. -/
theorem nonLeftAliaBracketRat_def (x y : Fin 3 → ℚ) (k : Fin 3) :
    nonLeftAliaBracketRat x y k =
      match k with
      | 0 => x 0 * y 1
      | 1 => x 0 * y 2
      | 2 => 0 := by
  fin_cases k <;> rfl

@[simp, grind =] theorem nonLeftAliaBracketRat_apply_zero (x y : Fin 3 → ℚ) :
    nonLeftAliaBracketRat x y 0 = x 0 * y 1 := rfl

@[simp, grind =] theorem nonLeftAliaBracketRat_apply_one (x y : Fin 3 → ℚ) :
    nonLeftAliaBracketRat x y 1 = x 0 * y 2 := rfl

@[simp, grind =] theorem nonLeftAliaBracketRat_apply_two (x y : Fin 3 → ℚ) :
    nonLeftAliaBracketRat x y 2 = 0 := rfl

/-- `nonLeftAliaBracketRat` does not satisfy the left-Alia identity on `Fin 3 → ℚ`. -/
theorem not_isLeftAlia_nonLeftAliaBracketRat : ¬ IsLeftAlia nonLeftAliaBracketRat := by
  intro h
  have h1 := congrFun (h ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]) 1
  simp at h1

end Witnesses

end PaperLib.LeftAlia
