module

public import PaperLib.Algebra.NonAssociative.PermAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Perm Derivations, Polynomial Left Perm Algebra, and Perm-Commutative Tensor Products

Reusable theory of left and right derivation submodules `PermAlgebra.leftDerivationSubmodule` and
`PermAlgebra.rightDerivationSubmodule`, the univariate polynomial left perm algebra
`PermAlgebra.PermPolynomial R`, perm-commutative tensor products `P ⊗[R] B` (building on
`PermAlgebra.IsLeftPerm` and `PermAlgebra.IsRightPerm` from
`PaperLib.Algebra.NonAssociative.PermAlgebra.Basic`), and nontrivial characteristic-zero separation
witnesses over `ℚ`.

## Main declarations

- `PermAlgebra.leftDerivationSubmodule`, `PermAlgebra.rightDerivationSubmodule`,
  `PermAlgebra.leftDerivationSubmodule_def`, `PermAlgebra.rightDerivationSubmodule_def`,
  `PermAlgebra.mem_leftDerivationSubmodule`, `PermAlgebra.mem_rightDerivationSubmodule`,
  `PermAlgebra.leftDerivationSubmodule_eq_derivationLieAlgebra`,
  `PermAlgebra.rightDerivationSubmodule_eq_derivationLieAlgebra`: `R`-submodules of left
  derivations `D (x * y) = x * D y + y * D x` and right derivations
  `D (x * y) = D x * y + D y * x`, bridged to `TauCeti.derivationLieAlgebra` in the commutative
  case.
- `PermAlgebra.PermPolynomial`, `PermAlgebra.PermPolynomial.ofPoly`,
  `PermAlgebra.PermPolynomial.ofPoly_mul_ofPoly`, `PermAlgebra.PermPolynomial.toPoly_mul`,
  `PermAlgebra.PermPolynomial.isLeftUnit_iff`, `PermAlgebra.PermPolynomial.basisMonomials`,
  `PermAlgebra.PermPolynomial.basisMonomials_apply`,
  `PermAlgebra.PermPolynomial.mem_derivationLieAlgebra_iff`, `PermAlgebra.PermPolynomial.leftMulX`,
  `PermAlgebra.PermPolynomial.coeffDeriv`: the left perm algebra on `R[X]` with multiplication
  `p * q = p(0) • q`, left-unit characterization, monomial basis, and derivations.
- `PermAlgebra.instIsLeftPermTensorProduct`, `PermAlgebra.tensor_mem_derivationLieAlgebra_iff_tmul`,
  `PermAlgebra.tensor_mem_leftDerivationSubmodule_iff_tmul`,
  `PermAlgebra.tensor_mem_rightDerivationSubmodule_iff_tmul`,
  `PermAlgebra.tensor_map_id_mem_derivationLieAlgebra`,
  `PermAlgebra.tensor_map_id_mem_derivationLieAlgebra_left`,
  `PermAlgebra.tensor_map_mulRight_mem_derivationLieAlgebra`,
  `PermAlgebra.tensor_map_id_mem_leftDerivationSubmodule`,
  `PermAlgebra.tensor_map_id_mem_rightDerivationSubmodule`,
  `PermAlgebra.tensor_map_mulRight_deriv_mem_leftDerivationSubmodule`,
  `PermAlgebra.tensor_isLeftUnit_tmul_one`: the tensor product `P ⊗[R] B` as an `IsLeftPerm`
  algebra for commutative `B`, with left units and derivation/left-derivation lifts, including
  `R_e ⊗ D ∈ leftDerivationSubmodule R (P ⊗[R] B)` for arbitrary `e : P`.
- `PermAlgebra.PermPolynomial.not_comm`, `PermAlgebra.PermPolynomial.not_isRightPerm`,
  `PermAlgebra.PermPolynomial.ratTensorDeriv`,
  `PermAlgebra.PermPolynomial.ratTensorDeriv_mem_derivationLieAlgebra`,
  `PermAlgebra.PermPolynomial.ratTensorDeriv_ne_zero`,
  `PermAlgebra.PermPolynomial.ratTensorLeftMulXDeriv`,
  `PermAlgebra.PermPolynomial.ratTensorLeftMulXDeriv_mem_derivationLieAlgebra`,
  `PermAlgebra.PermPolynomial.ratTensorLeftMulXDeriv_ne_zero`,
  `PermAlgebra.PermPolynomial.ratTensorCoeffDeriv`,
  `PermAlgebra.PermPolynomial.ratTensorCoeffDeriv_mem_derivationLieAlgebra`,
  `PermAlgebra.PermPolynomial.ratTensorCoeffDeriv_ne_zero`,
  `PermAlgebra.PermPolynomial.ratTensorEvalLeftDeriv`,
  `PermAlgebra.PermPolynomial.ratTensorEvalLeftDeriv_mem_leftDerivationSubmodule`,
  `PermAlgebra.PermPolynomial.ratTensorEvalLeftDeriv_ne_zero`,
  `PermAlgebra.PermPolynomial.ratTensorEvalLeftDeriv_not_mem_rightDerivationSubmodule`: concrete
  witnesses over `ℚ` on `PermPolynomial ℚ ⊗[ℚ] ℚ[X]` separating commutativity, right perm,
  derivations, left derivations, and right derivations.

## References

* José Gregorio Rodríguez-Nieto, Olga Patricia Salazar-Díaz, Andrés Sarrazola-Alzate, Raúl
  Velásquez, *On Derivations of Tensor Products of Perm Algebras and Associative Algebras*,
  arXiv:2510.23613 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial TensorProduct

namespace PermAlgebra

/-! ### 1. Left and Right Derivations -/

section Derivations

/-- The `R`-submodule of *left derivations* of `P` inside `Module.End R P`: `R`-linear maps `D`
satisfying `D (x * y) = x * D y + y * D x` for all `x, y : P`. -/
@[expose]
def leftDerivationSubmodule (R P : Type*) [CommRing R] [NonUnitalNonAssocRing P] [Module R P]
    [SMulCommClass R P P] : Submodule R (Module.End R P) where
  carrier := {D | ∀ x y : P, D (x * y) = x * D y + y * D x}
  zero_mem' x y := by simp
  add_mem' hD hE x y := by
    simp only [LinearMap.add_apply, hD x y, hE x y, mul_add]
    abel
  smul_mem' r D hD x y := by
    simp only [LinearMap.smul_apply, hD x y, smul_add, mul_smul_comm]

/-- Carrier set definition of `PermAlgebra.leftDerivationSubmodule`. -/
theorem leftDerivationSubmodule_def (R P : Type*) [CommRing R] [NonUnitalNonAssocRing P]
    [Module R P] [SMulCommClass R P P] :
    (leftDerivationSubmodule R P : Set (Module.End R P)) =
      {D | ∀ x y : P, D (x * y) = x * D y + y * D x} :=
  rfl

/-- Membership characterization for `PermAlgebra.leftDerivationSubmodule`. -/
@[simp, grind =]
theorem mem_leftDerivationSubmodule {R P : Type*} [CommRing R] [NonUnitalNonAssocRing P]
    [Module R P] [SMulCommClass R P P] {D : Module.End R P} :
    D ∈ leftDerivationSubmodule R P ↔ ∀ x y : P, D (x * y) = x * D y + y * D x :=
  Iff.rfl

/-- The `R`-submodule of *right derivations* of `P` inside `Module.End R P`: `R`-linear maps `D`
satisfying `D (x * y) = D x * y + D y * x` for all `x, y : P`. -/
@[expose]
def rightDerivationSubmodule (R P : Type*) [CommRing R] [NonUnitalNonAssocRing P] [Module R P]
    [IsScalarTower R P P] : Submodule R (Module.End R P) where
  carrier := {D | ∀ x y : P, D (x * y) = D x * y + D y * x}
  zero_mem' x y := by simp
  add_mem' hD hE x y := by
    simp only [LinearMap.add_apply, hD x y, hE x y, add_mul]
    abel
  smul_mem' r D hD x y := by
    simp only [LinearMap.smul_apply, hD x y, smul_add, smul_mul_assoc]

/-- Carrier set definition of `PermAlgebra.rightDerivationSubmodule`. -/
theorem rightDerivationSubmodule_def (R P : Type*) [CommRing R] [NonUnitalNonAssocRing P]
    [Module R P] [IsScalarTower R P P] :
    (rightDerivationSubmodule R P : Set (Module.End R P)) =
      {D | ∀ x y : P, D (x * y) = D x * y + D y * x} :=
  rfl

/-- Membership characterization for `PermAlgebra.rightDerivationSubmodule`. -/
@[simp, grind =]
theorem mem_rightDerivationSubmodule {R P : Type*} [CommRing R] [NonUnitalNonAssocRing P]
    [Module R P] [IsScalarTower R P P] {D : Module.End R P} :
    D ∈ rightDerivationSubmodule R P ↔ ∀ x y : P, D (x * y) = D x * y + D y * x :=
  Iff.rfl

section CommutativeDerivations

attribute [local instance 100] LieRing.ofAssociativeRing

/-- On a commutative non-unital ring `P`, the submodule of left derivations coincides with the
underlying `R`-submodule of `TauCeti.derivationLieAlgebra R P`. -/
theorem leftDerivationSubmodule_eq_derivationLieAlgebra (R P : Type*) [CommRing R]
    [NonUnitalCommRing P] [Module R P] [SMulCommClass R P P] [IsScalarTower R P P] :
    leftDerivationSubmodule R P = (TauCeti.derivationLieAlgebra R P).toSubmodule := by
  ext D
  simp only [mem_leftDerivationSubmodule, LieSubalgebra.mem_toSubmodule,
    TauCeti.mem_derivationLieAlgebra]
  constructor <;> intro h x y
  · rw [h x y, mul_comm y (D x), add_comm]
  · rw [h x y, mul_comm (D x) y, add_comm]

/-- On a commutative non-unital ring `P`, the submodule of right derivations coincides with the
underlying `R`-submodule of `TauCeti.derivationLieAlgebra R P`. -/
theorem rightDerivationSubmodule_eq_derivationLieAlgebra (R P : Type*) [CommRing R]
    [NonUnitalCommRing P] [Module R P] [SMulCommClass R P P] [IsScalarTower R P P] :
    rightDerivationSubmodule R P = (TauCeti.derivationLieAlgebra R P).toSubmodule := by
  ext D
  simp only [mem_rightDerivationSubmodule, LieSubalgebra.mem_toSubmodule,
    TauCeti.mem_derivationLieAlgebra]
  constructor <;> intro h x y <;> rw [h x y, mul_comm (D y) x]

end CommutativeDerivations

end Derivations

/-! ### 2. The Polynomial Left Perm Algebra `PermAlgebra.PermPolynomial R` -/

/-- The polynomial left perm algebra `P₀(R)` on `R[X]`, equipped with the left permutative
multiplication `p * q = p(0) • q`. -/
@[expose]
def PermPolynomial (R : Type*) [Semiring R] : Type _ :=
  R[X]

namespace PermPolynomial

noncomputable section

section CommRing

variable {R : Type*} [CommRing R]

/-- Additive commutative group structure on `PermPolynomial R` inherited from `R[X]`. -/
instance instAddCommGroup : AddCommGroup (PermPolynomial R) :=
  inferInstanceAs (AddCommGroup R[X])

/-- `R`-module structure on `PermPolynomial R` inherited from `R[X]`. -/
instance instModule : Module R (PermPolynomial R) :=
  inferInstanceAs (Module R R[X])

/-- Canonical `Inhabited` instance on `PermPolynomial R`. -/
instance instInhabited : Inhabited (PermPolynomial R) :=
  ⟨0⟩

/-- `PermPolynomial R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (PermPolynomial R) :=
  inferInstanceAs (Nontrivial R[X])

/-- Canonical `R`-linear equivalence identifying `R[X]` with `PermPolynomial R`. -/
@[expose]
def ofPoly : R[X] ≃ₗ[R] PermPolynomial R :=
  LinearEquiv.refl R R[X]

/-- Perm multiplication on `PermPolynomial R`, defined by `p * q = (ofPoly.symm p).eval 0 • q`. -/
instance instMul : Mul (PermPolynomial R) where
  mul p q := ofPoly ((ofPoly.symm p).eval 0 • ofPoly.symm q)

/-- Definitional formula for multiplication in `PermPolynomial R`. -/
theorem mul_def (p q : PermPolynomial R) :
    p * q = ofPoly ((ofPoly.symm p).eval 0 • ofPoly.symm q) :=
  rfl

/-- Multiplication in `PermPolynomial R` acts by scalar multiplication by the constant term of
the left factor. -/
theorem mul_eq_eval_smul (p q : PermPolynomial R) :
    p * q = (ofPoly.symm p).eval 0 • q := by
  apply ofPoly.symm.injective
  simp only [map_smul]
  rfl

/-- Applying `ofPoly.symm` to a product in `PermPolynomial R`. -/
@[simp, grind =]
theorem toPoly_mul (p q : PermPolynomial R) :
    ofPoly.symm (p * q) = (ofPoly.symm p).eval 0 • ofPoly.symm q :=
  rfl

/-- Multiplication of `ofPoly`-images in `PermPolynomial R`. -/
@[simp, grind =]
theorem ofPoly_mul_ofPoly (p q : R[X]) :
    ofPoly p * ofPoly q = ofPoly (p.eval 0 • q) :=
  rfl

/-- Non-unital associative ring structure on `PermPolynomial R`. -/
instance instNonUnitalRing : NonUnitalRing (PermPolynomial R) where
  toAddCommGroup := instAddCommGroup
  left_distrib p q r := by
    apply ofPoly.symm.injective
    simp only [toPoly_mul, map_add, smul_add]
  right_distrib p q r := by
    apply ofPoly.symm.injective
    simp only [toPoly_mul, map_add, Polynomial.eval_add, add_smul]
  zero_mul p := by
    apply ofPoly.symm.injective
    simp only [toPoly_mul, map_zero, Polynomial.eval_zero, zero_smul]
  mul_zero p := by
    apply ofPoly.symm.injective
    simp only [toPoly_mul, map_zero, smul_zero]
  mul_assoc p q r := by
    apply ofPoly.symm.injective
    simp only [toPoly_mul, Polynomial.eval_smul, smul_eq_mul, mul_smul]

/-- Left scalar compatibility `(r • p) * q = r • (p * q)` on `PermPolynomial R`. -/
instance instIsScalarTower : IsScalarTower R (PermPolynomial R) (PermPolynomial R) where
  smul_assoc r p q := by
    change (r • p) * q = r • (p * q)
    apply ofPoly.symm.injective
    simp only [toPoly_mul, map_smul, Polynomial.eval_smul, smul_eq_mul, mul_smul]

/-- Right scalar compatibility `r • (p * q) = p * (r • q)` on `PermPolynomial R`. -/
instance instSMulCommClass : SMulCommClass R (PermPolynomial R) (PermPolynomial R) where
  smul_comm r p q := by
    change r • (p * q) = p * (r • q)
    apply ofPoly.symm.injective
    simp only [toPoly_mul, map_smul, smul_smul, mul_comm]

/-- `PermPolynomial R` satisfies the left permutative identity `(p * q) * r = (q * p) * r`. -/
instance instIsLeftPerm : IsLeftPerm (PermPolynomial R) where
  mul_left_perm p q r := by
    apply ofPoly.symm.injective
    simp only [toPoly_mul, Polynomial.eval_smul, smul_eq_mul, mul_comm]

/-- Multiplication on the left by a constant polynomial acts by scalar multiplication. -/
@[simp, grind =]
theorem ofPoly_C_mul (r : R) (q : PermPolynomial R) :
    ofPoly (Polynomial.C r) * q = r • q := by
  apply ofPoly.symm.injective
  simp only [toPoly_mul, LinearEquiv.symm_apply_apply, Polynomial.eval_C, map_smul]

/-- `ofPoly 1` is a left unit in `PermPolynomial R`. -/
@[simp, grind =]
theorem ofPoly_one_mul (q : PermPolynomial R) : ofPoly (1 : R[X]) * q = q := by
  apply ofPoly.symm.injective
  simp only [toPoly_mul, LinearEquiv.symm_apply_apply, Polynomial.eval_one, one_smul]

/-- Multiplication on the left by `ofPoly Polynomial.X` vanishes. -/
@[simp, grind =]
theorem ofPoly_X_mul (q : PermPolynomial R) : ofPoly (Polynomial.X : R[X]) * q = 0 := by
  apply ofPoly.symm.injective
  simp only [toPoly_mul, LinearEquiv.symm_apply_apply, Polynomial.eval_X, zero_smul, map_zero]

/-- An element `p : PermPolynomial R` is a left unit if and only if `(ofPoly.symm p).eval 0 = 1`.
Both directions hold over an arbitrary commutative ring `R`. -/
theorem isLeftUnit_iff {p : PermPolynomial R} :
    (∀ q : PermPolynomial R, p * q = q) ↔ (ofPoly.symm p).eval 0 = 1 := by
  constructor
  · intro hp
    have h1 : (ofPoly.symm p).eval 0 • (1 : R[X]) = 1 := by
      simpa only [toPoly_mul, LinearEquiv.symm_apply_apply] using
        congrArg ofPoly.symm (hp (ofPoly 1))
    simpa only [Polynomial.eval_smul, Polynomial.eval_one, smul_eq_mul, mul_one] using
      congrArg (Polynomial.eval 0) h1
  · intro hp q
    apply ofPoly.symm.injective
    rw [toPoly_mul, hp, one_smul]

variable (R) in
/-- Monomial `R`-basis `n ↦ ofPoly (Polynomial.X ^ n)` of `PermPolynomial R`. -/
@[expose]
def basisMonomials : Module.Basis ℕ R (PermPolynomial R) :=
  (Polynomial.basisMonomials R).map ofPoly

/-- Evaluation of `PermPolynomial.basisMonomials` at `n : ℕ`. -/
@[simp, grind =]
theorem basisMonomials_apply (n : ℕ) :
    basisMonomials R n = ofPoly (Polynomial.X ^ n) := by
  simp only [basisMonomials, Module.Basis.map_apply, Polynomial.coe_basisMonomials,
    Polynomial.X_pow_eq_monomial]

/-- Coordinate representation with respect to `PermPolynomial.basisMonomials`. -/
@[simp, grind =]
theorem basisMonomials_repr (p : PermPolynomial R) (n : ℕ) :
    (basisMonomials R).repr p n = (ofPoly.symm p).coeff n :=
  rfl

section PermDerivations

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An `R`-linear endomorphism of `PermPolynomial R` is a derivation if and only if every image
has zero constant term. -/
theorem mem_derivationLieAlgebra_iff {D : Module.End R (PermPolynomial R)} :
    D ∈ TauCeti.derivationLieAlgebra R (PermPolynomial R) ↔
      ∀ p : PermPolynomial R, (ofPoly.symm (D p)).eval 0 = 0 := by
  rw [TauCeti.mem_derivationLieAlgebra]
  constructor
  · intro hD p
    have h1 := hD p (ofPoly 1)
    rw [mul_eq_eval_smul p (ofPoly 1), map_smul, mul_eq_eval_smul p (D (ofPoly 1)), eq_comm,
      add_eq_right] at h1
    have h2 := congrArg (fun x ↦ (ofPoly.symm x).eval 0) h1
    simpa only [toPoly_mul, LinearEquiv.symm_apply_apply, Polynomial.eval_smul, Polynomial.eval_one,
      smul_eq_mul, mul_one, map_zero, Polynomial.eval_zero] using h2
  · intro hD p q
    have hDp : D p * q = 0 := by
      rw [mul_eq_eval_smul, hD p, zero_smul]
    rw [mul_eq_eval_smul p q, map_smul, hDp, zero_add, mul_eq_eval_smul p (D q)]

/-- Left multiplication by `Polynomial.X` on `R[X]`, lifted to an `R`-linear endomorphism of
`PermPolynomial R`. -/
@[expose]
def leftMulX : Module.End R (PermPolynomial R) :=
  ofPoly.toLinearMap ∘ₗ LinearMap.mulLeft R Polynomial.X ∘ₗ ofPoly.symm.toLinearMap

/-- Evaluation of `PermPolynomial.leftMulX`. -/
@[simp, grind =]
theorem leftMulX_apply (p : PermPolynomial R) :
    leftMulX p = ofPoly (Polynomial.X * ofPoly.symm p) :=
  rfl

/-- `PermPolynomial.leftMulX` is a derivation of `PermPolynomial R`. -/
theorem leftMulX_mem_derivationLieAlgebra :
    (leftMulX : Module.End R (PermPolynomial R)) ∈
      TauCeti.derivationLieAlgebra R (PermPolynomial R) :=
  mem_derivationLieAlgebra_iff.mpr fun p ↦ by simp

/-- Rank-one `R`-linear endomorphism of `PermPolynomial R` sending `p` to
`(ofPoly.symm p).coeff n • ofPoly Polynomial.X`. -/
@[expose]
def coeffDeriv (n : ℕ) : Module.End R (PermPolynomial R) :=
  (LinearMap.toSpanSingleton R (PermPolynomial R) (ofPoly Polynomial.X)) ∘ₗ
    Polynomial.lcoeff R n ∘ₗ ofPoly.symm.toLinearMap

/-- Evaluation of `PermPolynomial.coeffDeriv`. -/
@[simp, grind =]
theorem coeffDeriv_apply (n : ℕ) (p : PermPolynomial R) :
    coeffDeriv n p = (ofPoly.symm p).coeff n • ofPoly (Polynomial.X : R[X]) :=
  rfl

/-- For every `n : ℕ`, `PermPolynomial.coeffDeriv n` is a derivation of `PermPolynomial R`. -/
theorem coeffDeriv_mem_derivationLieAlgebra (n : ℕ) :
    (coeffDeriv n : Module.End R (PermPolynomial R)) ∈
      TauCeti.derivationLieAlgebra R (PermPolynomial R) :=
  mem_derivationLieAlgebra_iff.mpr fun p ↦ by simp [Polynomial.eval_smul]

end PermDerivations

end CommRing

end

end PermPolynomial

/-! ### 4. Perm-Commutative Tensor Products `P ⊗[R] B` -/

noncomputable section TensorProducts

private lemma tensor_induction_on₂ {R P B : Type*} [CommSemiring R]
    [AddCommMonoid P] [Module R P] [AddCommMonoid B] [Module R B]
    {motive : P ⊗[R] B → P ⊗[R] B → Prop} (x y : P ⊗[R] B)
    (h_tmul : ∀ p₁ b₁ p₂ b₂, motive (p₁ ⊗ₜ[R] b₁) (p₂ ⊗ₜ[R] b₂))
    (h_add_right : ∀ x y₁ y₂, motive x y₁ → motive x y₂ → motive x (y₁ + y₂))
    (h_add_left : ∀ x₁ x₂ y, motive x₁ y → motive x₂ y → motive (x₁ + x₂) y) :
    motive x y := by
  induction x using TensorProduct.inductionOn with
  | tmul p₁ b₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul p₂ b₂ => exact h_tmul p₁ b₁ p₂ b₂
    | add y₁ y₂ hy₁ hy₂ => exact h_add_right _ _ _ hy₁ hy₂
  | add x₁ x₂ hx₁ hx₂ => exact h_add_left _ _ _ hx₁ hx₂

section TensorRing

variable {R P B : Type*} [CommRing R]
  [NonUnitalNonAssocRing P] [Module R P] [IsScalarTower R P P] [SMulCommClass R P P]
  [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An `R`-linear endomorphism of `P ⊗[R] B` is a derivation if and only if it satisfies the
Leibniz rule on pure tensors. -/
theorem tensor_mem_derivationLieAlgebra_iff_tmul {D : Module.End R (P ⊗[R] B)} :
    D ∈ TauCeti.derivationLieAlgebra R (P ⊗[R] B) ↔
      ∀ (p₁ p₂ : P) (b₁ b₂ : B),
        D ((p₁ * p₂) ⊗ₜ[R] (b₁ * b₂)) =
          D (p₁ ⊗ₜ[R] b₁) * (p₂ ⊗ₜ[R] b₂) + (p₁ ⊗ₜ[R] b₁) * D (p₂ ⊗ₜ[R] b₂) := by
  rw [TauCeti.mem_derivationLieAlgebra]
  refine ⟨fun h p₁ p₂ b₁ b₂ ↦ by
    simpa only [Algebra.TensorProduct.tmul_mul_tmul] using h (p₁ ⊗ₜ[R] b₁) (p₂ ⊗ₜ[R] b₂), ?_⟩
  intro h x y
  refine tensor_induction_on₂ (motive := fun x y ↦ D (x * y) = D x * y + x * D y) x y ?_ ?_ ?_
  · intro p₁ b₁ p₂ b₂
    simpa only [Algebra.TensorProduct.tmul_mul_tmul] using h p₁ p₂ b₁ b₂
  · intro _ _ _ hy₁ hy₂
    simp only [mul_add, map_add, hy₁, hy₂]
    abel
  · intro _ _ _ hx₁ hx₂
    simp only [add_mul, map_add, hx₁, hx₂]
    abel

/-- An `R`-linear endomorphism of `P ⊗[R] B` is a left derivation if and only if it satisfies the
left derivation identity on pure tensors. -/
theorem tensor_mem_leftDerivationSubmodule_iff_tmul {D : Module.End R (P ⊗[R] B)} :
    D ∈ leftDerivationSubmodule R (P ⊗[R] B) ↔
      ∀ (p₁ p₂ : P) (b₁ b₂ : B),
        D ((p₁ * p₂) ⊗ₜ[R] (b₁ * b₂)) =
          (p₁ ⊗ₜ[R] b₁) * D (p₂ ⊗ₜ[R] b₂) + (p₂ ⊗ₜ[R] b₂) * D (p₁ ⊗ₜ[R] b₁) := by
  rw [mem_leftDerivationSubmodule]
  refine ⟨fun h p₁ p₂ b₁ b₂ ↦ by
    simpa only [Algebra.TensorProduct.tmul_mul_tmul] using h (p₁ ⊗ₜ[R] b₁) (p₂ ⊗ₜ[R] b₂), ?_⟩
  intro h x y
  refine tensor_induction_on₂ (motive := fun x y ↦ D (x * y) = x * D y + y * D x) x y ?_ ?_ ?_
  · intro p₁ b₁ p₂ b₂
    simpa only [Algebra.TensorProduct.tmul_mul_tmul] using h p₁ p₂ b₁ b₂
  · intro _ _ _ hy₁ hy₂
    simp only [mul_add, add_mul, map_add, hy₁, hy₂]
    abel
  · intro _ _ _ hx₁ hx₂
    simp only [add_mul, mul_add, map_add, hx₁, hx₂]
    abel

/-- An `R`-linear endomorphism of `P ⊗[R] B` is a right derivation if and only if it satisfies the
right derivation identity on pure tensors. -/
theorem tensor_mem_rightDerivationSubmodule_iff_tmul {D : Module.End R (P ⊗[R] B)} :
    D ∈ rightDerivationSubmodule R (P ⊗[R] B) ↔
      ∀ (p₁ p₂ : P) (b₁ b₂ : B),
        D ((p₁ * p₂) ⊗ₜ[R] (b₁ * b₂)) =
          D (p₁ ⊗ₜ[R] b₁) * (p₂ ⊗ₜ[R] b₂) + D (p₂ ⊗ₜ[R] b₂) * (p₁ ⊗ₜ[R] b₁) := by
  rw [mem_rightDerivationSubmodule]
  refine ⟨fun h p₁ p₂ b₁ b₂ ↦ by
    simpa only [Algebra.TensorProduct.tmul_mul_tmul] using h (p₁ ⊗ₜ[R] b₁) (p₂ ⊗ₜ[R] b₂), ?_⟩
  intro h x y
  refine tensor_induction_on₂ (motive := fun x y ↦ D (x * y) = D x * y + D y * x) x y ?_ ?_ ?_
  · intro p₁ b₁ p₂ b₂
    simpa only [Algebra.TensorProduct.tmul_mul_tmul] using h p₁ p₂ b₁ b₂
  · intro _ _ _ hy₁ hy₂
    simp only [mul_add, add_mul, map_add, hy₁, hy₂]
    abel
  · intro _ _ _ hx₁ hx₂
    simp only [add_mul, mul_add, map_add, hx₁, hx₂]
    abel

/-- Any derivation `δ` of `B` lifts to `id ⊗ δ` in
`TauCeti.derivationLieAlgebra R (P ⊗[R] B)`. -/
theorem tensor_map_id_mem_derivationLieAlgebra {δ : Module.End R B}
    (hδ : δ ∈ TauCeti.derivationLieAlgebra R B) :
    TensorProduct.map (LinearMap.id : P →ₗ[R] P) δ ∈
      TauCeti.derivationLieAlgebra R (P ⊗[R] B) := by
  rw [tensor_mem_derivationLieAlgebra_iff_tmul]
  intro p₁ p₂ b₁ b₂
  have hδ' := TauCeti.mem_derivationLieAlgebra.mp hδ b₁ b₂
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, hδ', TensorProduct.tmul_add,
    Algebra.TensorProduct.tmul_mul_tmul]

/-- Any derivation `δ` of `P` lifts to `δ ⊗ id` in
`TauCeti.derivationLieAlgebra R (P ⊗[R] B)`. -/
theorem tensor_map_id_mem_derivationLieAlgebra_left {δ : Module.End R P}
    (hδ : δ ∈ TauCeti.derivationLieAlgebra R P) :
    TensorProduct.map δ (LinearMap.id : B →ₗ[R] B) ∈
      TauCeti.derivationLieAlgebra R (P ⊗[R] B) := by
  rw [tensor_mem_derivationLieAlgebra_iff_tmul]
  intro p₁ p₂ b₁ b₂
  have hδ' := TauCeti.mem_derivationLieAlgebra.mp hδ p₁ p₂
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, hδ', TensorProduct.add_tmul,
    Algebra.TensorProduct.tmul_mul_tmul]

end TensorRing

section TensorPermComm

variable {R P B : Type*} [CommSemiring R]
  [NonUnitalNonAssocSemiring P] [Module R P] [IsScalarTower R P P] [SMulCommClass R P P]
  [NonUnitalNonAssocCommSemiring B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

/-- If `P` is a left perm algebra and `B` is commutative, then `P ⊗[R] B` satisfies the left
permutative identity. -/
instance instIsLeftPermTensorProduct [IsLeftPerm P] : IsLeftPerm (P ⊗[R] B) where
  mul_left_perm x y z := by
    induction x using TensorProduct.inductionOn with
    | tmul p₁ b₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul p₂ b₂ =>
        induction z using TensorProduct.inductionOn with
        | tmul p₃ b₃ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_left_perm p₁ p₂ p₃, mul_comm b₁ b₂]
        | add z₁ z₂ hz₁ hz₂ => simp only [mul_add, hz₁, hz₂]
      | add y₁ y₂ hy₁ hy₂ => simp only [add_mul, mul_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, mul_add, hx₁, hx₂]

end TensorPermComm

section TensorPermCommRing

variable {R P B : Type*} [CommRing R]
  [NonUnitalNonAssocRing P] [Module R P] [IsScalarTower R P P] [SMulCommClass R P P]
  [NonUnitalCommRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- For any derivation `δ` of `P` and any `b : B` in a commutative `B`, `δ ⊗ R_b` is a
derivation of `P ⊗[R] B`. -/
theorem tensor_map_mulRight_mem_derivationLieAlgebra {δ : Module.End R P}
    (hδ : δ ∈ TauCeti.derivationLieAlgebra R P) (b : B) :
    TensorProduct.map δ (LinearMap.mulRight R b) ∈
      TauCeti.derivationLieAlgebra R (P ⊗[R] B) := by
  rw [tensor_mem_derivationLieAlgebra_iff_tmul]
  intro p₁ p₂ b₁ b₂
  have hδ' := TauCeti.mem_derivationLieAlgebra.mp hδ p₁ p₂
  simp only [TensorProduct.map_tmul, LinearMap.mulRight_apply, hδ', TensorProduct.add_tmul,
    Algebra.TensorProduct.tmul_mul_tmul]
  congr 2 <;> ac_rfl

/-- Any left derivation `δ` of `P` lifts to `δ ⊗ id` in `leftDerivationSubmodule R (P ⊗[R] B)`
when `B` is commutative. -/
theorem tensor_map_id_mem_leftDerivationSubmodule {δ : Module.End R P}
    (hδ : δ ∈ leftDerivationSubmodule R P) :
    TensorProduct.map δ (LinearMap.id : B →ₗ[R] B) ∈
      leftDerivationSubmodule R (P ⊗[R] B) := by
  rw [tensor_mem_leftDerivationSubmodule_iff_tmul]
  intro p₁ p₂ b₁ b₂
  have hδ' := mem_leftDerivationSubmodule.mp hδ p₁ p₂
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, hδ', TensorProduct.add_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_comm b₂ b₁]

/-- Any right derivation `δ` of `P` lifts to `δ ⊗ id` in `rightDerivationSubmodule R (P ⊗[R] B)`
when `B` is commutative. -/
theorem tensor_map_id_mem_rightDerivationSubmodule {δ : Module.End R P}
    (hδ : δ ∈ rightDerivationSubmodule R P) :
    TensorProduct.map δ (LinearMap.id : B →ₗ[R] B) ∈
      rightDerivationSubmodule R (P ⊗[R] B) := by
  rw [tensor_mem_rightDerivationSubmodule_iff_tmul]
  intro p₁ p₂ b₁ b₂
  have hδ' := mem_rightDerivationSubmodule.mp hδ p₁ p₂
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, hδ', TensorProduct.add_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_comm b₂ b₁]

end TensorPermCommRing

section TensorLeftPermDeriv

variable {R P B : Type*} [CommRing R]
  [NonUnitalRing P] [Module R P] [IsScalarTower R P P] [SMulCommClass R P P] [IsLeftPerm P]
  [NonUnitalCommRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- For a left perm associative algebra `P`, a commutative non-unital ring `B`, any `e : P`, and
any derivation `D` of `B`, the operator `R_e ⊗ D` belongs to
`leftDerivationSubmodule R (P ⊗[R] B)`. -/
theorem tensor_map_mulRight_deriv_mem_leftDerivationSubmodule (e : P) {D : Module.End R B}
    (hD : D ∈ TauCeti.derivationLieAlgebra R B) :
    TensorProduct.map (LinearMap.mulRight R e) D ∈ leftDerivationSubmodule R (P ⊗[R] B) := by
  rw [tensor_mem_leftDerivationSubmodule_iff_tmul]
  intro p₁ p₂ b₁ b₂
  have hD' := TauCeti.mem_derivationLieAlgebra.mp hD b₁ b₂
  have hp₁ : (p₁ * p₂) * e = p₁ * (p₂ * e) := mul_assoc p₁ p₂ e
  have hp₂ : (p₁ * p₂) * e = p₂ * (p₁ * e) := by rw [mul_left_perm p₁ p₂ e, mul_assoc]
  simp only [TensorProduct.map_tmul, LinearMap.mulRight_apply, hD', TensorProduct.tmul_add,
    Algebra.TensorProduct.tmul_mul_tmul]
  rw [add_comm ((p₁ * p₂ * e) ⊗ₜ[R] (D b₁ * b₂))]
  congr 1
  · rw [hp₁]
  · rw [hp₂, mul_comm (D b₁) b₂]

end TensorLeftPermDeriv

section TensorUnitalRight

variable {R P B : Type*} [CommSemiring R]
  [NonUnitalNonAssocSemiring P] [Module R P] [IsScalarTower R P P] [SMulCommClass R P P]
  [Semiring B] [Algebra R B]

/-- If `e : P` is a left unit in `P` and `B` is unital, then `e ⊗ₜ[R] 1` is a left unit in
`P ⊗[R] B`. -/
theorem tensor_isLeftUnit_tmul_one {e : P} (he : ∀ q : P, e * q = q) (z : P ⊗[R] B) :
    (e ⊗ₜ[R] (1 : B)) * z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul p b => rw [Algebra.TensorProduct.tmul_mul_tmul, he p, one_mul]
  | add x y hx hy => rw [mul_add, hx, hy]

end TensorUnitalRight

end TensorProducts

/-! ### 5. Concrete Witnesses over `ℚ` -/

namespace PermPolynomial

noncomputable section

/-- Explicit noncommutativity witness in `PermPolynomial ℚ`:
`ofPoly 1 * ofPoly X ≠ ofPoly X * ofPoly 1`. -/
theorem ofPoly_one_mul_X_ne :
    ofPoly (1 : ℚ[X]) * ofPoly Polynomial.X ≠ ofPoly Polynomial.X * ofPoly (1 : ℚ[X]) := by
  rw [ofPoly_one_mul, ofPoly_X_mul]
  intro h
  exact Polynomial.X_ne_zero (congrArg ofPoly.symm h)

/-- `PermPolynomial ℚ` is noncommutative. -/
theorem not_comm : ¬ ∀ p q : PermPolynomial ℚ, p * q = q * p :=
  fun h ↦ ofPoly_one_mul_X_ne (h (ofPoly 1) (ofPoly Polynomial.X))

/-- Explicit failure of the right permutative identity in `PermPolynomial ℚ`:
`1 * (X * 1) ≠ 1 * (1 * X)`. -/
theorem ofPoly_one_mul_X_mul_one_ne :
    ofPoly (1 : ℚ[X]) * (ofPoly Polynomial.X * ofPoly (1 : ℚ[X])) ≠
      ofPoly (1 : ℚ[X]) * (ofPoly (1 : ℚ[X]) * ofPoly Polynomial.X) := by
  rw [ofPoly_X_mul, mul_zero, ofPoly_one_mul, ofPoly_one_mul]
  intro h
  exact Polynomial.X_ne_zero (congrArg ofPoly.symm h.symm)

/-- `PermPolynomial ℚ` is not a right perm algebra. -/
theorem not_isRightPerm : ¬ IsRightPerm (PermPolynomial ℚ) := by
  intro h
  exact ofPoly_one_mul_X_mul_one_ne
    (h.mul_right_perm (ofPoly 1) (ofPoly Polynomial.X) (ofPoly 1))

private theorem tmul_ofPoly_X_pow_one_ne_zero (n : ℕ) :
    (ofPoly (R := ℚ) (Polynomial.X ^ n)) ⊗ₜ[ℚ] (1 : ℚ[X]) ≠ 0 := by
  let b := (basisMonomials ℚ).tensorProduct (Polynomial.basisMonomials ℚ)
  have hb : b (n, 0) = (ofPoly (R := ℚ) (Polynomial.X ^ n)) ⊗ₜ[ℚ] (1 : ℚ[X]) := by
    simp [b, Module.Basis.tensorProduct_apply, Polynomial.X_pow_eq_monomial]
  rw [← hb]
  exact b.ne_zero (n, 0)

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem derivative'_mem_derivationLieAlgebra :
    (Polynomial.derivative' (R := ℚ)).toLinearMap ∈ TauCeti.derivationLieAlgebra ℚ ℚ[X] := by
  rw [TauCeti.mem_derivationLieAlgebra]
  intro f g
  exact Polynomial.derivative_mul

/-- The derivation `id ⊗ d/dx` on `PermPolynomial ℚ ⊗[ℚ] ℚ[X]`. -/
@[expose]
def ratTensorDeriv : Module.End ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) :=
  TensorProduct.map LinearMap.id Polynomial.derivative'.toLinearMap

/-- Evaluation of `PermPolynomial.ratTensorDeriv` on pure tensors. -/
@[simp, grind =]
theorem ratTensorDeriv_tmul (p : PermPolynomial ℚ) (f : ℚ[X]) :
    ratTensorDeriv (p ⊗ₜ[ℚ] f) = p ⊗ₜ[ℚ] Polynomial.derivative f :=
  rfl

/-- `PermPolynomial.ratTensorDeriv` lies in
`TauCeti.derivationLieAlgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])`. -/
theorem ratTensorDeriv_mem_derivationLieAlgebra :
    ratTensorDeriv ∈ TauCeti.derivationLieAlgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) :=
  tensor_map_id_mem_derivationLieAlgebra derivative'_mem_derivationLieAlgebra

/-- `PermPolynomial.ratTensorDeriv` is nonzero. -/
theorem ratTensorDeriv_ne_zero : ratTensorDeriv ≠ 0 := by
  intro h
  have h1 : ratTensorDeriv (ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] Polynomial.X) = 0 := by
    rw [h]; rfl
  rw [ratTensorDeriv_tmul, Polynomial.derivative_X] at h1
  exact tmul_ofPoly_X_pow_one_ne_zero 0 (by simpa only [pow_zero] using h1)

/-- The derivation `leftMulX ⊗ id` on `PermPolynomial ℚ ⊗[ℚ] ℚ[X]`. -/
@[expose]
def ratTensorLeftMulXDeriv : Module.End ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) :=
  TensorProduct.map leftMulX LinearMap.id

/-- Evaluation of `PermPolynomial.ratTensorLeftMulXDeriv` on pure tensors. -/
@[simp, grind =]
theorem ratTensorLeftMulXDeriv_tmul (p : PermPolynomial ℚ) (f : ℚ[X]) :
    ratTensorLeftMulXDeriv (p ⊗ₜ[ℚ] f) = leftMulX p ⊗ₜ[ℚ] f :=
  rfl

/-- `PermPolynomial.ratTensorLeftMulXDeriv` lies in
`TauCeti.derivationLieAlgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])`. -/
theorem ratTensorLeftMulXDeriv_mem_derivationLieAlgebra :
    ratTensorLeftMulXDeriv ∈ TauCeti.derivationLieAlgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) :=
  tensor_map_id_mem_derivationLieAlgebra_left leftMulX_mem_derivationLieAlgebra

/-- `PermPolynomial.ratTensorLeftMulXDeriv` is nonzero. -/
theorem ratTensorLeftMulXDeriv_ne_zero : ratTensorLeftMulXDeriv ≠ 0 := by
  intro h
  have h1 : ratTensorLeftMulXDeriv (ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X])) = 0 := by
    rw [h]; rfl
  rw [ratTensorLeftMulXDeriv_tmul, leftMulX_apply, LinearEquiv.symm_apply_apply, mul_one] at h1
  exact tmul_ofPoly_X_pow_one_ne_zero 1 (by simpa only [pow_one] using h1)

/-- The derivation `(coeff n) ⊗ id` on `PermPolynomial ℚ ⊗[ℚ] ℚ[X]`, sending
`P ⊗ f ↦ (P.coeff n • X) ⊗ f`. -/
@[expose]
def ratTensorCoeffDeriv (n : ℕ) : Module.End ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) :=
  TensorProduct.map (coeffDeriv n) LinearMap.id

/-- Evaluation of `PermPolynomial.ratTensorCoeffDeriv` on pure tensors. -/
@[simp, grind =]
theorem ratTensorCoeffDeriv_tmul (n : ℕ) (p : PermPolynomial ℚ) (f : ℚ[X]) :
    ratTensorCoeffDeriv n (p ⊗ₜ[ℚ] f) = coeffDeriv n p ⊗ₜ[ℚ] f :=
  rfl

/-- For every `n : ℕ`, `PermPolynomial.ratTensorCoeffDeriv n` lies in
`TauCeti.derivationLieAlgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])`. -/
theorem ratTensorCoeffDeriv_mem_derivationLieAlgebra (n : ℕ) :
    ratTensorCoeffDeriv n ∈ TauCeti.derivationLieAlgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) :=
  tensor_map_id_mem_derivationLieAlgebra_left (coeffDeriv_mem_derivationLieAlgebra n)

/-- For every `n : ℕ`, `PermPolynomial.ratTensorCoeffDeriv n` is nonzero. -/
theorem ratTensorCoeffDeriv_ne_zero (n : ℕ) : ratTensorCoeffDeriv n ≠ 0 := by
  intro h
  have h1 : ratTensorCoeffDeriv n (ofPoly (Polynomial.X ^ n) ⊗ₜ[ℚ] (1 : ℚ[X])) = 0 := by
    rw [h]; rfl
  rw [ratTensorCoeffDeriv_tmul, coeffDeriv_apply, LinearEquiv.symm_apply_apply,
    Polynomial.coeff_X_pow_self, one_smul] at h1
  exact tmul_ofPoly_X_pow_one_ne_zero 1 (by simpa only [pow_one] using h1)

/-- The left derivation `(P ⊗ f) ↦ P(0) • (1 ⊗ f')` on `PermPolynomial ℚ ⊗[ℚ] ℚ[X]`. -/
def ratTensorEvalLeftDeriv : Module.End ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) :=
  TensorProduct.map (LinearMap.mulRight ℚ (ofPoly (1 : ℚ[X]))) Polynomial.derivative'.toLinearMap

/-- Action of `PermPolynomial.ratTensorEvalLeftDeriv` on pure tensors:
`(P ⊗ f) ↦ P(0) • (1 ⊗ f')`. -/
@[simp, grind =]
theorem ratTensorEvalLeftDeriv_tmul (p : PermPolynomial ℚ) (f : ℚ[X]) :
    ratTensorEvalLeftDeriv (p ⊗ₜ[ℚ] f) =
      (ofPoly.symm p).eval 0 • (ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] Polynomial.derivative f) := by
  change (p * ofPoly (1 : ℚ[X])) ⊗ₜ[ℚ] Polynomial.derivative f = _
  rw [mul_eq_eval_smul, ← TensorProduct.smul_tmul']

/-- `PermPolynomial.ratTensorEvalLeftDeriv` belongs to
`PermAlgebra.leftDerivationSubmodule ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])`. -/
theorem ratTensorEvalLeftDeriv_mem_leftDerivationSubmodule :
    ratTensorEvalLeftDeriv ∈ leftDerivationSubmodule ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) :=
  tensor_map_mulRight_deriv_mem_leftDerivationSubmodule (ofPoly (1 : ℚ[X]))
    derivative'_mem_derivationLieAlgebra

/-- `PermPolynomial.ratTensorEvalLeftDeriv` is nonzero. -/
theorem ratTensorEvalLeftDeriv_ne_zero : ratTensorEvalLeftDeriv ≠ 0 := by
  intro h
  have h1 : ratTensorEvalLeftDeriv (ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] Polynomial.X) = 0 := by
    rw [h]; rfl
  rw [ratTensorEvalLeftDeriv_tmul, LinearEquiv.symm_apply_apply, Polynomial.eval_one, one_smul,
    Polynomial.derivative_X] at h1
  exact tmul_ofPoly_X_pow_one_ne_zero 0 (by simpa only [pow_zero] using h1)

/-- `PermPolynomial.ratTensorEvalLeftDeriv` is NOT a right derivation of
`PermPolynomial ℚ ⊗[ℚ] ℚ[X]`. -/
theorem ratTensorEvalLeftDeriv_not_mem_rightDerivationSubmodule :
    ratTensorEvalLeftDeriv ∉ rightDerivationSubmodule ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) := by
  intro h
  let x : PermPolynomial ℚ ⊗[ℚ] ℚ[X] := ofPoly (Polynomial.X : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X])
  let y : PermPolynomial ℚ ⊗[ℚ] ℚ[X] := ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] (Polynomial.X : ℚ[X])
  have hxy := mem_rightDerivationSubmodule.mp h x y
  have hx_mul_y : x * y = 0 := by
    simp only [x, y, Algebra.TensorProduct.tmul_mul_tmul, ofPoly_X_mul, TensorProduct.zero_tmul]
  have hLx : ratTensorEvalLeftDeriv x = 0 := by
    simp only [x, ratTensorEvalLeftDeriv_tmul, LinearEquiv.symm_apply_apply, Polynomial.eval_X,
      zero_smul]
  have hLy : ratTensorEvalLeftDeriv y = ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X]) := by
    simp only [y, ratTensorEvalLeftDeriv_tmul, LinearEquiv.symm_apply_apply, Polynomial.eval_one,
      one_smul, Polynomial.derivative_X]
  rw [hx_mul_y, map_zero, hLx, zero_mul, zero_add, hLy] at hxy
  have hLy_mul_x : (ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X])) * x =
      ofPoly (Polynomial.X : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X]) := by
    simp only [x, Algebra.TensorProduct.tmul_mul_tmul, ofPoly_one_mul, mul_one]
  rw [hLy_mul_x] at hxy
  exact tmul_ofPoly_X_pow_one_ne_zero 1 (by simpa only [pow_one] using hxy.symm)

end

end PermPolynomial

end PermAlgebra
