module

public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Conformal Algebras, Mode Products, Conformal Transpose, and Morphisms

This module develops the foundational carrier, mode products, conformal transpose involution,
conformal derivations, and morphisms/equivalences for conformal algebras over an arbitrary
commutative ring `R`, following V. Kac (*Vertex Algebras for Beginners*, 2nd ed., 1998) and
A. D'Andrea and V. Kac (*Selecta Math.*, 1998). An `R[∂]`-module `A` is modeled on canonical
Mathlib carriers via `[Module R A] [Module R[X] A] [IsScalarTower R R[X] A]`, where
`Polynomial.X : R[X]` acts as the translation operator `∂`. A conformal `λ`-product
`ConformalProd R A` is an `R`-bilinear map `A →ₗ[R] A →ₗ[R] PolynomialModule R[X] A` satisfying
conformal sesquilinearity.

## Main declarations

- `ConformalAlgebra.ConformalProd`, `ConformalAlgebra.ConformalProd.coeffProd`,
  `ConformalAlgebra.ConformalProd.zerothProd`, `ConformalAlgebra.ConformalProd.divPowProd`,
  `ConformalAlgebra.ConformalProd.leftZerothEnd`, `ConformalAlgebra.ConformalProd.op`: conformal
  `λ`-products, polynomial-coefficient maps, zeroth product `(a ∘_λ b)|_{λ = 0}`, divided-power
  `n`-th products, `R[∂]`-linear left zeroth multiplication, and the conformal transpose involution
  `b ∘_{-∂ - λ} a`.
- `ConformalAlgebra.IsConformalDerivation`, `ConformalAlgebra.partialLinearMap`,
  `ConformalAlgebra.isConformalDerivation_partial`, `ConformalAlgebra.ConformalHom`,
  `ConformalAlgebra.ConformalEquiv`, `ConformalAlgebra.ConformalPairEquiv`: conformal derivations,
  the canonical translation derivation `∂`, and morphisms and equivalences of single and paired
  conformal algebras.

## References

* Lamei Yuan, Hao Fang, *On transposed Poisson conformal algebras*, arXiv:2603.14735 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial

namespace ConformalAlgebra

/-! ### 1. Conformal `λ`-Products and Sesquilinearity -/

/-- The conformal transpose polynomial `-∂ - λ = -C X - X` in `R[∂][λ] = R[X][X]`. -/
def transposePoly (R : Type*) [CommRing R] : R[X][X] :=
  -C (X : R[X]) - X

theorem transposePoly_def (R : Type*) [CommRing R] :
    transposePoly R = -C (X : R[X]) - X := by rfl

/-- A *conformal `λ`-product* on an `R[∂]`-module `A` (where `Polynomial.X : R[X]` acts as `∂`) is
an `R`-bilinear map `A →ₗ[R] A →ₗ[R] PolynomialModule R[X] A` satisfying conformal
sesquilinearity `(∂ a) ∘_λ b = -λ (a ∘_λ b)` and `a ∘_λ (∂ b) = (∂ + λ)(a ∘_λ b)`. -/
@[ext]
structure ConformalProd (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    [Module R[X] A] where
  /-- Underlying `R`-bilinear `λ`-multiplication `A →ₗ[R] A →ₗ[R] A[λ]`. -/
  toLinearMap : A →ₗ[R] A →ₗ[R] PolynomialModule R[X] A
  /-- Left sesquilinearity `(∂ a) ∘_λ b = -λ (a ∘_λ b)`. -/
  map_partial_left' : ∀ a b : A,
    toLinearMap ((X : R[X]) • a) b = -(X : R[X][X]) • toLinearMap a b
  /-- Right sesquilinearity `a ∘_λ (∂ b) = (∂ + λ)(a ∘_λ b)`. -/
  map_partial_right' : ∀ a b : A,
    toLinearMap a ((X : R[X]) • b) = (C (X : R[X]) + X : R[X][X]) • toLinearMap a b

section ConformalProdBasic

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]

/-- Coercion of a `ConformalProd` to a binary function `A → A → PolynomialModule R[X] A`. -/
instance ConformalProd.instDFunLike :
    DFunLike (ConformalProd R A) A (fun _ ↦ A → PolynomialModule R[X] A) where
  coe c a b := c.toLinearMap a b
  coe_injective c₁ c₂ h := by
    rcases c₁ with ⟨f₁, _, _⟩
    rcases c₂ with ⟨f₂, _, _⟩
    congr
    exact LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ congr_fun (congr_fun h a) b

@[simp, grind =]
theorem ConformalProd.toLinearMap_apply (c : ConformalProd R A) (a b : A) :
    c.toLinearMap a b = c a b := by rfl

theorem ConformalProd.ext_apply {c₁ c₂ : ConformalProd R A}
    (h : ∀ a b : A, c₁ a b = c₂ a b) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ fun a ↦ funext (h a)

/-- Left sesquilinearity `(∂ a) ∘_λ b = -λ (a ∘_λ b)`. -/
@[simp]
theorem ConformalProd.map_partial_left (c : ConformalProd R A) (a b : A) :
    c ((X : R[X]) • a) b = -(X : R[X][X]) • c a b :=
  c.map_partial_left' a b

/-- Right sesquilinearity `a ∘_λ (∂ b) = (∂ + λ)(a ∘_λ b)`. -/
@[simp]
theorem ConformalProd.map_partial_right (c : ConformalProd R A) (a b : A) :
    c a ((X : R[X]) • b) = (C (X : R[X]) + X : R[X][X]) • c a b :=
  c.map_partial_right' a b

@[simp]
theorem ConformalProd.map_zero_left (c : ConformalProd R A) (b : A) : c 0 b = 0 :=
  LinearMap.congr_fun c.toLinearMap.map_zero b

@[simp]
theorem ConformalProd.map_zero_right (c : ConformalProd R A) (a : A) : c a 0 = 0 :=
  (c.toLinearMap a).map_zero

@[simp]
theorem ConformalProd.map_add_left (c : ConformalProd R A) (a₁ a₂ b : A) :
    c (a₁ + a₂) b = c a₁ b + c a₂ b :=
  LinearMap.congr_fun (c.toLinearMap.map_add a₁ a₂) b

@[simp]
theorem ConformalProd.map_add_right (c : ConformalProd R A) (a b₁ b₂ : A) :
    c a (b₁ + b₂) = c a b₁ + c a b₂ :=
  (c.toLinearMap a).map_add b₁ b₂

@[simp]
theorem ConformalProd.map_neg_left (c : ConformalProd R A) (a b : A) :
    c (-a) b = -c a b :=
  LinearMap.congr_fun (c.toLinearMap.map_neg a) b

@[simp]
theorem ConformalProd.map_neg_right (c : ConformalProd R A) (a b : A) :
    c a (-b) = -c a b :=
  (c.toLinearMap a).map_neg b

@[simp]
theorem ConformalProd.map_sub_left (c : ConformalProd R A) (a₁ a₂ b : A) :
    c (a₁ - a₂) b = c a₁ b - c a₂ b :=
  LinearMap.congr_fun (c.toLinearMap.map_sub a₁ a₂) b

@[simp]
theorem ConformalProd.map_sub_right (c : ConformalProd R A) (a b₁ b₂ : A) :
    c a (b₁ - b₂) = c a b₁ - c a b₂ :=
  (c.toLinearMap a).map_sub b₁ b₂

@[simp]
theorem ConformalProd.map_smul_left (c : ConformalProd R A) (r : R) (a b : A) :
    c (r • a) b = r • c a b :=
  LinearMap.congr_fun (c.toLinearMap.map_smul r a) b

@[simp]
theorem ConformalProd.map_smul_right (c : ConformalProd R A) (r : R) (a b : A) :
    c a (r • b) = r • c a b :=
  (c.toLinearMap a).map_smul r b

/-- Outer translation identity `∂(a ∘_λ b) = (∂ a) ∘_λ b + a ∘_λ (∂ b)`. -/
theorem ConformalProd.partial_apply (c : ConformalProd R A) (a b : A) :
    (X : R[X]) • c a b = c ((X : R[X]) • a) b + c a ((X : R[X]) • b) := by
  rw [c.map_partial_left, c.map_partial_right, ← add_smul]
  have h : -(X : R[X][X]) + (C (X : R[X]) + X) = C (X : R[X]) := by ring
  rw [h, Polynomial.C_eq_algebraMap, IsScalarTower.algebraMap_smul]

instance ConformalProd.instZero : Zero (ConformalProd R A) where
  zero := ⟨0, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

instance ConformalProd.instInhabited : Inhabited (ConformalProd R A) := ⟨0⟩

instance ConformalProd.instAdd : Add (ConformalProd R A) where
  add c₁ c₂ :=
    { toLinearMap := c₁.toLinearMap + c₂.toLinearMap
      map_partial_left' := fun a b ↦ by
        simp [c₁.map_partial_left, c₂.map_partial_left, smul_add]
      map_partial_right' := fun a b ↦ by
        simp [c₁.map_partial_right, c₂.map_partial_right, smul_add] }

instance ConformalProd.instNeg : Neg (ConformalProd R A) where
  neg c :=
    { toLinearMap := -c.toLinearMap
      map_partial_left' := fun a b ↦ by simp [c.map_partial_left]
      map_partial_right' := fun a b ↦ by simp [c.map_partial_right] }

instance ConformalProd.instSub : Sub (ConformalProd R A) where
  sub c₁ c₂ :=
    { toLinearMap := c₁.toLinearMap - c₂.toLinearMap
      map_partial_left' := fun a b ↦ by
        simp [c₁.map_partial_left, c₂.map_partial_left, smul_sub]
      map_partial_right' := fun a b ↦ by
        simp [c₁.map_partial_right, c₂.map_partial_right, smul_sub] }

@[simp, grind =]
theorem ConformalProd.zero_apply (a b : A) : (0 : ConformalProd R A) a b = 0 := by rfl

@[simp, grind =]
theorem ConformalProd.add_apply (c₁ c₂ : ConformalProd R A) (a b : A) :
    (c₁ + c₂) a b = c₁ a b + c₂ a b := by rfl

@[simp, grind =]
theorem ConformalProd.neg_apply (c : ConformalProd R A) (a b : A) : (-c) a b = -c a b := by rfl

@[simp, grind =]
theorem ConformalProd.sub_apply (c₁ c₂ : ConformalProd R A) (a b : A) :
    (c₁ - c₂) a b = c₁ a b - c₂ a b := by rfl

instance ConformalProd.instAddCommGroup : AddCommGroup (ConformalProd R A) where
  add_assoc _ _ _ := ConformalProd.ext_apply fun _ _ ↦ add_assoc _ _ _
  zero_add _ := ConformalProd.ext_apply fun _ _ ↦ zero_add _
  add_zero _ := ConformalProd.ext_apply fun _ _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ConformalProd.ext_apply fun _ _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ConformalProd.ext_apply fun _ _ ↦ sub_eq_add_neg _ _
  add_comm _ _ := ConformalProd.ext_apply fun _ _ ↦ add_comm _ _

@[simp, grind =]
theorem ConformalProd.nsmul_apply (n : ℕ) (c : ConformalProd R A) (a b : A) :
    (n • c) a b = n • c a b := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, add_apply, ih]

/-- Evaluation at `λ = 0` via `PolynomialModule.eval 0` extracts the constant coefficient. -/
theorem ConformalProd.eval_zero_eq_coeff_zero (c : ConformalProd R A) (a b : A) :
    PolynomialModule.eval (0 : R[X]) (c a b) = (c a b).coeff 0 := by
  induction c a b using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, PolynomialModule.coeff_add, _root_.add_apply, hp, hq]
  | single i m =>
    cases i with
    | zero => simp
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]

end ConformalProdBasic

/-! ### 2. Mode Maps and Conformal Transpose -/

section ConformalProdTower

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

private lemma coeff_smul_base_polyModule (r : R) (p : PolynomialModule R[X] A) (n : ℕ) :
    (r • p).coeff n = r • p.coeff n := by
  rw [← IsScalarTower.algebraMap_smul R[X] r p, ← IsScalarTower.algebraMap_smul R[X] r (p.coeff n)]
  rfl

/-- The `n`-th polynomial-coefficient map `(a, b) ↦ coeff_n(a ∘_λ b)` as an `R`-bilinear map. -/
def ConformalProd.coeffProd (c : ConformalProd R A) (n : ℕ) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun a b ↦ (c a b).coeff n)
    (fun _ _ _ ↦ by simp)
    (fun r a b ↦ by rw [c.map_smul_left, coeff_smul_base_polyModule])
    (fun _ _ _ ↦ by simp)
    (fun r a b ↦ by rw [c.map_smul_right, coeff_smul_base_polyModule])

theorem ConformalProd.coeffProd_def (c : ConformalProd R A) (n : ℕ) :
    c.coeffProd n = LinearMap.mk₂ R (fun a b ↦ (c a b).coeff n)
      (fun _ _ _ ↦ by simp)
      (fun r a b ↦ by rw [c.map_smul_left, coeff_smul_base_polyModule])
      (fun _ _ _ ↦ by simp)
      (fun r a b ↦ by rw [c.map_smul_right, coeff_smul_base_polyModule]) := by rfl

@[simp, grind =]
theorem ConformalProd.coeffProd_apply (c : ConformalProd R A) (n : ℕ) (a b : A) :
    c.coeffProd n a b = (c a b).coeff n := by rfl

/-- The zeroth product `a_{(0)} b = (a ∘_λ b)|_{λ = 0}` as an `R`-bilinear map. -/
def ConformalProd.zerothProd (c : ConformalProd R A) : A →ₗ[R] A →ₗ[R] A :=
  c.coeffProd 0

theorem ConformalProd.zerothProd_def (c : ConformalProd R A) :
    c.zerothProd = c.coeffProd 0 := by rfl

@[simp, grind =]
theorem ConformalProd.zerothProd_apply (c : ConformalProd R A) (a b : A) :
    c.zerothProd a b = (c a b).coeff 0 := by rfl

/-- Left translation annihilates the zeroth product: `(∂ a)_{(0)} b = 0`. -/
theorem ConformalProd.zerothProd_partial_left (c : ConformalProd R A) (a b : A) :
    c.zerothProd ((X : R[X]) • a) b = 0 := by
  rw [zerothProd_apply, c.map_partial_left, neg_smul]
  have hneg : (-((X : R[X][X]) • c a b)).coeff 0 = -(((X : R[X][X]) • c a b).coeff 0) := by
    rw [← neg_one_smul R ((X : R[X][X]) • c a b), coeff_smul_base_polyModule, neg_one_smul]
  rw [hneg]
  have hX : (X : R[X][X]) = Polynomial.monomial 1 1 := Polynomial.monomial_one_one_eq_X.symm
  rw [hX, PolynomialModule.monomial_smul_apply]
  simp

/-- Right translation commutes with left multiplication by the zeroth product:
`a_{(0)} (∂ b) = ∂ (a_{(0)} b)`. -/
theorem ConformalProd.zerothProd_partial_right (c : ConformalProd R A) (a b : A) :
    c.zerothProd a ((X : R[X]) • b) = (X : R[X]) • c.zerothProd a b := by
  rw [zerothProd_apply, c.map_partial_right, add_smul, PolynomialModule.coeff_add,
    _root_.add_apply]
  have hC : (C (X : R[X]) : R[X][X]) = Polynomial.monomial 0 (X : R[X]) := rfl
  have hX : (X : R[X][X]) = Polynomial.monomial 1 1 := Polynomial.monomial_one_one_eq_X.symm
  rw [hC, hX, PolynomialModule.monomial_smul_apply, PolynomialModule.monomial_smul_apply]
  simp [zerothProd_apply]

/-- The *divided-power `n`-th product* `a_{(n)} b = n! • coeff_n(a ∘_λ b)`. -/
def ConformalProd.divPowProd (c : ConformalProd R A) (n : ℕ) : A →ₗ[R] A →ₗ[R] A :=
  (Nat.factorial n : R) • c.coeffProd n

theorem ConformalProd.divPowProd_def (c : ConformalProd R A) (n : ℕ) :
    c.divPowProd n = (Nat.factorial n : R) • c.coeffProd n := by rfl

@[simp, grind =]
theorem ConformalProd.divPowProd_apply (c : ConformalProd R A) (n : ℕ) (a b : A) :
    c.divPowProd n a b = (Nat.factorial n : R) • (c a b).coeff n := by rfl

instance ConformalProd.instSMul : SMul R (ConformalProd R A) where
  smul r c :=
    { toLinearMap := r • c.toLinearMap
      map_partial_left' := fun a b ↦ by
        simp only [LinearMap.smul_apply, toLinearMap_apply, c.map_partial_left]
        exact smul_comm r (-(X : R[X][X])) (c a b)
      map_partial_right' := fun a b ↦ by
        simp only [LinearMap.smul_apply, toLinearMap_apply, c.map_partial_right]
        exact smul_comm r (C (X : R[X]) + X : R[X][X]) (c a b) }

@[simp, grind =]
theorem ConformalProd.smul_apply (r : R) (c : ConformalProd R A) (a b : A) :
    (r • c) a b = r • c a b := by rfl

instance ConformalProd.instModule : Module R (ConformalProd R A) where
  one_smul c := ConformalProd.ext_apply fun a b ↦ one_smul R (c a b)
  mul_smul r s c := ConformalProd.ext_apply fun a b ↦ mul_smul r s (c a b)
  smul_zero r := ConformalProd.ext_apply fun _ _ ↦ smul_zero r
  smul_add r c₁ c₂ := ConformalProd.ext_apply fun a b ↦ smul_add r (c₁ a b) (c₂ a b)
  add_smul r s c := ConformalProd.ext_apply fun a b ↦ add_smul r s (c a b)
  zero_smul c := ConformalProd.ext_apply fun a b ↦ zero_smul R (c a b)

/-- Left polynomial sesquilinearity `(P(∂) a) ∘_λ b = P(-λ)(a ∘_λ b)`. -/
theorem ConformalProd.map_poly_left (c : ConformalProd R A) (P : R[X]) (a b : A) :
    c (P • a) b = (P.aeval (-(X : R[X][X]))) • c a b := by
  induction P using Polynomial.induction_on with
  | C r =>
    rw [aeval_C, C_eq_algebraMap, algebraMap_smul, c.map_smul_left]
    rw [← IsScalarTower.algebraMap_smul R[X] r (c a b),
      ← IsScalarTower.algebraMap_smul R[X][X] (algebraMap R R[X] r) (c a b)]
    rfl
  | add p q hp hq =>
    rw [add_smul, c.map_add_left, hp, hq, map_add, add_smul]
  | monomial n r ih =>
    have hmul : C r * (X : R[X]) ^ (n + 1) = X * (C r * X ^ n) := by ring
    rw [hmul, mul_smul, c.map_partial_left, ih]
    have hae : (X * (C r * (X : R[X]) ^ n)).aeval (-(X : R[X][X])) =
        (C r * X ^ n).aeval (-(X : R[X][X])) * (-(X : R[X][X])) := by
      rw [map_mul, aeval_X, mul_comm]
    rw [hae, mul_comm _ (-(X : R[X][X])), mul_smul]

/-- Right polynomial sesquilinearity `a ∘_λ (Q(∂) b) = Q(∂ + λ)(a ∘_λ b)`. -/
theorem ConformalProd.map_poly_right (c : ConformalProd R A) (Q : R[X]) (a b : A) :
    c a (Q • b) = (Q.aeval (C (X : R[X]) + X : R[X][X])) • c a b := by
  induction Q using Polynomial.induction_on with
  | C r =>
    rw [aeval_C, C_eq_algebraMap, algebraMap_smul, c.map_smul_right]
    rw [← IsScalarTower.algebraMap_smul R[X] r (c a b),
      ← IsScalarTower.algebraMap_smul R[X][X] (algebraMap R R[X] r) (c a b)]
    rfl
  | add p q hp hq =>
    rw [add_smul, c.map_add_right, hp, hq, map_add, add_smul]
  | monomial n r ih =>
    have hmul : C r * (X : R[X]) ^ (n + 1) = X * (C r * X ^ n) := by ring
    rw [hmul, mul_smul, c.map_partial_right, ih]
    have hae : (X * (C r * (X : R[X]) ^ n)).aeval (C (X : R[X]) + X : R[X][X]) =
        (C (X : R[X]) + X : R[X][X]) * (C r * X ^ n).aeval (C (X : R[X]) + X : R[X][X]) := by
      rw [map_mul, aeval_X]
    rw [hae, mul_smul]

/-- Left multiplication by `h` under the zeroth product as an `R[∂]`-linear endomorphism
`x ↦ (h ∘_λ x)|_{λ = 0}`. -/
def ConformalProd.leftZerothEnd (c : ConformalProd R A) (h : A) : A →ₗ[R[X]] A where
  toFun x := c.zerothProd h x
  map_add' _ _ := by simp
  map_smul' P x := by
    simp only [RingHom.id_apply]
    induction P using Polynomial.induction_on with
    | C r =>
      rw [C_eq_algebraMap, algebraMap_smul, algebraMap_smul]
      exact (c.zerothProd h).map_smul r x
    | add p q hp hq =>
      rw [add_smul, map_add, hp, hq, add_smul]
    | monomial n r ih =>
      have hmul : C r * (X : R[X]) ^ (n + 1) = X * (C r * X ^ n) := by ring
      rw [hmul, mul_smul, c.zerothProd_partial_right, ih, ← mul_smul]

@[simp, grind =]
theorem ConformalProd.leftZerothEnd_apply (c : ConformalProd R A) (h x : A) :
    c.leftZerothEnd h x = c.zerothProd h x := by rfl

/-- The *conformal transpose* `c.op` defined by `(c.op) a b = b ∘_{-∂ - λ} a` via
`PolynomialModule.comp (transposePoly R) (c b a)`. -/
def ConformalProd.op (c : ConformalProd R A) : ConformalProd R A where
  toLinearMap :=
    LinearMap.mk₂ R (fun a b ↦ PolynomialModule.comp (transposePoly R) (c b a))
      (fun _ _ _ ↦ by simp [map_add])
      (fun r a b ↦ by
        rw [c.map_smul_right, ← IsScalarTower.algebraMap_smul R[X] r (c b a),
          LinearMap.map_smul, IsScalarTower.algebraMap_smul])
      (fun _ _ _ ↦ by simp [map_add])
      (fun r a b ↦ by
        rw [c.map_smul_left, ← IsScalarTower.algebraMap_smul R[X] r (c b a),
          LinearMap.map_smul, IsScalarTower.algebraMap_smul])
  map_partial_left' a b := by
    dsimp
    rw [c.map_partial_right, PolynomialModule.comp_smul]
    have hcomp : (C (X : R[X]) + X : R[X][X]).comp (transposePoly R) = -(X : R[X][X]) := by
      rw [transposePoly_def, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
      ring
    rw [hcomp]
  map_partial_right' a b := by
    dsimp
    rw [c.map_partial_left, PolynomialModule.comp_smul]
    have hcomp : (-(X : R[X][X])).comp (transposePoly R) = (C (X : R[X]) + X : R[X][X]) := by
      rw [transposePoly_def, Polynomial.neg_comp, Polynomial.X_comp]
      ring
    rw [hcomp]

theorem ConformalProd.op_def (c : ConformalProd R A) (a b : A) :
    c.op a b = PolynomialModule.comp (transposePoly R) (c b a) := by rfl

@[simp]
theorem ConformalProd.op_zero : (0 : ConformalProd R A).op = 0 :=
  ConformalProd.ext_apply fun a b ↦ by simp [ConformalProd.op_def]

@[simp]
theorem ConformalProd.op_add (c₁ c₂ : ConformalProd R A) : (c₁ + c₂).op = c₁.op + c₂.op :=
  ConformalProd.ext_apply fun a b ↦ by simp [ConformalProd.op_def]

@[simp]
theorem ConformalProd.op_neg (c : ConformalProd R A) : (-c).op = -c.op :=
  ConformalProd.ext_apply fun a b ↦ by simp [ConformalProd.op_def]

@[simp]
theorem ConformalProd.op_sub (c₁ c₂ : ConformalProd R A) : (c₁ - c₂).op = c₁.op - c₂.op :=
  ConformalProd.ext_apply fun a b ↦ by simp [ConformalProd.op_def]

end ConformalProdTower

private lemma transposePoly_comp_self (R : Type*) [CommRing R] :
    (transposePoly R).comp (transposePoly R) = (X : R[X][X]) := by
  rw [transposePoly_def, Polynomial.sub_comp, Polynomial.neg_comp, Polynomial.C_comp,
    Polynomial.X_comp]
  ring

/-- Conformal transpose is an involution: `(c.op).op = c`. -/
@[simp]
theorem ConformalProd.op_op {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [Module R[X] A] [IsScalarTower R R[X] A] (c : ConformalProd R A) : c.op.op = c := by
  refine ConformalProd.ext_apply fun a b ↦ ?_
  rw [op_def, op_def]
  induction c a b using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | single i m =>
    rw [PolynomialModule.comp_single, PolynomialModule.comp_smul, PolynomialModule.comp_single,
      Polynomial.pow_comp, transposePoly_comp_self, pow_zero, one_smul,
      ← Polynomial.monomial_one_right_eq_X_pow, PolynomialModule.monomial_smul_single, add_zero,
      one_smul]

/-! ### 3. Conformal Derivations, Morphisms, and Equivalences -/

/-- The canonical translation `R[∂]`-linear endomorphism `∂ = (X : R[X]) • -` on `A`. -/
def partialLinearMap (R A : Type*) [CommRing R] [AddCommGroup A] [Module R[X] A] :
    A →ₗ[R[X]] A :=
  Algebra.lsmul R[X] R[X] A (X : R[X])

section PolyModuleHelpers

variable {R A B C : Type*} [CommRing R] [AddCommGroup A] [Module R[X] A]
  [AddCommGroup B] [Module R[X] B] [AddCommGroup C] [Module R[X] C]

@[simp, grind =]
theorem partialLinearMap_apply (a : A) : partialLinearMap R A a = (X : R[X]) • a := by rfl

private lemma polyModule_map_id (q : PolynomialModule R[X] A) :
    PolynomialModule.map R[X] (LinearMap.id : A →ₗ[R[X]] A) q = q := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | single n w => simp

private lemma polyModule_map_comp (f : A →ₗ[R[X]] B) (g : B →ₗ[R[X]] C)
    (q : PolynomialModule R[X] A) :
    PolynomialModule.map R[X] g (PolynomialModule.map R[X] f q) =
      PolynomialModule.map R[X] (g.comp f) q := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single n w => simp

end PolyModuleHelpers

section DerivationsAndMorphisms

variable {R A B C : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [AddCommGroup B] [Module R B] [Module R[X] B]
  [AddCommGroup C] [Module R C] [Module R[X] C]

/-- An `R[∂]`-linear endomorphism `D : A →ₗ[R[X]] A` is a *conformal derivation* of `(A, c)` if
`D(a ∘_λ b) = D(a) ∘_λ b + a ∘_λ D(b)` for all `a, b ∈ A`. -/
def IsConformalDerivation (c : ConformalProd R A) (D : A →ₗ[R[X]] A) : Prop :=
  ∀ a b : A, PolynomialModule.map R[X] D (c a b) = c (D a) b + c a (D b)

theorem isConformalDerivation_def (c : ConformalProd R A) (D : A →ₗ[R[X]] A) :
    IsConformalDerivation c D =
      ∀ a b : A, PolynomialModule.map R[X] D (c a b) = c (D a) b + c a (D b) := by rfl

@[simp, grind =]
theorem isConformalDerivation_iff {c : ConformalProd R A} {D : A →ₗ[R[X]] A} :
    IsConformalDerivation c D ↔
      ∀ a b : A, PolynomialModule.map R[X] D (c a b) = c (D a) b + c a (D b) := Iff.rfl

/-- The translation endomorphism `∂` is a conformal derivation of every conformal algebra. -/
theorem isConformalDerivation_partial (c : ConformalProd R A) :
    IsConformalDerivation c (partialLinearMap R A) := by
  intro a b
  rw [partialLinearMap_apply, partialLinearMap_apply, ← c.partial_apply]
  induction c a b using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, smul_add, hx, hy]
  | single n w =>
    rw [PolynomialModule.map_single, partialLinearMap_apply, PolynomialModule.single_smul]

/-- A morphism of conformal algebras `(A, c₁) → (B, c₂)`. -/
@[ext]
structure ConformalHom (c₁ : ConformalProd R A) (c₂ : ConformalProd R B) where
  /-- Underlying `R[∂]`-linear map `A →ₗ[R[X]] B`. -/
  toLinearMap : A →ₗ[R[X]] B
  /-- Preservation of conformal `λ`-products. -/
  map_prod' : ∀ a b : A,
    PolynomialModule.map R[X] toLinearMap (c₁ a b) = c₂ (toLinearMap a) (toLinearMap b)

/-- An isomorphism of conformal algebras `(A, c₁) ≃ (B, c₂)`. -/
@[ext]
structure ConformalEquiv (c₁ : ConformalProd R A) (c₂ : ConformalProd R B) where
  /-- Underlying `R[∂]`-linear isomorphism `A ≃ₗ[R[X]] B`. -/
  toLinearEquiv : A ≃ₗ[R[X]] B
  /-- Preservation of conformal `λ`-products. -/
  map_prod' : ∀ a b : A,
    PolynomialModule.map R[X] toLinearEquiv.toLinearMap (c₁ a b) =
      c₂ (toLinearEquiv a) (toLinearEquiv b)

/-- An isomorphism between conformal structures equipped with two conformal `λ`-operations
`(A, circ₁, br₁) ≃ (B, circ₂, br₂)` (such as Poisson or transposed Poisson conformal algebras). -/
@[ext]
structure ConformalPairEquiv (circ₁ br₁ : ConformalProd R A) (circ₂ br₂ : ConformalProd R B) where
  /-- Underlying `R[∂]`-linear isomorphism `A ≃ₗ[R[X]] B`. -/
  toLinearEquiv : A ≃ₗ[R[X]] B
  /-- Preservation of the first conformal `λ`-operation. -/
  map_circ' : ∀ a b : A,
    PolynomialModule.map R[X] toLinearEquiv.toLinearMap (circ₁ a b) =
      circ₂ (toLinearEquiv a) (toLinearEquiv b)
  /-- Preservation of the second conformal `λ`-operation. -/
  map_br' : ∀ a b : A,
    PolynomialModule.map R[X] toLinearEquiv.toLinearMap (br₁ a b) =
      br₂ (toLinearEquiv a) (toLinearEquiv b)

/-- Identity isomorphism of a paired conformal structure. -/
def ConformalPairEquiv.refl (circ br : ConformalProd R A) : ConformalPairEquiv circ br circ br where
  toLinearEquiv := LinearEquiv.refl R[X] A
  map_circ' a b := polyModule_map_id (circ a b)
  map_br' a b := polyModule_map_id (br a b)

/-- Symmetry of `ConformalPairEquiv`. -/
def ConformalPairEquiv.symm {circ₁ br₁ : ConformalProd R A} {circ₂ br₂ : ConformalProd R B}
    (e : ConformalPairEquiv circ₁ br₁ circ₂ br₂) : ConformalPairEquiv circ₂ br₂ circ₁ br₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_circ' x y := by
    have h := congr_arg (PolynomialModule.map R[X] e.toLinearEquiv.symm.toLinearMap)
      (e.map_circ' (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    simp only [LinearEquiv.apply_symm_apply] at h
    rw [polyModule_map_comp, LinearEquiv.symm_comp] at h
    exact h.symm.trans (polyModule_map_id _)
  map_br' x y := by
    have h := congr_arg (PolynomialModule.map R[X] e.toLinearEquiv.symm.toLinearMap)
      (e.map_br' (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    simp only [LinearEquiv.apply_symm_apply] at h
    rw [polyModule_map_comp, LinearEquiv.symm_comp] at h
    exact h.symm.trans (polyModule_map_id _)

/-- Composition of `ConformalPairEquiv`s. -/
def ConformalPairEquiv.trans {circ₁ br₁ : ConformalProd R A} {circ₂ br₂ : ConformalProd R B}
    {circ₃ br₃ : ConformalProd R C}
    (e₁ : ConformalPairEquiv circ₁ br₁ circ₂ br₂) (e₂ : ConformalPairEquiv circ₂ br₂ circ₃ br₃) :
    ConformalPairEquiv circ₁ br₁ circ₃ br₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_circ' a b := by
    have h := congr_arg (PolynomialModule.map R[X] e₂.toLinearEquiv.toLinearMap)
      (e₁.map_circ' a b)
    rw [polyModule_map_comp] at h
    exact h.trans (e₂.map_circ' _ _)
  map_br' a b := by
    have h := congr_arg (PolynomialModule.map R[X] e₂.toLinearEquiv.toLinearMap)
      (e₁.map_br' a b)
    rw [polyModule_map_comp] at h
    exact h.trans (e₂.map_br' _ _)

/-- The identity paired isomorphism acts by the identity linear equivalence. -/
theorem ConformalPairEquiv.toLinearEquiv_refl (circ br : ConformalProd R A) :
    (ConformalPairEquiv.refl circ br).toLinearEquiv = LinearEquiv.refl R[X] A := by rfl

/-- The underlying linear equivalence of the inverse paired isomorphism is the inverse. -/
theorem ConformalPairEquiv.toLinearEquiv_symm {circ₁ br₁ : ConformalProd R A}
    {circ₂ br₂ : ConformalProd R B} (e : ConformalPairEquiv circ₁ br₁ circ₂ br₂) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := by rfl

/-- The underlying linear equivalence of a composition is the composition of the underlying maps. -/
theorem ConformalPairEquiv.toLinearEquiv_trans {circ₁ br₁ : ConformalProd R A}
    {circ₂ br₂ : ConformalProd R B} {circ₃ br₃ : ConformalProd R C}
    (e₁ : ConformalPairEquiv circ₁ br₁ circ₂ br₂) (e₂ : ConformalPairEquiv circ₂ br₂ circ₃ br₃) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := by rfl

end DerivationsAndMorphisms

end ConformalAlgebra
