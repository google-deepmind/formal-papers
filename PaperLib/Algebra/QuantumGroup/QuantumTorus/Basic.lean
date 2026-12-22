/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic.Ring

/-!
# The Two-Dimensional Quantum Torus

For a commutative semiring `R` and `q : Rˣ`, `QuantumTorus q` is the `R`-algebra of noncommutative
Laurent polynomials in invertible `x, y` with `y * x = q • (x * y)`, realized on `(ℤ × ℤ) →₀ R`
in the ordered Laurent monomial basis `e_{a, b} = x^a y^b` (`basis`, `basisMonomials`) with product
`basis a₁ b₁ * basis a₂ b₂ = ((q ^ (b₁ * a₂) : Rˣ) : R) • basis (a₁ + a₂) (b₁ + b₂)`.

## Main declarations

* `QuantumTorus`, `QuantumTorus.basis`, `QuantumTorus.basisMonomials`, `QuantumTorus.coeff`:
  carrier, ordered Laurent monomials, `R`-basis on `ℤ × ℤ`, and coefficient functionals.
* `QuantumTorus.x`, `QuantumTorus.y`, `QuantumTorus.xInv`, `QuantumTorus.yInv`,
  `QuantumTorus.basisUnit`, `QuantumTorus.xUnit`, `QuantumTorus.yUnit`: generators and monomial
  units, with `QuantumTorus.xUnit_zpow_mul_yUnit_zpow` and `q`-commutation laws.
* `QuantumTorus.constTerm`, `QuantumTorus.constTerm_mul_comm`: constant-term trace functional.
* `QuantumTorus.lift`, `QuantumTorus.algHom_ext`: universal property out of `QuantumTorus q`.
* `QuantumTorus.gradeProj`, `QuantumTorus.gradeProj_mul_gradeProj`,
  `QuantumTorus.gradeProj_zero_eq`: `ℤ`-grading (`deg x = 1`, `deg y = -1`) and diagonal degree `0`.
* `QuantumTorus.flipAlgEquiv`, `QuantumTorus.swapOpAlgEquiv`: inversion automorphism and
  generator-swapping anti-involution.
* `QuantumTorus.mul_comm_one`, `QuantumTorus.instCommSemiringOne`, `QuantumTorus.instCommRingOne`,
  `QuantumTorus.intNegOne_y_mul_x_ne_x_mul_y`, `QuantumTorus.intNegOne_constTerm_witness`:
  positive and negative commutativity and trace witnesses.
-/

@[expose] public section

/-- The two-dimensional quantum torus `R⟨x^{±1}, y^{±1}⟩ / (y x - q x y)` over a commutative
semiring `R` at `q : Rˣ`, realized on `(ℤ × ℤ) →₀ R` in the ordered basis `e_{a, b} = x^a y^b`. -/
@[ext]
structure QuantumTorus {R : Type*} [CommSemiring R] (q : Rˣ) where
  /-- Construct an element of `QuantumTorus q` from its ordered Laurent monomial coefficients. -/
  ofFinsupp ::
  /-- The underlying finitely supported coefficient function `(ℤ × ℤ) →₀ R`. -/
  toFinsupp : (ℤ × ℤ) →₀ R

namespace QuantumTorus

/-! ### 1. Additive, module, semiring, and algebra structure -/

section Semiring

variable {R : Type*} [CommSemiring R]

@[simp] theorem ofFinsupp_toFinsupp {q : Rˣ} (f : QuantumTorus q) : ofFinsupp f.toFinsupp = f := rfl

@[simp] theorem toFinsupp_ofFinsupp {q : Rˣ} (f : (ℤ × ℤ) →₀ R) :
    (ofFinsupp f : QuantumTorus q).toFinsupp = f := rfl

/-- Zero element of `QuantumTorus q`. -/
instance instZero {q : Rˣ} : Zero (QuantumTorus q) := ⟨⟨0⟩⟩

/-- Pointwise addition on `QuantumTorus q`. -/
noncomputable instance instAdd {q : Rˣ} : Add (QuantumTorus q) :=
  ⟨fun f g ↦ ⟨f.toFinsupp + g.toFinsupp⟩⟩

/-- Natural-number scalar multiplication on `QuantumTorus q`. -/
noncomputable instance instSMulNat {q : Rˣ} : SMul ℕ (QuantumTorus q) :=
  ⟨fun n f ↦ ⟨n • f.toFinsupp⟩⟩

/-- Base-semiring scalar multiplication on `QuantumTorus q`. -/
noncomputable instance instSMul {q : Rˣ} : SMul R (QuantumTorus q) :=
  ⟨fun r f ↦ ⟨r • f.toFinsupp⟩⟩

@[simp, grind =] theorem toFinsupp_zero {q : Rˣ} : (0 : QuantumTorus q).toFinsupp = 0 := rfl

@[simp, grind =] theorem toFinsupp_add {q : Rˣ} (f g : QuantumTorus q) :
    (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_nsmul {q : Rˣ} (n : ℕ) (f : QuantumTorus q) :
    (n • f).toFinsupp = n • f.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_smul {q : Rˣ} (r : R) (f : QuantumTorus q) :
    (r • f).toFinsupp = r • f.toFinsupp := rfl

/-- Additive commutative monoid structure on `QuantumTorus q`. -/
noncomputable instance instAddCommMonoid {q : Rˣ} : AddCommMonoid (QuantumTorus q) where
  add_assoc f g h := QuantumTorus.ext (add_assoc f.toFinsupp g.toFinsupp h.toFinsupp)
  zero_add f := QuantumTorus.ext (zero_add f.toFinsupp)
  add_zero f := QuantumTorus.ext (add_zero f.toFinsupp)
  nsmul n f := n • f
  nsmul_zero f := QuantumTorus.ext (zero_nsmul f.toFinsupp)
  nsmul_succ n f := QuantumTorus.ext (succ_nsmul f.toFinsupp n)
  add_comm f g := QuantumTorus.ext (add_comm f.toFinsupp g.toFinsupp)

/-- `R`-module structure on `QuantumTorus q`. -/
noncomputable instance instModule {q : Rˣ} : Module R (QuantumTorus q) where
  one_smul f := QuantumTorus.ext (one_smul R f.toFinsupp)
  mul_smul r s f := QuantumTorus.ext (mul_smul r s f.toFinsupp)
  smul_zero r := QuantumTorus.ext (smul_zero r)
  smul_add r f g := QuantumTorus.ext (smul_add r f.toFinsupp g.toFinsupp)
  add_smul r s f := QuantumTorus.ext (add_smul r s f.toFinsupp)
  zero_smul f := QuantumTorus.ext (zero_smul R f.toFinsupp)

/-- The `R`-linear equivalence between `QuantumTorus q` and `(ℤ × ℤ) →₀ R`. -/
noncomputable def toFinsuppLinearEquiv (q : Rˣ) : QuantumTorus q ≃ₗ[R] ((ℤ × ℤ) →₀ R) :=
  { toFun := toFinsupp, invFun := ofFinsupp, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem toFinsuppLinearEquiv_apply {q : Rˣ} (f : QuantumTorus q) :
    toFinsuppLinearEquiv q f = f.toFinsupp := rfl

@[simp, grind =] theorem toFinsuppLinearEquiv_symm_apply {q : Rˣ} (f : (ℤ × ℤ) →₀ R) :
    (toFinsuppLinearEquiv q).symm f = ofFinsupp f := rfl

/-- The ordered Laurent monomial basis element `e_{a, b} = x^a y^b` in `QuantumTorus q`. -/
noncomputable def basis {q : Rˣ} (a b : ℤ) : QuantumTorus q := ⟨Finsupp.single (a, b) 1⟩

theorem basis_def {q : Rˣ} (a b : ℤ) :
    (basis a b : QuantumTorus q).toFinsupp = Finsupp.single (a, b) 1 := rfl

/-- The `R`-linear functional extracting the coefficient of `basis a b` in `QuantumTorus q`. -/
def coeff {q : Rˣ} (a b : ℤ) : QuantumTorus q →ₗ[R] R :=
  { toFun := fun f ↦ f.toFinsupp (a, b), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem coeff_def {q : Rˣ} (a b : ℤ) (f : QuantumTorus q) : coeff a b f = f.toFinsupp (a, b) := rfl

@[simp, grind =] theorem coeff_ofFinsupp {q : Rˣ} (a b : ℤ) (f : (ℤ × ℤ) →₀ R) :
    coeff a b (ofFinsupp f : QuantumTorus q) = f (a, b) := rfl

/-- Two elements of `QuantumTorus q` are equal when all their monomial coefficients agree. -/
@[ext] theorem ext_coeff {q : Rˣ} {f g : QuantumTorus q}
    (h : ∀ a b : ℤ, coeff a b f = coeff a b g) : f = g :=
  QuantumTorus.ext (Finsupp.ext fun ⟨a, b⟩ ↦ h a b)

/-- Equality in `QuantumTorus q` is equivalent to equality of all monomial coefficients. -/
theorem eq_iff_coeff {q : Rˣ} {f g : QuantumTorus q} :
    f = g ↔ ∀ a b : ℤ, coeff a b f = coeff a b g := ⟨fun h _ _ ↦ h ▸ rfl, ext_coeff⟩

@[simp, grind =] theorem coeff_basis {q : Rˣ} (a₁ b₁ a₂ b₂ : ℤ) :
    coeff a₂ b₂ (basis a₁ b₁ : QuantumTorus q) = if a₁ = a₂ ∧ b₁ = b₂ then 1 else 0 := by
  simp [coeff_def, basis_def, Finsupp.single_apply, eq_comm]

theorem coeff_basis_self {q : Rˣ} (a b : ℤ) : coeff a b (basis a b : QuantumTorus q) = 1 := by simp

theorem coeff_basis_of_ne {q : Rˣ} {a₁ b₁ a₂ b₂ : ℤ} (h : (a₁, b₁) ≠ (a₂, b₂)) :
    coeff a₂ b₂ (basis a₁ b₁ : QuantumTorus q) = 0 := by
  rw [coeff_basis, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact absurd rfl h

/-- The ordered Laurent monomials `basis p.1 p.2` form an `R`-basis of `QuantumTorus q`. -/
noncomputable def basisMonomials (q : Rˣ) : Module.Basis (ℤ × ℤ) R (QuantumTorus q) :=
  Finsupp.basisSingleOne.map (toFinsuppLinearEquiv q).symm

@[simp, grind =] theorem basisMonomials_apply (q : Rˣ) (p : ℤ × ℤ) :
    basisMonomials q p = basis p.1 p.2 := by simp [basisMonomials, basis]

@[simp, grind =] theorem basisMonomials_repr_apply (q : Rˣ) (f : QuantumTorus q) (p : ℤ × ℤ) :
    (basisMonomials q).repr f p = coeff p.1 p.2 f := rfl

/-- `QuantumTorus q` is a free `R`-module on the monomial basis `basisMonomials q`. -/
instance instModuleFree (q : Rˣ) : Module.Free R (QuantumTorus q) :=
  Module.Free.of_basis (basisMonomials q)

/-- Structural induction principle for `QuantumTorus q` along `0`, `r • basis a b`, and `+`. -/
@[elab_as_elim] theorem induction_on {q : Rˣ} {P : QuantumTorus q → Prop} (f : QuantumTorus q)
    (zero : P 0) (basis_smul : ∀ (a b : ℤ) (r : R), P (r • basis a b))
    (add : ∀ u v, P u → P v → P (u + v)) : P f := by
  rcases f with ⟨f⟩; induction f using Finsupp.induction_linear with
  | zero => exact zero
  | add g h hg hh => exact add ⟨g⟩ ⟨h⟩ hg hh
  | single p r =>
    exact (by ext a b; simp [coeff_def, basis_def, Finsupp.single_apply, Prod.ext_iff] :
      r • basis p.1 p.2 = (⟨Finsupp.single p r⟩ : QuantumTorus q)) ▸ basis_smul p.1 p.2 r

/-- Every element of `QuantumTorus q` equals its finite sum of monomials over `toFinsupp`. -/
theorem eq_sum_toFinsupp {q : Rˣ} (f : QuantumTorus q) :
    f = f.toFinsupp.sum fun p r ↦ r • basis p.1 p.2 := by
  ext a b; rw [coeff_def, map_finsuppSum, Finsupp.sum]
  by_cases hm : (a, b) ∈ f.toFinsupp.support
  · rw [Finset.sum_eq_single (a, b) (fun p _ hp ↦ by simp [coeff_basis_of_ne hp])
      (fun hnot ↦ absurd hm hnot)]; simp
  · rw [Finsupp.notMem_support_iff.mp hm, Finset.sum_eq_zero]
    exact fun p hp ↦ by simp [coeff_basis_of_ne (fun h ↦ hm (h ▸ hp))]

/-- Multiplicative identity `1 = basis 0 0` of `QuantumTorus q`. -/
noncomputable instance instOne {q : Rˣ} : One (QuantumTorus q) := ⟨basis 0 0⟩

theorem one_def {q : Rˣ} : (1 : QuantumTorus q) = basis 0 0 := rfl

@[simp, grind =] theorem coeff_one {q : Rˣ} (a b : ℤ) :
    coeff a b (1 : QuantumTorus q) = if a = 0 ∧ b = 0 then 1 else 0 := by simp [one_def, eq_comm]

private noncomputable def mulAux (q : Rˣ) :
    ((ℤ × ℤ) →₀ R) →ₗ[R] ((ℤ × ℤ) →₀ R) →ₗ[R] ((ℤ × ℤ) →₀ R) :=
  Finsupp.basisSingleOne.constr R fun p₁ ↦ Finsupp.basisSingleOne.constr R fun p₂ ↦
    ((q ^ (p₁.2 * p₂.1) : Rˣ) : R) • Finsupp.single (p₁.1 + p₂.1, p₁.2 + p₂.2) 1

/-- Twisted convolution product `(x^{a₁} y^{b₁})(x^{a₂} y^{b₂}) = q^{b₁ a₂} x^{a₁+a₂} y^{b₁+b₂}`. -/
noncomputable instance instMul {q : Rˣ} : Mul (QuantumTorus q) where
  mul f g := ⟨f.toFinsupp.sum fun p₁ r₁ ↦ g.toFinsupp.sum fun p₂ r₂ ↦
    Finsupp.single (p₁.1 + p₂.1, p₁.2 + p₂.2) (r₁ * r₂ * ((q ^ (p₁.2 * p₂.1) : Rˣ) : R))⟩

theorem mul_def {q : Rˣ} (f g : QuantumTorus q) :
    (f * g).toFinsupp = f.toFinsupp.sum fun p₁ r₁ ↦ g.toFinsupp.sum fun p₂ r₂ ↦
      Finsupp.single (p₁.1 + p₂.1, p₁.2 + p₂.2) (r₁ * r₂ * ((q ^ (p₁.2 * p₂.1) : Rˣ) : R)) := rfl

private theorem toFinsupp_mul_eq_mulAux {q : Rˣ} (f g : QuantumTorus q) :
    (f * g).toFinsupp = mulAux q f.toFinsupp g.toFinsupp := by
  symm; conv_lhs => rw [← Finsupp.sum_single f.toFinsupp]
  rw [map_finsuppSum, Finsupp.sum, LinearMap.sum_apply, mul_def, Finsupp.sum]
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  rw [show Finsupp.single p₁ (f.toFinsupp p₁) = f.toFinsupp p₁ • Finsupp.basisSingleOne p₁ by
      simp [Finsupp.smul_single],
    map_smul, LinearMap.smul_apply, mulAux, Finsupp.basisSingleOne.constr_basis]
  conv_lhs => rw [← Finsupp.sum_single g.toFinsupp]
  rw [map_finsuppSum, Finsupp.sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
  rw [show Finsupp.single p₂ (g.toFinsupp p₂) = g.toFinsupp p₂ • Finsupp.basisSingleOne p₂ by
      simp [Finsupp.smul_single], map_smul, Finsupp.basisSingleOne.constr_basis]
  simp only [Finsupp.smul_single, smul_eq_mul]; congr 1; ring

/-- Product of two ordered Laurent monomials in `QuantumTorus q`. -/
@[simp, grind =] theorem basis_mul_basis {q : Rˣ} (a₁ b₁ a₂ b₂ : ℤ) :
    (basis a₁ b₁ : QuantumTorus q) * basis a₂ b₂ =
      ((q ^ (b₁ * a₂) : Rˣ) : R) • basis (a₁ + a₂) (b₁ + b₂) := by
  apply QuantumTorus.ext; rw [mul_def, basis_def, basis_def, toFinsupp_smul, basis_def,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp [Finsupp.smul_single]

private theorem left_distrib_aux {q : Rˣ} (f g h : QuantumTorus q) : f * (g + h) = f * g + f * h :=
  QuantumTorus.ext (by simp [toFinsupp_mul_eq_mulAux])

private theorem right_distrib_aux {q : Rˣ} (f g h : QuantumTorus q) : (f + g) * h = f * h + g * h :=
  QuantumTorus.ext (by simp [toFinsupp_mul_eq_mulAux])

private theorem zero_mul_aux {q : Rˣ} (f : QuantumTorus q) : (0 : QuantumTorus q) * f = 0 :=
  QuantumTorus.ext (by simp [toFinsupp_mul_eq_mulAux])

private theorem mul_zero_aux {q : Rˣ} (f : QuantumTorus q) : f * (0 : QuantumTorus q) = 0 :=
  QuantumTorus.ext (by simp [toFinsupp_mul_eq_mulAux])

private theorem smul_mul_assoc_aux {q : Rˣ} (r : R) (f g : QuantumTorus q) :
    r • f * g = r • (f * g) := QuantumTorus.ext (by simp [toFinsupp_mul_eq_mulAux])

private theorem mul_smul_comm_aux {q : Rˣ} (r : R) (f g : QuantumTorus q) :
    f * (r • g) = r • (f * g) := QuantumTorus.ext (by simp [toFinsupp_mul_eq_mulAux])

@[elab_as_elim] private theorem induction_on₂ {q : Rˣ} {P : QuantumTorus q → QuantumTorus q → Prop}
    (u v : QuantumTorus q) (zero_left : ∀ v, P 0 v) (zero_right : ∀ u, P u 0)
    (add_left : ∀ u₁ u₂ v, P u₁ v → P u₂ v → P (u₁ + u₂) v)
    (add_right : ∀ u v₁ v₂, P u v₁ → P u v₂ → P u (v₁ + v₂))
    (basis_smul : ∀ (a₁ b₁ : ℤ) (r₁ : R) (a₂ b₂ : ℤ) (r₂ : R),
      P (r₁ • basis a₁ b₁) (r₂ • basis a₂ b₂)) : P u v := by
  induction u using induction_on with
  | zero => exact zero_left v
  | add u₁ u₂ hu₁ hu₂ => exact add_left u₁ u₂ v hu₁ hu₂
  | basis_smul a₁ b₁ r₁ =>
    induction v using induction_on with
    | zero => exact zero_right _
    | add v₁ v₂ hv₁ hv₂ => exact add_right _ v₁ v₂ hv₁ hv₂
    | basis_smul a₂ b₂ r₂ => exact basis_smul a₁ b₁ r₁ a₂ b₂ r₂

private theorem mul_assoc_aux {q : Rˣ} (f g h : QuantumTorus q) : f * g * h = f * (g * h) := by
  induction f, g using induction_on₂ with
  | zero_left _ => simp [zero_mul_aux]
  | zero_right _ => simp [zero_mul_aux, mul_zero_aux]
  | add_left _ _ _ h₁ h₂ => rw [right_distrib_aux, right_distrib_aux, right_distrib_aux, h₁, h₂]
  | add_right _ _ _ h₁ h₂ =>
    rw [left_distrib_aux, right_distrib_aux, right_distrib_aux, left_distrib_aux, h₁, h₂]
  | basis_smul a₁ b₁ r₁ a₂ b₂ r₂ =>
    induction h using induction_on with
    | zero => simp [mul_zero_aux]
    | add h₁ h₂ hh₁ hh₂ => rw [left_distrib_aux, left_distrib_aux, left_distrib_aux, hh₁, hh₂]
    | basis_smul a₃ b₃ r₃ =>
      simp only [smul_mul_assoc_aux, mul_smul_comm_aux, basis_mul_basis, smul_smul, add_assoc]
      congr 1
      let q₁₂ : R := ((q ^ (b₁ * a₂) : Rˣ) : R); let q₁₂₃ : R := ((q ^ ((b₁ + b₂) * a₃) : Rˣ) : R)
      let q₂₃ : R := ((q ^ (b₂ * a₃) : Rˣ) : R); let q₁₃ : R := ((q ^ (b₁ * (a₂ + a₃)) : Rˣ) : R)
      have hpow : q₁₂ * q₁₂₃ = q₂₃ * q₁₃ := by
        dsimp [q₁₂, q₁₂₃, q₂₃, q₁₃]
        rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]; congr 2; ring
      calc r₃ * (r₂ * (r₁ * q₁₂) * q₁₂₃) = r₁ * r₂ * r₃ * (q₁₂ * q₁₂₃) := by ring
        _ = r₁ * r₂ * r₃ * (q₂₃ * q₁₃) := by rw [hpow]
        _ = r₃ * (r₂ * q₂₃) * (r₁ * q₁₃) := by ring

/-- Unital associative semiring structure on `QuantumTorus q`. -/
noncomputable instance instSemiring {q : Rˣ} : Semiring (QuantumTorus q) where
  left_distrib := by exact left_distrib_aux
  right_distrib := by exact right_distrib_aux
  zero_mul := by exact zero_mul_aux
  mul_zero := by exact mul_zero_aux
  mul_assoc := by exact mul_assoc_aux
  one_mul f := by
    induction f using induction_on with
    | zero => exact mul_zero_aux 1
    | basis_smul a b r => rw [mul_smul_comm_aux, one_def, basis_mul_basis]; simp
    | add u v hu hv => rw [left_distrib_aux, hu, hv]
  mul_one f := by
    induction f using induction_on with
    | zero => exact zero_mul_aux 1
    | basis_smul a b r => rw [smul_mul_assoc_aux, one_def, basis_mul_basis]; simp
    | add u v hu hv => rw [right_distrib_aux, hu, hv]

@[simp, grind =] theorem basis_zero_zero {q : Rˣ} : (basis 0 0 : QuantumTorus q) = 1 := rfl

/-- `R`-algebra structure on `QuantumTorus q`. -/
noncomputable instance instAlgebra {q : Rˣ} : Algebra R (QuantumTorus q) where
  algebraMap :=
    { toFun := fun r ↦ r • (1 : QuantumTorus q), map_one' := one_smul R 1,
      map_mul' := fun r s ↦ by
        rw [mul_smul_comm_aux, smul_mul_assoc_aux, mul_one, ← mul_smul, mul_comm, mul_smul],
      map_zero' := zero_smul R 1, map_add' := fun r s ↦ add_smul r s 1 }
  commutes' r f := by
    change r • (1 : QuantumTorus q) * f = f * (r • (1 : QuantumTorus q))
    rw [smul_mul_assoc_aux, mul_smul_comm_aux, one_mul, mul_one]
  smul_def' r f := by change r • f = r • (1 : QuantumTorus q) * f; rw [smul_mul_assoc_aux, one_mul]

theorem algebraMap_eq_smul_one {q : Rˣ} (r : R) : algebraMap R (QuantumTorus q) r = r • 1 := rfl

@[simp, grind =] theorem coeff_algebraMap {q : Rˣ} (r : R) (a b : ℤ) :
    coeff a b (algebraMap R (QuantumTorus q) r) = if a = 0 ∧ b = 0 then r else 0 := by
  rw [algebraMap_eq_smul_one, map_smul, coeff_one, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- `QuantumTorus q` is nontrivial whenever the base semiring `R` is nontrivial. -/
instance instNontrivial {q : Rˣ} [Nontrivial R] : Nontrivial (QuantumTorus q) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩; have h0 := congrArg (coeff 0 0) h; simp at h0

/-! ### 2. Invertible generators and monomial units -/

/-- The first canonical generator `x = e_{1, 0}` of `QuantumTorus q`. -/
noncomputable def x (q : Rˣ) : QuantumTorus q := basis 1 0

theorem x_def (q : Rˣ) : x q = basis 1 0 := rfl

/-- The second canonical generator `y = e_{0, 1}` of `QuantumTorus q`. -/
noncomputable def y (q : Rˣ) : QuantumTorus q := basis 0 1

theorem y_def (q : Rˣ) : y q = basis 0 1 := rfl

/-- The inverse generator `x⁻¹ = e_{-1, 0}` of `QuantumTorus q`. -/
noncomputable def xInv (q : Rˣ) : QuantumTorus q := basis (-1) 0

theorem xInv_def (q : Rˣ) : xInv q = basis (-1) 0 := rfl

/-- The inverse generator `y⁻¹ = e_{0, -1}` of `QuantumTorus q`. -/
noncomputable def yInv (q : Rˣ) : QuantumTorus q := basis 0 (-1)

theorem yInv_def (q : Rˣ) : yInv q = basis 0 (-1) := rfl

/-- Every ordered Laurent monomial `basis a b` is a two-sided unit of `QuantumTorus q`, with
inverse `q^{a b} • basis (-a) (-b)`. -/
noncomputable def basisUnit {q : Rˣ} (a b : ℤ) : (QuantumTorus q)ˣ where
  val := basis a b
  inv := ((q ^ (a * b) : Rˣ) : R) • basis (-a) (-b)
  val_inv := by
    rw [mul_smul_comm, basis_mul_basis, smul_smul, ← Units.val_mul, ← zpow_add,
      show a * b + b * (-a) = 0 by ring]; simp
  inv_val := by
    rw [smul_mul_assoc, basis_mul_basis, smul_smul, ← Units.val_mul, ← zpow_add,
      show a * b + (-b) * a = 0 by ring]; simp

@[simp, grind =] theorem val_basisUnit {q : Rˣ} (a b : ℤ) :
    ((basisUnit a b : (QuantumTorus q)ˣ) : QuantumTorus q) = basis a b := rfl

@[simp, grind =] theorem val_inv_basisUnit {q : Rˣ} (a b : ℤ) :
    (((basisUnit a b : (QuantumTorus q)ˣ)⁻¹ : (QuantumTorus q)ˣ) : QuantumTorus q) =
      ((q ^ (a * b) : Rˣ) : R) • basis (-a) (-b) := rfl

/-- The generator `x` bundled as a unit of `QuantumTorus q`. -/
noncomputable def xUnit (q : Rˣ) : (QuantumTorus q)ˣ := basisUnit 1 0

@[simp, grind =] theorem val_xUnit (q : Rˣ) : ((xUnit q : _) : QuantumTorus q) = x q := rfl

@[simp, grind =] theorem val_inv_xUnit (q : Rˣ) : (((xUnit q)⁻¹ : _) : QuantumTorus q) = xInv q :=
  by simp [xUnit, xInv]

/-- The generator `y` bundled as a unit of `QuantumTorus q`. -/
noncomputable def yUnit (q : Rˣ) : (QuantumTorus q)ˣ := basisUnit 0 1

@[simp, grind =] theorem val_yUnit (q : Rˣ) : ((yUnit q : _) : QuantumTorus q) = y q := rfl

@[simp, grind =] theorem val_inv_yUnit (q : Rˣ) : (((yUnit q)⁻¹ : _) : QuantumTorus q) = yInv q :=
  by simp [yUnit, yInv]

@[simp, grind =] theorem x_mul_xInv (q : Rˣ) : x q * xInv q = 1 := by simpa using (xUnit q).mul_inv

@[simp, grind =] theorem xInv_mul_x (q : Rˣ) : xInv q * x q = 1 := by simpa using (xUnit q).inv_mul

@[simp, grind =] theorem y_mul_yInv (q : Rˣ) : y q * yInv q = 1 := by simpa using (yUnit q).mul_inv

@[simp, grind =] theorem yInv_mul_y (q : Rˣ) : yInv q * y q = 1 := by simpa using (yUnit q).inv_mul

@[simp, grind =] theorem x_mul_y (q : Rˣ) : x q * y q = basis 1 1 := by simp [x_def, y_def]

private theorem val_unit_zpow_eq {q : Rˣ} (u : (QuantumTorus q)ˣ) (f : ℤ → QuantumTorus q)
    (h0 : f 0 = 1) (hadd : ∀ m n, f m * f n = f (m + n)) (h1 : (u : QuantumTorus q) = f 1)
    (hm1 : ((u⁻¹ : (QuantumTorus q)ˣ) : QuantumTorus q) = f (-1)) (a : ℤ) :
    ((u ^ a : (QuantumTorus q)ˣ) : QuantumTorus q) = f a := by
  have hnat (n : ℕ) : ((u ^ n : (QuantumTorus q)ˣ) : QuantumTorus q) = f n := by
    induction n with
    | zero => simpa using h0.symm
    | succ n ih => rw [pow_succ, Units.val_mul, ih, h1, hadd]; push_cast; rfl
  cases a with
  | ofNat n => exact hnat n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    have hinv (k : ℕ) : ((((u⁻¹ ^ k : (QuantumTorus q)ˣ)) : QuantumTorus q)) = f (-↑k) := by
      induction k with
      | zero => simpa using h0.symm
      | succ k ih => rw [pow_succ, Units.val_mul, ih, hm1, hadd]; congr 1; push_cast; ring
    simpa [Int.negSucc_eq] using hinv (n + 1)

/-- Integer powers of `xUnit q` coincide with horizontal monomials `basis a 0`. -/
@[simp, grind =] theorem val_xUnit_zpow (q : Rˣ) (a : ℤ) :
    ((xUnit q ^ a : (QuantumTorus q)ˣ) : QuantumTorus q) = basis a 0 :=
  val_unit_zpow_eq (xUnit q) (fun m ↦ basis m 0) rfl (by simp) rfl (by simp [xInv_def]) a

/-- Integer powers of `yUnit q` coincide with vertical monomials `basis 0 b`. -/
@[simp, grind =] theorem val_yUnit_zpow (q : Rˣ) (b : ℤ) :
    ((yUnit q ^ b : (QuantumTorus q)ˣ) : QuantumTorus q) = basis 0 b :=
  val_unit_zpow_eq (yUnit q) (fun m ↦ basis 0 m) rfl (by simp) rfl (by simp [yInv_def]) b

/-- Ordered Laurent monomial decomposition `(x^a) (y^b) = e_{a, b}` in `QuantumTorus q`. -/
theorem xUnit_zpow_mul_yUnit_zpow (q : Rˣ) (a b : ℤ) :
    ((xUnit q ^ a : (QuantumTorus q)ˣ) : QuantumTorus q) *
      ((yUnit q ^ b : (QuantumTorus q)ˣ) : QuantumTorus q) = basis a b := by
  rw [val_xUnit_zpow, val_yUnit_zpow, basis_mul_basis]; simp

/-- Defining Weyl commutation relation `y * x = q • (x * y)` in `QuantumTorus q`. -/
theorem y_mul_x (q : Rˣ) : y q * x q = (q : R) • (x q * y q) := by simp [x_def, y_def]

/-- Commutation relation `y * x⁻¹ = q⁻¹ • (x⁻¹ * y)` in `QuantumTorus q`. -/
theorem y_mul_x_inv (q : Rˣ) : y q * xInv q = ((q⁻¹ : Rˣ) : R) • (xInv q * y q) := by
  simp [xInv_def, y_def]

/-- Commutation relation `y⁻¹ * x = q⁻¹ • (x * y⁻¹)` in `QuantumTorus q`. -/
theorem y_inv_mul_x (q : Rˣ) : yInv q * x q = ((q⁻¹ : Rˣ) : R) • (x q * yInv q) := by
  simp [x_def, yInv_def]

/-- Commutation relation `y⁻¹ * x⁻¹ = q • (x⁻¹ * y⁻¹)` in `QuantumTorus q`. -/
theorem y_inv_mul_x_inv (q : Rˣ) : yInv q * xInv q = (q : R) • (xInv q * yInv q) := by
  simp [xInv_def, yInv_def]

/-! ### 3. Constant term and canonical trace -/

/-- The constant-term functional `QuantumTorus q →ₗ[R] R` extracting the `(0, 0)`-coefficient. -/
def constTerm (q : Rˣ) : QuantumTorus q →ₗ[R] R := coeff 0 0

theorem constTerm_def (q : Rˣ) : constTerm q = coeff 0 0 := rfl

@[simp, grind =] theorem constTerm_apply {q : Rˣ} (f : QuantumTorus q) :
    constTerm q f = coeff 0 0 f := rfl

/-- The constant term of `1` is `1`. -/
theorem constTerm_one (q : Rˣ) : constTerm q 1 = 1 := by simp

/-- The constant term of `basis a b` vanishes outside `(0, 0)` and equals `1` at `(0, 0)`. -/
theorem constTerm_basis (q : Rˣ) (a b : ℤ) :
    constTerm q (basis a b) = if a = 0 ∧ b = 0 then 1 else 0 := by simp

/-- The constant-term functional is a symmetric trace: `constTerm q (u * v) = constTerm q (v * u)`
for all `u, v : QuantumTorus q`. -/
theorem constTerm_mul_comm {q : Rˣ} (u v : QuantumTorus q) :
    constTerm q (u * v) = constTerm q (v * u) := by
  induction u, v using induction_on₂ with
  | zero_left _ => simp
  | zero_right _ => simp
  | add_left _ _ _ h₁ h₂ => simp only [add_mul, mul_add, map_add, h₁, h₂]
  | add_right _ _ _ h₁ h₂ => simp only [mul_add, add_mul, map_add, h₁, h₂]
  | basis_smul a₁ b₁ r₁ a₂ b₂ r₂ =>
    simp only [smul_mul_assoc, mul_smul_comm, basis_mul_basis, map_smul, constTerm_apply,
      coeff_basis, smul_eq_mul]
    by_cases h : a₁ + a₂ = 0 ∧ b₁ + b₂ = 0
    · rcases h with ⟨ha, hb⟩
      have hexp : b₁ * a₂ = b₂ * a₁ := by
        rw [eq_neg_of_add_eq_zero_right ha, eq_neg_of_add_eq_zero_right hb]; ring
      simp [ha, hb, add_comm a₂ a₁, add_comm b₂ b₁, hexp, mul_comm, mul_left_comm]
    · simp [h, add_comm a₂ a₁, add_comm b₂ b₁]

/-! ### 4. Antidiagonal `ℤ`-grading (`deg x = 1`, `deg y = -1`) and classical `q = 1` -/

/-- The `R`-linear projection onto the homogeneous component of degree `k : ℤ` (`deg x = 1`,
`deg y = -1`, i.e., `deg (basis a b) = a - b`). -/
noncomputable def gradeProj {q : Rˣ} (k : ℤ) : QuantumTorus q →ₗ[R] QuantumTorus q :=
  (basisMonomials q).constr R fun p ↦ if p.1 - p.2 = k then basis p.1 p.2 else 0

theorem gradeProj_def {q : Rˣ} (k : ℤ) : gradeProj (q := q) k =
    (basisMonomials q).constr R fun p ↦ if p.1 - p.2 = k then basis p.1 p.2 else 0 := rfl

@[simp, grind =] theorem gradeProj_basis {q : Rˣ} (k a b : ℤ) :
    gradeProj k (basis a b : QuantumTorus q) = if a - b = k then basis a b else 0 := by
  rw [gradeProj_def, ← basisMonomials_apply q (a, b)]; exact (basisMonomials q).constr_basis R _ _

@[simp, grind =] theorem coeff_gradeProj {q : Rˣ} (k a b : ℤ) (f : QuantumTorus q) :
    coeff a b (gradeProj k f) = if a - b = k then coeff a b f else 0 := by
  induction f using induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]; split_ifs <;> simp
  | basis_smul a' b' r =>
    simp only [map_smul, gradeProj_basis, coeff_basis, smul_eq_mul]
    by_cases hEq : a' = a ∧ b' = b
    · rcases hEq with ⟨rfl, rfl⟩; by_cases hk : a' - b' = k <;> simp [hk]
    · by_cases hk : a' - b' = k <;> simp [hk, hEq]

/-- Each homogeneous projection `gradeProj k` is idempotent. -/
@[simp, grind =] theorem gradeProj_idem {q : Rˣ} (k : ℤ) (f : QuantumTorus q) :
    gradeProj k (gradeProj k f) = gradeProj k f := by
  ext a b; simp only [coeff_gradeProj]; split_ifs <;> rfl

/-- Homogeneous projections onto distinct degrees are orthogonal. -/
theorem gradeProj_orthogonal {q : Rˣ} {k l : ℤ} (h : k ≠ l) (f : QuantumTorus q) :
    gradeProj k (gradeProj l f) = 0 := by
  ext a b; simp only [coeff_gradeProj, map_zero]
  by_cases hk : a - b = k
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hk hnot),
      ite_eq_right_iff.mpr (fun hl ↦ absurd (hk.symm.trans hl) h)]
  · exact ite_eq_right_iff.mpr fun hsub ↦ absurd hsub hk

/-- Every element of `QuantumTorus q` is the finite sum of its homogeneous projections over the
image of `toFinsupp.support` under `(a, b) ↦ a - b`. -/
theorem sum_gradeProj_eq {q : Rˣ} (f : QuantumTorus q) :
    (Finset.image (fun p : ℤ × ℤ ↦ p.1 - p.2) f.toFinsupp.support).sum
        (fun k ↦ gradeProj k f) = f := by
  ext a b; rw [map_sum]; simp only [coeff_gradeProj]
  by_cases hm : (a, b) ∈ f.toFinsupp.support
  · rw [Finset.sum_eq_single (a - b)
      (fun _ _ hk ↦ ite_eq_right_iff.mpr fun hsub ↦ absurd hsub.symm hk)
      (fun hnot ↦ absurd (Finset.mem_image_of_mem _ hm) hnot)]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot
  · have hzero : coeff a b f = 0 := Finsupp.notMem_support_iff.mp hm
    rw [hzero, Finset.sum_eq_zero]; intro k _; split_ifs <;> rfl

/-- Multiplicativity of the `ℤ`-grading: the product of homogeneous elements of degrees `k` and
`l` is homogeneous of degree `k + l`. -/
theorem gradeProj_mul_gradeProj {q : Rˣ} (k l : ℤ) (u v : QuantumTorus q) :
    gradeProj (k + l) (gradeProj k u * gradeProj l v) = gradeProj k u * gradeProj l v := by
  induction u, v using induction_on₂ with
  | zero_left _ => simp
  | zero_right _ => simp
  | add_left _ _ _ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  | add_right _ _ _ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
  | basis_smul a₁ b₁ r₁ a₂ b₂ r₂ =>
    simp only [map_smul, gradeProj_basis]
    by_cases hk : a₁ - b₁ = k
    · by_cases hl : a₂ - b₂ = l
      · have hkl : (a₁ + a₂) - (b₁ + b₂) = k + l := by omega
        simp [hk, hl, basis_mul_basis, hkl]
      · simp [hk, hl]
    · simp [hk]

/-- Diagonal characterization of `gradeProj 0`: it projects onto diagonal monomials `basis m m`. -/
theorem gradeProj_zero_eq {q : Rˣ} (f : QuantumTorus q) :
    gradeProj 0 f =
      (Finset.image Prod.fst f.toFinsupp.support).sum fun m ↦ coeff m m f • basis m m := by
  ext a b; rw [coeff_gradeProj, map_sum]
  by_cases hab : a = b
  · subst hab; simp only [sub_self, ↓reduceIte, map_smul, coeff_basis, smul_eq_mul]
    by_cases hm : (a, a) ∈ f.toFinsupp.support
    · rw [Finset.sum_eq_single a (fun m _ hma ↦ by simp [hma])
        (fun hnot ↦ absurd (Finset.mem_image_of_mem Prod.fst hm) hnot)]; simp
    · have hzero : coeff a a f = 0 := Finsupp.notMem_support_iff.mp hm
      rw [hzero, Finset.sum_eq_zero]; intro m _; by_cases hma : m = a <;> simp [hma, hzero]
  · simp only [sub_ne_zero.mpr hab, ↓reduceIte]; symm
    exact Finset.sum_eq_zero fun m _ ↦ by
      simp [show ¬(m = a ∧ m = b) from fun ⟨ha, hb⟩ ↦ hab (ha.symm.trans hb)]

/-- At `q = 1`, multiplication on `QuantumTorus 1` is commutative over any commutative semiring. -/
theorem mul_comm_one (u v : QuantumTorus (1 : Rˣ)) : u * v = v * u := by
  induction u, v using induction_on₂ with
  | zero_left _ => simp
  | zero_right _ => simp
  | add_left _ _ _ h₁ h₂ => simp only [add_mul, mul_add, h₁, h₂]
  | add_right _ _ _ h₁ h₂ => simp only [mul_add, add_mul, h₁, h₂]
  | basis_smul a₁ b₁ r₁ a₂ b₂ r₂ =>
    simp only [smul_mul_assoc, mul_smul_comm, basis_mul_basis, one_zpow, Units.val_one, one_smul,
      smul_smul]; rw [mul_comm r₂ r₁, add_comm a₁ a₂, add_comm b₁ b₂]

/-- At `q = 1`, `QuantumTorus (1 : Rˣ)` is a commutative semiring. -/
noncomputable instance instCommSemiringOne : CommSemiring (QuantumTorus (1 : Rˣ)) :=
  { instSemiring with mul_comm := mul_comm_one }

end Semiring
end QuantumTorus
end

/-! ### 5. Universal property, discrete symmetries, and ring witnesses -/

public section
noncomputable section
namespace QuantumTorus

section LiftAndSymmetries

variable {R : Type*} [CommSemiring R]

section Lift

variable {q : Rˣ} {A : Type*} [Semiring A] [Algebra R A]

private theorem zpow_comm_of_qcomm (u v : Aˣ)
    (h : (v : A) * (u : A) = (q : R) • ((u : A) * (v : A))) (b a : ℤ) :
    ((v ^ b : Aˣ) : A) * ((u ^ a : Aˣ) : A) =
      ((q ^ (b * a) : Rˣ) : R) • (((u ^ a : Aˣ) : A) * ((v ^ b : Aˣ) : A)) := by
  let qU : ℤ → Aˣ := fun k ↦ Units.map (algebraMap R A).toMonoidHom (q ^ k)
  have hqU (k m : ℤ) : qU k ^ m = qU (k * m) := by dsimp [qU]; rw [← map_zpow, ← zpow_mul]
  have hcu (k : ℤ) : Commute (qU k) u := Units.ext (Algebra.commutes _ _)
  have hcv (k : ℤ) : Commute (qU k) v := Units.ext (Algebra.commutes _ _)
  have hv_u (m : ℤ) : v * (u ^ m) = qU m * (u ^ m) * v := by
    have hc : v * u * v⁻¹ = qU 1 * u := by
      rw [Units.ext (by simpa [qU, Algebra.smul_def, mul_assoc] using h :
        (v * u : Aˣ).val = (qU 1 * u * v).val), mul_inv_cancel_right]
    have hcp : (v * u * v⁻¹) ^ m = v * u ^ m * v⁻¹ := (map_zpow (MulAut.conj v) u m).symm
    have hm : v * u ^ m * v⁻¹ = qU m * u ^ m := by
      rw [← hcp, hc, (hcu 1).mul_zpow, hqU 1 m, one_mul]
    simpa [mul_assoc] using congrArg (· * v) hm
  have hvb (n m : ℤ) : (v ^ n) * (u ^ m) = qU (n * m) * (u ^ m) * (v ^ n) := by
    have hc2 : (u ^ m)⁻¹ * v * (u ^ m) = qU m * v := by
      rw [mul_assoc, hv_u m, ← mul_assoc, ← mul_assoc,
        (((hcu m).zpow_right m).inv_right.symm).eq]; simp [mul_assoc]
    have hcp2 : ((u ^ m)⁻¹ * v * (u ^ m)) ^ n = (u ^ m)⁻¹ * v ^ n * (u ^ m) :=
      (map_zpow (MulAut.conj (u ^ m)⁻¹) v n).symm
    have hp2 : (u ^ m)⁻¹ * v ^ n * (u ^ m) = qU (n * m) * v ^ n := by
      rw [← hcp2, hc2, (hcv m).mul_zpow, hqU m n, mul_comm m n]
    calc v ^ n * u ^ m = u ^ m * ((u ^ m)⁻¹ * v ^ n * u ^ m) := by simp [mul_assoc]
      _ = (u ^ m * qU (n * m)) * v ^ n := by rw [hp2, mul_assoc]
      _ = qU (n * m) * u ^ m * v ^ n := by rw [((hcu (n * m)).zpow_right m).symm.eq]
  have hval := congrArg Units.val (hvb b a)
  change ((v ^ b : Aˣ) : A) * ((u ^ a : Aˣ) : A) =
      algebraMap R A ((q ^ (b * a) : Rˣ) : R) * ((u ^ a : Aˣ) : A) * ((v ^ b : Aˣ) : A) at hval
  rw [hval, mul_assoc, ← Algebra.smul_def]

/-- Universal property of `QuantumTorus q`: any pair of units `u, v : Aˣ` in an `R`-algebra `A`
satisfying `(v : A) * (u : A) = (q : R) • ((u : A) * (v : A))` induces an `R`-algebra homomorphism
`QuantumTorus q →ₐ[R] A` sending `basis a b ↦ (u ^ a : A) * (v ^ b : A)`. -/
def lift (u v : Aˣ)
    (h : (v : A) * (u : A) = (q : R) • ((u : A) * (v : A))) : QuantumTorus q →ₐ[R] A :=
  let φ : QuantumTorus q →ₗ[R] A :=
    (basisMonomials q).constr R fun p ↦ ((u ^ p.1 : Aˣ) : A) * ((v ^ p.2 : Aˣ) : A)
  have hφ (a b : ℤ) : φ (basis a b) = ((u ^ a : Aˣ) : A) * ((v ^ b : Aˣ) : A) := by
    simpa [φ] using (basisMonomials q).constr_basis R
      (fun p : ℤ × ℤ ↦ ((u ^ p.1 : Aˣ) : A) * ((v ^ p.2 : Aˣ) : A)) (a, b)
  AlgHom.ofLinearMap φ (by rw [one_def, hφ]; simp) fun f g ↦ by
    induction f, g using induction_on₂ with
    | zero_left _ => simp
    | zero_right _ => simp
    | add_left _ _ _ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
    | add_right _ _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | basis_smul a₁ b₁ r₁ a₂ b₂ r₂ =>
      simp only [smul_mul_assoc, mul_smul_comm, basis_mul_basis, map_smul, hφ]; congr 2
      rw [zpow_add, zpow_add, Units.val_mul, Units.val_mul,
        show ((u ^ a₁ : Aˣ) : A) * ((u ^ a₂ : Aˣ) : A) * (((v ^ b₁ : Aˣ) : A) * ((v ^ b₂ : Aˣ) : A))
          = ((u ^ a₁ : Aˣ) : A) * (((u ^ a₂ : Aˣ) : A) * ((v ^ b₁ : Aˣ) : A)) * ((v ^ b₂ : Aˣ) : A)
          by simp only [mul_assoc],
        ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, ← zpow_comm_of_qcomm u v h b₁ a₂]
      simp only [mul_assoc]

@[simp, grind =] theorem lift_basis (u v : Aˣ)
    (h : (v : A) * (u : A) = (q : R) • ((u : A) * (v : A))) (a b : ℤ) :
    lift u v h (basis a b) = ((u ^ a : Aˣ) : A) * ((v ^ b : Aˣ) : A) := by
  change (basisMonomials q).constr R
    (fun p : ℤ × ℤ ↦ ((u ^ p.1 : Aˣ) : A) * ((v ^ p.2 : Aˣ) : A)) (basis a b) = _
  rw [← basisMonomials_apply q (a, b)]; exact (basisMonomials q).constr_basis R _ (a, b)

@[simp, grind =] theorem lift_x (u v : Aˣ) (h : (v : A) * (u : A) = (q : R) • ((u : A) * (v : A))) :
    lift u v h (x q) = u := by simp [x_def]

@[simp, grind =] theorem lift_y (u v : Aˣ) (h : (v : A) * (u : A) = (q : R) • ((u : A) * (v : A))) :
    lift u v h (y q) = v := by simp [y_def]

@[simp, grind =] theorem lift_xInv (u v : Aˣ)
    (h : (v : A) * (u : A) = (q : R) • ((u : A) * (v : A))) :
    lift u v h (xInv q) = ((u⁻¹ : Aˣ) : A) := by simp [xInv_def]

@[simp, grind =] theorem lift_yInv (u v : Aˣ)
    (h : (v : A) * (u : A) = (q : R) • ((u : A) * (v : A))) :
    lift u v h (yInv q) = ((v⁻¹ : Aˣ) : A) := by simp [yInv_def]

/-- Two `R`-algebra homomorphisms out of `QuantumTorus q` agree when they agree on `x` and `y`. -/
@[ext] theorem algHom_ext {f g : QuantumTorus q →ₐ[R] A}
    (hx : f (x q) = g (x q)) (hy : f (y q) = g (y q)) : f = g := by
  have hxu : Units.map f.toMonoidHom (xUnit q) = Units.map g.toMonoidHom (xUnit q) := Units.ext hx
  have hyu : Units.map f.toMonoidHom (yUnit q) = Units.map g.toMonoidHom (yUnit q) := Units.ext hy
  refine AlgHom.toLinearMap_injective ((basisMonomials q).ext fun ⟨a, b⟩ ↦ ?_)
  simp only [AlgHom.toLinearMap_apply, basisMonomials_apply, ← xUnit_zpow_mul_yUnit_zpow, map_mul]
  have hxa : f ((xUnit q ^ a : (QuantumTorus q)ˣ) : QuantumTorus q) =
      g ((xUnit q ^ a : (QuantumTorus q)ˣ) : QuantumTorus q) :=
    congrArg Units.val (by rw [map_zpow, map_zpow, hxu] :
      Units.map f.toMonoidHom (xUnit q ^ a) = Units.map g.toMonoidHom (xUnit q ^ a))
  have hyb : f ((yUnit q ^ b : (QuantumTorus q)ˣ) : QuantumTorus q) =
      g ((yUnit q ^ b : (QuantumTorus q)ˣ) : QuantumTorus q) :=
    congrArg Units.val (by rw [map_zpow, map_zpow, hyu] :
      Units.map f.toMonoidHom (yUnit q ^ b) = Units.map g.toMonoidHom (yUnit q ^ b))
  rw [hxa, hyb]

end Lift

private def flipAlgHom (q : Rˣ) : QuantumTorus q →ₐ[R] QuantumTorus q :=
  lift (xUnit q)⁻¹ (yUnit q)⁻¹ (by simpa using y_inv_mul_x_inv q)

/-- The involutive `R`-algebra automorphism of `QuantumTorus q` sending `x ↦ x⁻¹`, `y ↦ y⁻¹`, and
`basis a b ↦ basis (-a) (-b)`. -/
def flipAlgEquiv (q : Rˣ) : QuantumTorus q ≃ₐ[R] QuantumTorus q :=
  AlgEquiv.ofAlgHom (flipAlgHom q) (flipAlgHom q)
    (algHom_ext (by simp [flipAlgHom]) (by simp [flipAlgHom]))
    (algHom_ext (by simp [flipAlgHom]) (by simp [flipAlgHom]))

@[simp, grind =] theorem flipAlgEquiv_basis (q : Rˣ) (a b : ℤ) :
    flipAlgEquiv q (basis a b) = basis (-a) (-b) := by
  change flipAlgHom q (basis a b) = _
  rw [flipAlgHom, lift_basis, inv_zpow', inv_zpow', xUnit_zpow_mul_yUnit_zpow]

@[simp, grind =] theorem flipAlgEquiv_x (q : Rˣ) : flipAlgEquiv q (x q) = xInv q := by
  simp [x_def, xInv_def]

@[simp, grind =] theorem flipAlgEquiv_y (q : Rˣ) : flipAlgEquiv q (y q) = yInv q := by
  simp [y_def, yInv_def]

@[simp, grind =] theorem flipAlgEquiv_xInv (q : Rˣ) : flipAlgEquiv q (xInv q) = x q := by
  simp [x_def, xInv_def]

@[simp, grind =] theorem flipAlgEquiv_yInv (q : Rˣ) : flipAlgEquiv q (yInv q) = y q := by
  simp [y_def, yInv_def]

@[simp, grind =] theorem flipAlgEquiv_symm (q : Rˣ) : (flipAlgEquiv q).symm = flipAlgEquiv q := by
  rfl

@[simp, grind =] theorem flipAlgEquiv_apply_flipAlgEquiv (q : Rˣ) (f : QuantumTorus q) :
    flipAlgEquiv q (flipAlgEquiv q f) = f := (flipAlgEquiv q).left_inv f

@[simp, grind =] theorem flipAlgEquiv_trans_flipAlgEquiv (q : Rˣ) :
    (flipAlgEquiv q).trans (flipAlgEquiv q) = AlgEquiv.refl :=
  AlgEquiv.ext (flipAlgEquiv_apply_flipAlgEquiv q)

private def opUnit {M : Type*} [Monoid M] (u : Mˣ) : Mᵐᵒᵖˣ :=
  { val := MulOpposite.op (u : M), inv := MulOpposite.op ((u⁻¹ : Mˣ) : M),
    val_inv := by rw [← MulOpposite.op_mul, u.inv_mul, MulOpposite.op_one],
    inv_val := by rw [← MulOpposite.op_mul, u.mul_inv, MulOpposite.op_one] }

private theorem val_opUnit_zpow {M : Type*} [Monoid M] (u : Mˣ) (m : ℤ) :
    (((opUnit u ^ m : Mᵐᵒᵖˣ) : Mᵐᵒᵖ)) = MulOpposite.op (((u ^ m : Mˣ) : M)) := by
  have hpow {v : Mˣ} (n : ℕ) :
      (((opUnit v ^ n : Mᵐᵒᵖˣ) : Mᵐᵒᵖ)) = MulOpposite.op (((v ^ n : Mˣ) : M)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, Units.val_mul, ih]
      change MulOpposite.op (((v ^ n : Mˣ) : M)) * MulOpposite.op (v : M) = _
      rw [← MulOpposite.op_mul, ← Units.val_mul, ← pow_succ', pow_succ']
  cases m with
  | ofNat n => exact hpow n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow,
      (by ext; rfl : (opUnit u)⁻¹ = opUnit u⁻¹)]
    exact hpow (n + 1)

private def swapOpAlgHom (q : Rˣ) : QuantumTorus q →ₐ[R] (QuantumTorus q)ᵐᵒᵖ :=
  lift (opUnit (yUnit q)) (opUnit (xUnit q)) <| by
    change MulOpposite.op (x q) * MulOpposite.op (y q) =
      (q : R) • (MulOpposite.op (y q) * MulOpposite.op (x q))
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, y_mul_x, MulOpposite.op_smul]

private theorem swapOpAlgHom_x (q : Rˣ) : swapOpAlgHom q (x q) = MulOpposite.op (y q) := by
  simp [swapOpAlgHom]; rfl

private theorem swapOpAlgHom_y (q : Rˣ) : swapOpAlgHom q (y q) = MulOpposite.op (x q) := by
  simp [swapOpAlgHom]; rfl

private theorem opComm_comp_swapOpAlgHom (q : Rˣ) :
    (AlgHom.opComm (swapOpAlgHom q)).comp (swapOpAlgHom q) = AlgHom.id R (QuantumTorus q) :=
  algHom_ext (by simp [swapOpAlgHom_x, swapOpAlgHom_y]) (by simp [swapOpAlgHom_x, swapOpAlgHom_y])

/-- The involutive `R`-algebra anti-isomorphism `QuantumTorus q ≃ₐ[R] (QuantumTorus q)ᵐᵒᵖ`
exchanging `x` and `y` (`x ↦ op y`, `y ↦ op x`, `basis a b ↦ op (basis b a)`). -/
def swapOpAlgEquiv (q : Rˣ) : QuantumTorus q ≃ₐ[R] (QuantumTorus q)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (swapOpAlgHom q) (AlgHom.opComm (swapOpAlgHom q))
    (by ext u; induction u using MulOpposite.rec' with
      | h u => exact congrArg MulOpposite.op (DFunLike.congr_fun (opComm_comp_swapOpAlgHom q) u))
    (opComm_comp_swapOpAlgHom q)

@[simp, grind =] theorem swapOpAlgEquiv_basis (q : Rˣ) (a b : ℤ) :
    swapOpAlgEquiv q (basis a b) = MulOpposite.op (basis b a : QuantumTorus q) := by
  change swapOpAlgHom q (basis a b) = _
  rw [swapOpAlgHom, lift_basis, val_opUnit_zpow, val_opUnit_zpow, val_yUnit_zpow,
    val_xUnit_zpow, ← MulOpposite.op_mul, basis_mul_basis]; simp

@[simp, grind =] theorem swapOpAlgEquiv_x (q : Rˣ) :
    swapOpAlgEquiv q (x q) = MulOpposite.op (y q) := swapOpAlgHom_x q

@[simp, grind =] theorem swapOpAlgEquiv_y (q : Rˣ) :
    swapOpAlgEquiv q (y q) = MulOpposite.op (x q) := swapOpAlgHom_y q

@[simp, grind =] theorem swapOpAlgEquiv_xInv (q : Rˣ) :
    swapOpAlgEquiv q (xInv q) = MulOpposite.op (yInv q) := by simp [xInv_def, yInv_def]

@[simp, grind =] theorem swapOpAlgEquiv_yInv (q : Rˣ) :
    swapOpAlgEquiv q (yInv q) = MulOpposite.op (xInv q) := by simp [xInv_def, yInv_def]

@[simp, grind =] theorem swapOpAlgEquiv_symm_op (q : Rˣ) (f : QuantumTorus q) :
    (swapOpAlgEquiv q).symm (MulOpposite.op f) = (swapOpAlgEquiv q f).unop := by rfl

@[simp, grind =] theorem swapOpAlgEquiv_unop_swapOpAlgEquiv (q : Rˣ) (f : QuantumTorus q) :
    (swapOpAlgEquiv q (swapOpAlgEquiv q f).unop).unop = f :=
  congrArg MulOpposite.unop ((swapOpAlgEquiv q).right_inv (MulOpposite.op f))

end LiftAndSymmetries

section Ring

variable {R : Type*} [CommRing R]

/-- Pointwise negation on `QuantumTorus q`. -/
instance instNeg {q : Rˣ} : Neg (QuantumTorus q) := ⟨fun f ↦ ⟨-f.toFinsupp⟩⟩

/-- Pointwise subtraction on `QuantumTorus q`. -/
instance instSub {q : Rˣ} : Sub (QuantumTorus q) := ⟨fun f g ↦ ⟨f.toFinsupp - g.toFinsupp⟩⟩

/-- Integer scalar multiplication on `QuantumTorus q`. -/
instance instSMulInt {q : Rˣ} : SMul ℤ (QuantumTorus q) := ⟨fun n f ↦ ⟨n • f.toFinsupp⟩⟩

@[simp, grind =] theorem toFinsupp_neg {q : Rˣ} (f : QuantumTorus q) :
    (-f).toFinsupp = -f.toFinsupp := by rfl

@[simp, grind =] theorem toFinsupp_sub {q : Rˣ} (f g : QuantumTorus q) :
    (f - g).toFinsupp = f.toFinsupp - g.toFinsupp := by rfl

theorem toFinsupp_zsmul {q : Rˣ} (n : ℤ) (f : QuantumTorus q) :
    (n • f).toFinsupp = n • f.toFinsupp := by rfl

/-- Additive commutative group structure on `QuantumTorus q` over a commutative ring `R`. -/
instance instAddCommGroup {q : Rˣ} : AddCommGroup (QuantumTorus q) where
  sub_eq_add_neg f g := QuantumTorus.ext (sub_eq_add_neg f.toFinsupp g.toFinsupp)
  zsmul n f := n • f
  zsmul_zero' f := QuantumTorus.ext (zero_zsmul f.toFinsupp)
  zsmul_succ' n f := QuantumTorus.ext <| by
    ext p; change ((n.succ : ℕ) : ℤ) • f.toFinsupp p = ((n : ℕ) : ℤ) • f.toFinsupp p + f.toFinsupp p
    push_cast; rw [add_smul, one_smul]
  zsmul_neg' n f := QuantumTorus.ext <| by
    ext p; change Int.negSucc n • f.toFinsupp p = -(((n.succ : ℕ) : ℤ) • f.toFinsupp p)
    rw [Int.negSucc_eq, neg_smul]; rfl
  neg_add_cancel f := QuantumTorus.ext (neg_add_cancel f.toFinsupp)

/-- Unital associative ring structure on `QuantumTorus q` over a commutative ring `R`. -/
instance instRing {q : Rˣ} : Ring (QuantumTorus q) := { instSemiring, instAddCommGroup with }

/-- At `q = 1`, `QuantumTorus (1 : Rˣ)` is a commutative ring whenever `R` is a commutative ring. -/
instance instCommRingOne : CommRing (QuantumTorus (1 : Rˣ)) :=
  { instRing with mul_comm := mul_comm_one }

/-- Negative commutativity witness: at `q = -1 : ℤˣ`, `y * x ≠ x * y` in `QuantumTorus (-1)`. -/
theorem intNegOne_y_mul_x_ne_x_mul_y :
    y (-1 : ℤˣ) * x (-1 : ℤˣ) ≠ x (-1 : ℤˣ) * y (-1 : ℤˣ) := by
  intro h; have hc := congrArg (coeff 1 1) h
  rw [y_mul_x, x_mul_y, map_smul, coeff_basis_self] at hc; norm_num at hc

/-- Non-trivial tracial witness on `QuantumTorus (-1 : ℤˣ)`: `u = x + y` and `v = x⁻¹ + y⁻¹`
satisfy `u * v ≠ v * u`, yet `constTerm (-1) (u * v) = constTerm (-1) (v * u) = 2`. -/
theorem intNegOne_constTerm_witness :
    let q : ℤˣ := -1; let u : QuantumTorus q := x q + y q; let v : QuantumTorus q := xInv q + yInv q
    u * v ≠ v * u ∧ constTerm q (u * v) = 2 ∧ constTerm q (v * u) = 2 := by
  dsimp only; set q : ℤˣ := -1
  have hct : constTerm q ((x q + y q) * (xInv q + yInv q)) = 2 := by
    simp only [constTerm_apply, add_mul, mul_add, map_add, x_def, y_def, xInv_def, yInv_def,
      basis_mul_basis, map_smul, coeff_basis, smul_eq_mul, q]; norm_num
  refine ⟨fun h ↦ ?_, hct, (constTerm_mul_comm _ _).trans hct⟩; have hc := congrArg (coeff 1 (-1)) h
  simp only [add_mul, mul_add, map_add, x_def, y_def, xInv_def, yInv_def, basis_mul_basis,
    map_smul, coeff_basis, smul_eq_mul, q] at hc; norm_num at hc

end Ring

end QuantumTorus
end
end
