/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Multi-Parameter Quantum Affine Space

For a commutative semiring `R`, `n : ℕ`, and `q : Matrix (Fin n) (Fin n) R`, `QuantumAffineSpace q`
($\mathcal{O}_{\mathbf{q}}(R^n)$) is the associative unital `R`-algebra on `(Fin n → ℕ) →₀ R` with
ordered monomial basis `basis α` and product `basis α * basis β = mulFactor q α β • basis (α + β)`,
where `mulFactor q α β = ∏ i, ∏ j ∈ Finset.univ.filter (i < ·), q i j ^ (α j * β i)`.

## Main declarations

* `Matrix.IsMultAntisymmetric`: multiplicative skew-symmetry (`q i i = 1`, `q i j * q j i = 1`).
* `QuantumAffineSpace`, `basis`, `coeff`, `basisMonomials`, `mulFactor`, `basis_mul_basis`,
  `instSemiring`, `instRing`, `instAlgebra`: carrier, PBW basis, cocycle, and algebra structure.
* `gen`, `gen_mul_gen`, `basis_eq_list_prod`, `coeff_sum_mul_sum`: generators, skew-commutation,
  PBW factorization, and degree-2 product coefficients.
* `lift`, `algHom_ext`, `lift_comm_of_isMultAntisymmetric`: universal property.
* `relSet`, `relIdeal`, `presentedAlgEquiv`: free-algebra quotient presentation over `CommRing`.
* `totalDeg`, `grade`, `gradeProj`, `instGradedAlgebra`, `gradeOneBasis`, `gradeOneLinearEquiv`,
  `liftGradedAlgHom`: standard `ℕ`-grading, degree-1 identifications, and graded lifts.
* `mul_comm_of_all_ones`, `allOnesAlgEquivMvPolynomial`, `intNegOneMatrix`,
  `intNegOne_gen_mul_ne`: polynomial specialization at `q = 1` and quantum-plane witness over `ℤ`.
-/

@[expose] public section
open scoped DirectSum

/-! ### 1. Multiplicatively antisymmetric parameter matrices -/
namespace Matrix
section Monoid
variable {ι ι' R S : Type*} [Monoid R] [Monoid S] {q : Matrix ι ι R}

/-- A square matrix `q` is multiplicatively antisymmetric (skew-symmetric) if `q i i = 1`
and `q i j * q j i = 1` for all `i, j`. -/
def IsMultAntisymmetric (q : Matrix ι ι R) : Prop := (∀ i, q i i = 1) ∧ ∀ i j, q i j * q j i = 1

theorem isMultAntisymmetric_iff :
    q.IsMultAntisymmetric ↔ (∀ i, q i i = 1) ∧ ∀ i j, q i j * q j i = 1 := Iff.rfl

/-- Diagonal entries of a multiplicatively antisymmetric matrix equal `1`. -/
theorem IsMultAntisymmetric.diag (hq : q.IsMultAntisymmetric) (i : ι) : q i i = 1 := hq.1 i

/-- Opposite entries of a multiplicatively antisymmetric matrix multiply to `1`. -/
theorem IsMultAntisymmetric.mul_swap (hq : q.IsMultAntisymmetric) (i j : ι) :
    q i j * q j i = 1 := hq.2 i j

/-- Every entry of a multiplicatively antisymmetric matrix is a two-sided unit. -/
theorem IsMultAntisymmetric.isUnit (hq : q.IsMultAntisymmetric) (i j : ι) : IsUnit (q i j) :=
  ⟨⟨q i j, q j i, hq.mul_swap i j, hq.mul_swap j i⟩, rfl⟩

/-- The transpose of a multiplicatively antisymmetric matrix is multiplicatively antisymmetric. -/
theorem IsMultAntisymmetric.transpose (hq : q.IsMultAntisymmetric) :
    q.transpose.IsMultAntisymmetric := ⟨fun i ↦ hq.diag i, fun i j ↦ hq.mul_swap j i⟩

@[simp, grind =] theorem isMultAntisymmetric_transpose_iff :
    q.transpose.IsMultAntisymmetric ↔ q.IsMultAntisymmetric :=
  ⟨fun h ↦ by simpa using h.transpose, IsMultAntisymmetric.transpose⟩

/-- Any symmetric submatrix of a multiplicatively antisymmetric matrix stays so. -/
theorem IsMultAntisymmetric.submatrix (hq : q.IsMultAntisymmetric) (f : ι' → ι) :
    (q.submatrix f f).IsMultAntisymmetric :=
  ⟨fun i ↦ hq.diag (f i), fun i j ↦ hq.mul_swap (f i) (f j)⟩

/-- Reindexing rows and columns by an equivalence preserves multiplicative antisymmetry. -/
theorem IsMultAntisymmetric.submatrix_equiv (hq : q.IsMultAntisymmetric) (e : ι' ≃ ι) :
    (q.submatrix e e).IsMultAntisymmetric := hq.submatrix e

@[simp, grind =] theorem isMultAntisymmetric_submatrix_equiv_iff (e : ι' ≃ ι) :
    (q.submatrix e e).IsMultAntisymmetric ↔ q.IsMultAntisymmetric :=
  ⟨fun h ↦ by simpa [Matrix.submatrix_submatrix] using h.submatrix e.symm,
    fun h ↦ h.submatrix_equiv e⟩

/-- The constant all-ones matrix is multiplicatively antisymmetric. -/
theorem isMultAntisymmetric_of_all_ones : IsMultAntisymmetric (Matrix.of fun _ _ : ι ↦ (1 : R)) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ one_mul 1⟩

/-- Entrywise image along a monoid homomorphism preserves multiplicative antisymmetry. -/
theorem IsMultAntisymmetric.map (hq : q.IsMultAntisymmetric) (f : R →* S) :
    (q.map f).IsMultAntisymmetric :=
  ⟨fun i ↦ by simp [hq.diag i], fun i j ↦ by
    rw [Matrix.map_apply, Matrix.map_apply, ← map_mul, hq.mul_swap i j, map_one]⟩
end Monoid

/-- Over a nontrivial monoid with zero, entries of a multiplicatively antisymmetric matrix are
nonzero. -/
theorem IsMultAntisymmetric.ne_zero {ι R : Type*} [MonoidWithZero R] [Nontrivial R]
    {q : Matrix ι ι R} (hq : q.IsMultAntisymmetric) (i j : ι) : q i j ≠ 0 := (hq.isUnit i j).ne_zero

/-- In a group with zero (in particular, any field), `(q i j)⁻¹ = q j i`. -/
theorem IsMultAntisymmetric.inv_eq {ι R : Type*} [GroupWithZero R]
    {q : Matrix ι ι R} (hq : q.IsMultAntisymmetric) (i j : ι) : (q i j)⁻¹ = q j i := by
  by_cases h : q i j = 0
  · have : Subsingleton R := subsingleton_of_zero_eq_one (by simpa [h] using hq.mul_swap i j)
    exact Subsingleton.elim _ _
  · exact inv_eq_of_mul_eq_one_right (hq.mul_swap i j)
end Matrix

/-! ### 2. Carrier, additive, module, and monomial basis -/
/-- The multi-parameter quantum affine `n`-space $\mathcal{O}_{\mathbf{q}}(R^n)$ over a
commutative semiring `R` with parameter matrix `q : Matrix (Fin n) (Fin n) R`, realized on
`(Fin n → ℕ) →₀ R` in the ordered monomial basis `e_α = x_0^{α 0} ⋯ x_{n-1}^{α (n-1)}`. -/
@[ext]
structure QuantumAffineSpace {R : Type*} [CommSemiring R] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) R) where
  /-- Construct an element from its ordered monomial coefficients. -/
  ofFinsupp ::
  /-- The underlying finitely supported coefficient function `(Fin n → ℕ) →₀ R`. -/
  toFinsupp : (Fin n → ℕ) →₀ R

namespace QuantumAffineSpace
section Semiring
variable {R : Type*} [CommSemiring R] {n : ℕ} {q : Matrix (Fin n) (Fin n) R}

@[simp] theorem ofFinsupp_toFinsupp (f : QuantumAffineSpace q) : ofFinsupp f.toFinsupp = f := rfl

@[simp] theorem toFinsupp_ofFinsupp (f : (Fin n → ℕ) →₀ R) :
    (ofFinsupp f : QuantumAffineSpace q).toFinsupp = f := rfl

/-- Zero element of `QuantumAffineSpace q`. -/
instance instZero : Zero (QuantumAffineSpace q) := ⟨⟨0⟩⟩

/-- Pointwise addition on `QuantumAffineSpace q`. -/
noncomputable instance instAdd : Add (QuantumAffineSpace q) :=
  ⟨fun f g ↦ ⟨f.toFinsupp + g.toFinsupp⟩⟩

/-- Natural-number scalar multiplication on `QuantumAffineSpace q`. -/
noncomputable instance instSMulNat : SMul ℕ (QuantumAffineSpace q) := ⟨fun k f ↦ ⟨k • f.toFinsupp⟩⟩

/-- Base-semiring scalar multiplication on `QuantumAffineSpace q`. -/
noncomputable instance instSMul : SMul R (QuantumAffineSpace q) := ⟨fun r f ↦ ⟨r • f.toFinsupp⟩⟩

@[simp, grind =] theorem toFinsupp_zero : (0 : QuantumAffineSpace q).toFinsupp = 0 := rfl

@[simp, grind =] theorem toFinsupp_add (f g : QuantumAffineSpace q) :
    (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_nsmul (k : ℕ) (f : QuantumAffineSpace q) :
    (k • f).toFinsupp = k • f.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_smul (r : R) (f : QuantumAffineSpace q) :
    (r • f).toFinsupp = r • f.toFinsupp := rfl

/-- Additive commutative monoid structure on `QuantumAffineSpace q`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (QuantumAffineSpace q) :=
  Function.Injective.addCommMonoid toFinsupp (fun _ _ ↦ QuantumAffineSpace.ext) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `QuantumAffineSpace q`. -/
noncomputable instance instModule : Module R (QuantumAffineSpace q) :=
  Function.Injective.module R ⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ QuantumAffineSpace.ext) (fun _ _ ↦ rfl)

/-- The `R`-linear equivalence between `QuantumAffineSpace q` and `(Fin n → ℕ) →₀ R`. -/
noncomputable def toFinsuppLinearEquiv (q : Matrix (Fin n) (Fin n) R) :
    QuantumAffineSpace q ≃ₗ[R] ((Fin n → ℕ) →₀ R) :=
  { toFun := toFinsupp, invFun := ofFinsupp, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem toFinsuppLinearEquiv_def (q : Matrix (Fin n) (Fin n) R) : toFinsuppLinearEquiv q =
    { toFun := toFinsupp, invFun := ofFinsupp, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =] theorem toFinsuppLinearEquiv_apply (f : QuantumAffineSpace q) :
    toFinsuppLinearEquiv q f = f.toFinsupp := rfl

@[simp, grind =] theorem toFinsuppLinearEquiv_symm_apply (f : (Fin n → ℕ) →₀ R) :
    (toFinsuppLinearEquiv q).symm f = ofFinsupp f := rfl

/-- Ordered monomial basis element `e_α = x_0^{α 0} ⋯ x_{n-1}^{α (n-1)}`. -/
noncomputable def basis (α : Fin n → ℕ) : QuantumAffineSpace q := ⟨Finsupp.single α 1⟩

theorem basis_def (α : Fin n → ℕ) :
    (basis α : QuantumAffineSpace q).toFinsupp = Finsupp.single α 1 := rfl

/-- The `R`-linear functional extracting the coefficient of `basis α`. -/
def coeff (α : Fin n → ℕ) : QuantumAffineSpace q →ₗ[R] R :=
  { toFun := fun f ↦ f.toFinsupp α, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem coeff_def (α : Fin n → ℕ) (f : QuantumAffineSpace q) : coeff α f = f.toFinsupp α := rfl

@[simp, grind =] theorem coeff_ofFinsupp (α : Fin n → ℕ) (f : (Fin n → ℕ) →₀ R) :
    coeff α (ofFinsupp f : QuantumAffineSpace q) = f α := rfl

/-- Two elements of `QuantumAffineSpace q` are equal when all monomial coefficients agree. -/
@[ext] theorem ext_coeff {f g : QuantumAffineSpace q}
    (h : ∀ α : Fin n → ℕ, coeff α f = coeff α g) : f = g := QuantumAffineSpace.ext (Finsupp.ext h)

/-- Equality in `QuantumAffineSpace q` is equivalent to equality of all monomial coefficients. -/
theorem eq_iff_coeff {f g : QuantumAffineSpace q} :
    f = g ↔ ∀ α : Fin n → ℕ, coeff α f = coeff α g := ⟨fun h _ ↦ h ▸ rfl, ext_coeff⟩

@[simp, grind =] theorem coeff_basis (α β : Fin n → ℕ) :
    coeff β (basis α : QuantumAffineSpace q) = if α = β then 1 else 0 := by
  simp [coeff_def, basis_def, Finsupp.single_apply, eq_comm]

theorem coeff_basis_self (α : Fin n → ℕ) : coeff α (basis α : QuantumAffineSpace q) = 1 := by simp

theorem coeff_basis_of_ne {α β : Fin n → ℕ} (h : α ≠ β) :
    coeff β (basis α : QuantumAffineSpace q) = 0 := by simp [h]

/-- The ordered monomials `basis α` form an `R`-basis of `QuantumAffineSpace q`. -/
noncomputable def basisMonomials (q : Matrix (Fin n) (Fin n) R) :
    Module.Basis (Fin n → ℕ) R (QuantumAffineSpace q) :=
  Finsupp.basisSingleOne.map (toFinsuppLinearEquiv q).symm

theorem basisMonomials_def (q : Matrix (Fin n) (Fin n) R) :
    basisMonomials q = Finsupp.basisSingleOne.map (toFinsuppLinearEquiv q).symm := rfl

@[simp, grind =] theorem basisMonomials_apply (q : Matrix (Fin n) (Fin n) R) (α : Fin n → ℕ) :
    basisMonomials q α = basis α := by simp [basisMonomials, basis]

@[simp, grind =] theorem basisMonomials_repr_apply (q : Matrix (Fin n) (Fin n) R)
    (f : QuantumAffineSpace q) (α : Fin n → ℕ) : (basisMonomials q).repr f α = coeff α f := rfl

/-- `QuantumAffineSpace q` is a free `R`-module on `basisMonomials q`. -/
instance instModuleFree (q : Matrix (Fin n) (Fin n) R) : Module.Free R (QuantumAffineSpace q) :=
  Module.Free.of_basis (basisMonomials q)

/-- Structural induction principle for `QuantumAffineSpace q` along `0`, `r • basis α`, and `+`. -/
@[elab_as_elim] theorem induction_on {P : QuantumAffineSpace q → Prop} (f : QuantumAffineSpace q)
    (zero : P 0) (basis_smul : ∀ (α : Fin n → ℕ) (r : R), P (r • basis α))
    (add : ∀ u v, P u → P v → P (u + v)) : P f := by
  rcases f with ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero => exact zero
  | add g h hg hh => exact add ⟨g⟩ ⟨h⟩ hg hh
  | single α r =>
    exact (by ext β; simp [coeff_def, basis_def, Finsupp.single_apply] :
      r • (basis α : QuantumAffineSpace q) = ⟨Finsupp.single α r⟩) ▸ basis_smul α r

/-- Every element of `QuantumAffineSpace q` equals its finite sum of monomials over `toFinsupp`. -/
theorem eq_sum_toFinsupp (f : QuantumAffineSpace q) :
    f = f.toFinsupp.sum fun α r ↦ r • basis α := by
  ext α; rw [coeff_def, map_finsuppSum, Finsupp.sum]
  by_cases hm : α ∈ f.toFinsupp.support
  · rw [Finset.sum_eq_single α (fun _ _ h ↦ by simp [coeff_basis_of_ne h]) (absurd hm)]; simp
  · rw [Finsupp.notMem_support_iff.mp hm, Finset.sum_eq_zero]
    exact fun β hβ ↦ by simp [coeff_basis_of_ne (show β ≠ α from fun h ↦ hm (h ▸ hβ))]

/-! ### 3. Multiplicative bicharacter cocycle and algebra structure -/
section MulFactor
variable (q : Matrix (Fin n) (Fin n) R)
/-- Multiplicative bicharacter cocycle `∏ i, ∏ j > i, q i j ^ (α j * β i)`. -/
def mulFactor (α β : Fin n → ℕ) : R :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), q i j ^ (α j * β i)

theorem mulFactor_def (α β : Fin n → ℕ) :
    mulFactor q α β = ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), q i j ^ (α j * β i) := rfl

@[simp, grind =] theorem mulFactor_zero_left (β : Fin n → ℕ) : mulFactor q 0 β = 1 := by
  simp [mulFactor]

@[simp, grind =] theorem mulFactor_zero_right (α : Fin n → ℕ) : mulFactor q α 0 = 1 := by
  simp [mulFactor]

/-- Multiplicativity of `mulFactor` in the first exponent vector. -/
theorem mulFactor_add_left (α₁ α₂ β : Fin n → ℕ) :
    mulFactor q (α₁ + α₂) β = mulFactor q α₁ β * mulFactor q α₂ β := by
  simp only [mulFactor, Pi.add_apply, add_mul, pow_add, Finset.prod_mul_distrib]

/-- Multiplicativity of `mulFactor` in the second exponent vector. -/
theorem mulFactor_add_right (α β₁ β₂ : Fin n → ℕ) :
    mulFactor q α (β₁ + β₂) = mulFactor q α β₁ * mulFactor q α β₂ := by
  simp only [mulFactor, Pi.add_apply, mul_add, pow_add, Finset.prod_mul_distrib]

/-- 2-cocycle associativity identity for `mulFactor`. -/
theorem mulFactor_assoc (α β γ : Fin n → ℕ) :
    mulFactor q α β * mulFactor q (α + β) γ = mulFactor q β γ * mulFactor q α (β + γ) := by
  rw [mulFactor_add_left, mulFactor_add_right]; ring

private theorem mulFactor_single_eq_one (i : Fin n) (k : ℕ) (β : Fin n → ℕ)
    (hβ : ∀ a, a < i → β a = 0) : mulFactor q (Pi.single i k) β = 1 :=
  Finset.prod_eq_one fun a _ ↦ Finset.prod_eq_one fun b hb ↦ by
    by_cases hbi : b = i
    · subst hbi; simp [hβ a (Finset.mem_filter.mp hb).2]
    · simp [Pi.single_eq_of_ne hbi]

/-- When `i ≤ j`, ordering `x_i` before `x_j` incurs cocycle factor `1`. -/
theorem mulFactor_single_single_of_le {i j : Fin n} (h : i ≤ j) :
    mulFactor q (Pi.single i 1) (Pi.single j 1) = 1 :=
  mulFactor_single_eq_one q i 1 _ fun _ ha ↦
    Pi.single_eq_of_ne (ne_of_lt (lt_of_lt_of_le ha h)) 1

/-- When `i < j`, moving `x_j` past `x_i` multiplies by `q i j`. -/
theorem mulFactor_single_single_of_lt {i j : Fin n} (h : i < j) :
    mulFactor q (Pi.single j 1) (Pi.single i 1) = q i j := by
  rw [mulFactor_def, Finset.prod_eq_single i
    (fun _ _ hai ↦ Finset.prod_eq_one fun _ _ ↦ by simp [Pi.single_eq_of_ne hai])
    (fun hi ↦ absurd (Finset.mem_univ i) hi),
    Finset.prod_eq_single j (fun _ _ hbj ↦ by simp [Pi.single_eq_of_ne hbj])
    (fun hj ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩) hj)]; simp
end MulFactor

@[simp, grind =] theorem mulFactor_of_all_ones (α β : Fin n → ℕ) :
    mulFactor (Matrix.of fun _ _ : Fin n ↦ (1 : R)) α β = 1 := by simp [mulFactor]

/-- Multiplicative identity `1 = basis 0` of `QuantumAffineSpace q`. -/
noncomputable instance instOne : One (QuantumAffineSpace q) := ⟨basis 0⟩

theorem one_def : (1 : QuantumAffineSpace q) = basis 0 := rfl

@[simp, grind =] theorem coeff_one (α : Fin n → ℕ) :
    coeff α (1 : QuantumAffineSpace q) = if α = 0 then 1 else 0 := by simp [one_def, eq_comm]

/-- Twisted convolution product `basis α * basis β = mulFactor q α β • basis (α + β)`. -/
noncomputable instance instMul : Mul (QuantumAffineSpace q) where
  mul f g := ⟨f.toFinsupp.sum fun α r₁ ↦ g.toFinsupp.sum fun β r₂ ↦
    Finsupp.single (α + β) (r₁ * r₂ * mulFactor q α β)⟩

theorem mul_def (f g : QuantumAffineSpace q) :
    (f * g).toFinsupp = f.toFinsupp.sum fun α r₁ ↦ g.toFinsupp.sum fun β r₂ ↦
      Finsupp.single (α + β) (r₁ * r₂ * mulFactor q α β) := rfl

/-- Product of two ordered monomials in `QuantumAffineSpace q`. -/
@[simp, grind =] theorem basis_mul_basis (α β : Fin n → ℕ) :
    (basis α : QuantumAffineSpace q) * basis β = mulFactor q α β • basis (α + β) := by
  apply QuantumAffineSpace.ext
  rw [mul_def, basis_def, basis_def, toFinsupp_smul, basis_def,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp [Finsupp.smul_single]

private theorem left_distrib_aux (f g h : QuantumAffineSpace q) : f * (g + h) = f * g + f * h := by
  apply QuantumAffineSpace.ext; simp only [mul_def, toFinsupp_add]; rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun α _ ↦ Finsupp.sum_add_index' (by simp)
    fun β r₁ r₂ ↦ by simp only [mul_add, add_mul, Finsupp.single_add]

private theorem right_distrib_aux (f g h : QuantumAffineSpace q) : (f + g) * h = f * h + g * h := by
  apply QuantumAffineSpace.ext; simp only [mul_def, toFinsupp_add]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun α r₁ r₂ ↦ ?_
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun β _ ↦ by simp only [add_mul, Finsupp.single_add]

private theorem zero_mul_aux (f : QuantumAffineSpace q) : (0 : QuantumAffineSpace q) * f = 0 :=
  QuantumAffineSpace.ext (by simp [mul_def])

private theorem mul_zero_aux (f : QuantumAffineSpace q) : f * (0 : QuantumAffineSpace q) = 0 :=
  QuantumAffineSpace.ext (by simp [mul_def])

private theorem smul_mul_assoc_aux (r : R) (f g : QuantumAffineSpace q) :
    r • f * g = r • (f * g) := by
  apply QuantumAffineSpace.ext; simp only [mul_def, toFinsupp_smul, Finsupp.smul_sum]
  rw [Finsupp.sum_smul_index' (by simp)]
  exact Finsupp.sum_congr fun α _ ↦ Finsupp.sum_congr fun β _ ↦ by
    simp only [Finsupp.smul_single, smul_eq_mul, mul_assoc]

private theorem mul_smul_comm_aux (r : R) (f g : QuantumAffineSpace q) :
    f * (r • g) = r • (f * g) := by
  apply QuantumAffineSpace.ext; simp only [mul_def, toFinsupp_smul, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun α _ ↦ ?_; rw [Finsupp.sum_smul_index' (by simp)]
  exact Finsupp.sum_congr fun β _ ↦ by simp only [Finsupp.smul_single, smul_eq_mul]; congr 1; ring

@[elab_as_elim] private theorem induction_on₂
    {P : QuantumAffineSpace q → QuantumAffineSpace q → Prop} (u v : QuantumAffineSpace q)
    (zero_left : ∀ v, P 0 v) (zero_right : ∀ u, P u 0)
    (add_left : ∀ u₁ u₂ v, P u₁ v → P u₂ v → P (u₁ + u₂) v)
    (add_right : ∀ u v₁ v₂, P u v₁ → P u v₂ → P u (v₁ + v₂))
    (basis_smul : ∀ (α : Fin n → ℕ) (r₁ : R) (β : Fin n → ℕ) (r₂ : R),
      P (r₁ • basis α) (r₂ • basis β)) : P u v :=
  u.induction_on (zero_left v) (fun α r₁ ↦ v.induction_on (zero_right _) (basis_smul α r₁)
    (add_right _)) (fun u₁ u₂ hu₁ hu₂ ↦ add_left u₁ u₂ v hu₁ hu₂)

private theorem mul_assoc_aux (f g h : QuantumAffineSpace q) : f * g * h = f * (g * h) :=
  f.induction_on₂ g (by simp [zero_mul_aux]) (by simp [zero_mul_aux, mul_zero_aux])
    (fun _ _ _ h₁ h₂ ↦ by rw [right_distrib_aux, right_distrib_aux, right_distrib_aux, h₁, h₂])
    (fun _ _ _ h₁ h₂ ↦ by
      rw [left_distrib_aux, right_distrib_aux, right_distrib_aux, left_distrib_aux, h₁, h₂])
    fun α r₁ β r₂ ↦ h.induction_on (by simp [mul_zero_aux]) (fun γ r₃ ↦ by
      simp only [smul_mul_assoc_aux, mul_smul_comm_aux, basis_mul_basis, smul_smul, add_assoc]
      congr 1; have hcoc := mulFactor_assoc q α β γ
      calc r₃ * (r₂ * (r₁ * mulFactor q α β) * mulFactor q (α + β) γ)
          = r₁ * r₂ * r₃ * (mulFactor q α β * mulFactor q (α + β) γ) := by ring
        _ = r₃ * (r₂ * mulFactor q β γ) * (r₁ * mulFactor q α (β + γ)) := by rw [hcoc]; ring)
      fun _ _ hh₁ hh₂ ↦ by rw [left_distrib_aux, left_distrib_aux, left_distrib_aux, hh₁, hh₂]

/-- Unital associative semiring structure on `QuantumAffineSpace q`. -/
noncomputable instance instSemiring : Semiring (QuantumAffineSpace q) where
  left_distrib := by exact left_distrib_aux
  right_distrib := by exact right_distrib_aux
  zero_mul := by exact zero_mul_aux
  mul_zero := by exact mul_zero_aux
  mul_assoc := by exact mul_assoc_aux
  one_mul f := by
    exact f.induction_on (mul_zero_aux 1)
      (fun _ _ ↦ by rw [mul_smul_comm_aux, one_def, basis_mul_basis]; simp)
      (fun _ _ hu hv ↦ by rw [left_distrib_aux, hu, hv])
  mul_one f := by
    exact f.induction_on (zero_mul_aux 1)
      (fun _ _ ↦ by rw [smul_mul_assoc_aux, one_def, basis_mul_basis]; simp)
      (fun _ _ hu hv ↦ by rw [right_distrib_aux, hu, hv])

@[simp, grind =] theorem basis_zero : (basis 0 : QuantumAffineSpace q) = 1 := rfl

/-- `R`-algebra structure on `QuantumAffineSpace q`. -/
noncomputable instance instAlgebra : Algebra R (QuantumAffineSpace q) where
  algebraMap :=
    { toFun := fun r ↦ r • (1 : QuantumAffineSpace q), map_one' := one_smul R 1,
      map_mul' := fun _ _ ↦ by
        rw [mul_smul_comm_aux, smul_mul_assoc_aux, mul_one, ← mul_smul, mul_comm, mul_smul],
      map_zero' := zero_smul R 1, map_add' := fun r s ↦ add_smul r s 1 }
  commutes' r f := by
    change r • (1 : QuantumAffineSpace q) * f = f * (r • (1 : QuantumAffineSpace q))
    rw [smul_mul_assoc_aux, mul_smul_comm_aux, one_mul, mul_one]
  smul_def' r f := by
    change r • f = r • (1 : QuantumAffineSpace q) * f; rw [smul_mul_assoc_aux, one_mul]

/-- `algebraMap R (QuantumAffineSpace q) r` acts by scalar multiplication on `1`. -/
theorem algebraMap_eq_smul_one (r : R) : algebraMap R (QuantumAffineSpace q) r = r • 1 := rfl

@[simp, grind =] theorem coeff_algebraMap (r : R) (α : Fin n → ℕ) :
    coeff α (algebraMap R (QuantumAffineSpace q) r) = if α = 0 then r else 0 := by
  rw [algebraMap_eq_smul_one, map_smul, coeff_one, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- `QuantumAffineSpace q` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (QuantumAffineSpace q) :=
  ⟨⟨1, 0, fun h ↦ by have h0 := congrArg (coeff 0) h; simp at h0⟩⟩

/-! ### 4. Canonical generators, ordered PBW monomials, and degree-2 coefficients -/

/-- Canonical coordinate generator `x_i = basis (Pi.single i 1)`. -/
noncomputable def gen (i : Fin n) : QuantumAffineSpace q := basis (Pi.single i 1)

theorem gen_def (i : Fin n) : (gen i : QuantumAffineSpace q) = basis (Pi.single i 1) := rfl

@[simp, grind =] theorem coeff_gen (i : Fin n) (α : Fin n → ℕ) :
    coeff α (gen i : QuantumAffineSpace q) = if Pi.single i 1 = α then 1 else 0 := by simp [gen_def]

/-- When `i ≤ j`, `gen i * gen j = basis (Pi.single i 1 + Pi.single j 1)`. -/
theorem gen_mul_gen_of_le {i j : Fin n} (h : i ≤ j) :
    (gen i : QuantumAffineSpace q) * gen j = basis (Pi.single i 1 + Pi.single j 1) := by
  rw [gen_def, gen_def, basis_mul_basis, mulFactor_single_single_of_le q h, one_smul]

/-- Upper-triangular skew-commutation: for `i < j`, `gen j * gen i = q i j • (gen i * gen j)`. -/
theorem gen_mul_gen_of_lt {i j : Fin n} (h : i < j) :
    (gen j : QuantumAffineSpace q) * gen i = q i j • (gen i * gen j) := by
  rw [gen_mul_gen_of_le h.le, gen_def, gen_def, basis_mul_basis,
    mulFactor_single_single_of_lt q h, add_comm]

/-- Lower-triangular skew-commutation for multiplicatively antisymmetric `q` and `j < i`. -/
theorem gen_mul_gen_of_gt (hq : q.IsMultAntisymmetric) {i j : Fin n} (h : j < i) :
    (gen j : QuantumAffineSpace q) * gen i = q i j • (gen i * gen j) := by
  rw [gen_mul_gen_of_lt h, smul_smul, hq.mul_swap i j, one_smul]

/-- Full skew-commutation: `gen j * gen i = q i j • (gen i * gen j)` for all `i, j : Fin n`. -/
theorem gen_mul_gen (hq : q.IsMultAntisymmetric) (i j : Fin n) :
    (gen j : QuantumAffineSpace q) * gen i = q i j • (gen i * gen j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact gen_mul_gen_of_lt h
  · rw [hq.diag i, one_smul]
  · exact gen_mul_gen_of_gt hq h

@[simp, grind =] theorem gen_pow (i : Fin n) :
    ∀ k : ℕ, (gen i : QuantumAffineSpace q) ^ k = basis (Pi.single i k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, gen_pow i k, gen_def, basis_mul_basis,
      mulFactor_single_eq_one q i k _ fun _ ha ↦ Pi.single_eq_of_ne (ne_of_lt ha) 1, one_smul]
    congr 1; ext j; by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]

private theorem list_prod_gen_pow_eq_basis (α : Fin n → ℕ) :
    ∀ l : List (Fin n), l.Pairwise (· < ·) →
      (l.map fun i ↦ (gen i : QuantumAffineSpace q) ^ α i).prod =
        basis (fun j ↦ if j ∈ l then α j else 0)
  | [], _ => by simp [← basis_zero]; rfl
  | a :: t, hl => by
    rw [List.pairwise_cons] at hl
    rw [List.map_cons, List.prod_cons, list_prod_gen_pow_eq_basis α t hl.2, gen_pow,
      basis_mul_basis, mulFactor_single_eq_one q a (α a) _ fun i hi ↦ by
        simp [show i ∉ t from fun h ↦ absurd (lt_trans hi (hl.1 i h)) (lt_irrefl i)], one_smul]
    congr 1; ext j; by_cases hja : j = a
    · subst hja; simp [show j ∉ t from fun hat ↦ absurd (hl.1 j hat) (lt_irrefl j)]
    · simp [hja]

/-- Ordered PBW monomial factorization: `basis α = x_0^{α 0} ⋯ x_{n-1}^{α (n-1)}`. -/
theorem basis_eq_list_prod (α : Fin n → ℕ) :
    (basis α : QuantumAffineSpace q) =
      ((List.finRange n).map fun i ↦ (gen i : QuantumAffineSpace q) ^ α i).prod := by
  rw [list_prod_gen_pow_eq_basis α _ (List.sortedLT_finRange n).pairwise]; congr 1; ext j; simp

private theorem piSingle_one_ne {i j : Fin n} (h : i ≠ j) :
    (Pi.single i (1 : ℕ) : Fin n → ℕ) ≠ Pi.single j 1 := fun heq ↦ by
  have hi := congrFun heq i; simp [Pi.single_eq_of_ne h] at hi

private theorem single_add_single_eq_iff {a b s t : Fin n} :
    (Pi.single a (1 : ℕ) + Pi.single b 1 : Fin n → ℕ) = Pi.single s 1 + Pi.single t 1 ↔
      (a = s ∧ b = t) ∨ (a = t ∧ b = s) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [rfl; exact add_comm _ _]⟩
  have ha : (Pi.single s (1 : ℕ) + Pi.single t 1 : Fin n → ℕ) a ≥ 1 := by rw [← h]; simp
  have hst : a = s ∨ a = t := by
    by_contra hne; push Not at hne; simp [Pi.single_eq_of_ne hne.1, Pi.single_eq_of_ne hne.2] at ha
  have hcan {x y : Fin n} (hxy : (Pi.single x (1 : ℕ) : Fin n → ℕ) = Pi.single y 1) : x = y :=
    by_contra fun hne ↦ piSingle_one_ne hne hxy
  rcases hst with rfl | rfl
  · exact Or.inl ⟨rfl, hcan (add_left_cancel h)⟩
  · exact Or.inr ⟨rfl, hcan (add_left_cancel (h.trans (add_comm _ _)))⟩

/-- Degree-2 coefficient of `gen a * gen b` (`a ≤ b`) at `e_s + e_t` (`s ≤ t`). -/
theorem coeff_gen_mul_gen_of_le {a b s t : Fin n} (hab : a ≤ b) (hst : s ≤ t) :
    coeff (Pi.single s 1 + Pi.single t 1) ((gen a : QuantumAffineSpace q) * gen b) =
      if a = s ∧ b = t then 1 else 0 := by
  rw [gen_mul_gen_of_le hab, coeff_basis]
  have hiff : ((a = s ∧ b = t) ∨ (a = t ∧ b = s)) ↔ (a = s ∧ b = t) :=
    ⟨fun h ↦ h.elim id fun ⟨h1, h2⟩ ↦ by
      subst h1 h2; exact ⟨(le_antisymm hst hab).symm, le_antisymm hst hab⟩, Or.inl⟩
  simp only [single_add_single_eq_iff, hiff]

/-- Degree-2 coefficient of `gen a * gen b` (`b < a`) at `e_s + e_t` (`s ≤ t`). -/
theorem coeff_gen_mul_gen_of_lt {a b s t : Fin n} (hba : b < a) (hst : s ≤ t) :
    coeff (Pi.single s 1 + Pi.single t 1) ((gen a : QuantumAffineSpace q) * gen b) =
      if b = s ∧ a = t then q s t else 0 := by
  rw [gen_mul_gen_of_lt hba, map_smul, coeff_gen_mul_gen_of_le hba.le hst, smul_eq_mul]
  by_cases h : b = s ∧ a = t
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [h]

/-- Unified degree-2 coefficient of `gen a * gen b` at `e_s + e_t` (`s ≤ t`). -/
theorem coeff_gen_mul_gen (a b : Fin n) {s t : Fin n} (hst : s ≤ t) :
    coeff (Pi.single s 1 + Pi.single t 1) ((gen a : QuantumAffineSpace q) * gen b) =
      if a = s ∧ b = t then 1 else if a = t ∧ b = s then q s t else 0 := by
  rcases le_or_gt a b with hab | hba
  · rw [coeff_gen_mul_gen_of_le hab hst]; by_cases h : a = s ∧ b = t
    · simp [h]
    · simp [h, show ¬(a = t ∧ b = s) from fun ⟨h1, h2⟩ ↦
        h (by subst h1 h2; exact ⟨(le_antisymm hst hab).symm, le_antisymm hst hab⟩)]
  · rw [coeff_gen_mul_gen_of_lt hba hst]
    simp [show ¬(a = s ∧ b = t) from fun ⟨ha, hb⟩ ↦ not_lt_of_ge (ha ▸ hb ▸ hst) hba, and_comm]

/-- Unified degree-2 coefficient formula for `(∑ a, u a • gen a) * (∑ b, v b • gen b)` (`s ≤ t`). -/
theorem coeff_sum_mul_sum (u v : Fin n → R) {s t : Fin n} (hst : s ≤ t) :
    coeff (Pi.single s 1 + Pi.single t 1)
      ((∑ a : Fin n, u a • (gen a : QuantumAffineSpace q)) *
        (∑ b : Fin n, v b • (gen b : QuantumAffineSpace q))) =
      if s = t then u s * v s else u s * v t + q s t * (u t * v s) := by
  simp only [Finset.sum_mul_sum, map_sum, smul_mul_smul_comm, map_smul, coeff_gen_mul_gen _ _ hst,
    smul_eq_mul]
  by_cases hst_eq : s = t
  · subst hst_eq; simp only [↓reduceIte]
    rw [Finset.sum_eq_single s (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h])
      (absurd (Finset.mem_univ s)), Finset.sum_eq_single s (fun _ _ h ↦ by simp [h])
      (absurd (Finset.mem_univ s))]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hst_eq]
    have hsum (a : Fin n) : (∑ b : Fin n, u a * v b *
        if a = s ∧ b = t then 1 else if a = t ∧ b = s then q s t else 0) =
        (if a = s then u s * v t else 0) + (if a = t then q s t * (u t * v s) else 0) := by
      by_cases has : a = s
      · subst has; rw [Finset.sum_eq_single t (fun _ _ h ↦ by simp [hst_eq, h])
          (absurd (Finset.mem_univ t))]; simp [hst_eq]
      · by_cases hat : a = t
        · subst hat; rw [Finset.sum_eq_single s (fun _ _ h ↦ by simp [Ne.symm hst_eq, h])
            (absurd (Finset.mem_univ s))]; simp [Ne.symm hst_eq, mul_comm]
        · rw [Finset.sum_eq_zero fun _ _ ↦ by simp [has, hat]]; simp [has, hat]
    simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Diagonal degree-2 coefficient of `(∑ a, u a • gen a) * (∑ b, v b • gen b)` at `e_s + e_s`. -/
theorem coeff_sum_mul_sum_same (u v : Fin n → R) (s : Fin n) :
    coeff (Pi.single s 1 + Pi.single s 1)
      ((∑ a : Fin n, u a • (gen a : QuantumAffineSpace q)) *
        (∑ b : Fin n, v b • (gen b : QuantumAffineSpace q))) = u s * v s := by
  simpa using coeff_sum_mul_sum (q := q) u v (le_refl s)

/-- Off-diagonal degree-2 coefficient of `(∑ a, u a • gen a) * (∑ b, v b • gen b)` (`s < t`). -/
theorem coeff_sum_mul_sum_of_lt (u v : Fin n → R) {s t : Fin n} (hst : s < t) :
    coeff (Pi.single s 1 + Pi.single t 1)
      ((∑ a : Fin n, u a • (gen a : QuantumAffineSpace q)) *
        (∑ b : Fin n, v b • (gen b : QuantumAffineSpace q))) = u s * v t + q s t * (u t * v s) := by
  simpa [ne_of_lt hst] using coeff_sum_mul_sum (q := q) u v hst.le
end Semiring

/-! ### 5. Universal property -/
section Lift
variable {R : Type*} [CommSemiring R] {n : ℕ} {q : Matrix (Fin n) (Fin n) R}
variable {A : Type*} [Semiring A] [Algebra R A]
private theorem mul_pow_of_qcomm {c : R} {u v : A} (h : v * u = c • (u * v)) :
    ∀ a : ℕ, v * u ^ a = c ^ a • (u ^ a * v)
  | 0 => by simp
  | a + 1 => by
    rw [pow_succ, ← mul_assoc, mul_pow_of_qcomm h a, Algebra.smul_mul_assoc, mul_assoc, h,
      Algebra.mul_smul_comm, smul_smul, ← pow_succ, mul_assoc]

private theorem pow_mul_pow_of_qcomm {c : R} {u v : A} (h : v * u = c • (u * v)) (a : ℕ) :
    ∀ b : ℕ, v ^ b * u ^ a = c ^ (b * a) • (u ^ a * v ^ b)
  | 0 => by simp
  | b + 1 => by
    rw [pow_succ', mul_assoc, pow_mul_pow_of_qcomm h a b, Algebra.mul_smul_comm, ← mul_assoc,
      mul_pow_of_qcomm h a, Algebra.smul_mul_assoc, smul_smul, ← pow_add, ← Nat.succ_mul,
      mul_assoc, ← pow_succ']

private def listFactor (q : Matrix (Fin n) (Fin n) R) (α β : Fin n → ℕ) : List (Fin n) → R
  | [] => 1
  | a :: t => (t.map fun j ↦ q a j ^ (α j * β a)).prod * listFactor q α β t

private theorem list_prod_mul_pow_comm (f : Fin n → A)
    (hf : ∀ i j : Fin n, i < j → f j * f i = q i j • (f i * f j)) (α : Fin n → ℕ) (a : Fin n)
    (k : ℕ) : ∀ t : List (Fin n), (∀ b ∈ t, a < b) →
      (t.map fun j ↦ f j ^ α j).prod * f a ^ k =
        (t.map fun j ↦ q a j ^ (α j * k)).prod • (f a ^ k * (t.map fun j ↦ f j ^ α j).prod)
  | [], _ => by simp
  | b :: t', ht => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc,
      list_prod_mul_pow_comm f hf α a k t' (fun c hc ↦ ht c (List.mem_cons_of_mem b hc)),
      Algebra.mul_smul_comm, ← mul_assoc,
      pow_mul_pow_of_qcomm (hf a b (ht b List.mem_cons_self)) k (α b), Algebra.smul_mul_assoc,
      smul_smul, mul_assoc, mul_comm (q a b ^ (α b * k))]

private theorem list_prod_mul_list_prod (f : Fin n → A)
    (hf : ∀ i j : Fin n, i < j → f j * f i = q i j • (f i * f j)) (α β : Fin n → ℕ) :
    ∀ l : List (Fin n), l.Pairwise (· < ·) →
      (l.map fun i ↦ f i ^ α i).prod * (l.map fun i ↦ f i ^ β i).prod =
        listFactor q α β l • (l.map fun i ↦ f i ^ (α + β) i).prod
  | [], _ => by simp [listFactor]
  | a :: t, hl => by
    rw [List.pairwise_cons] at hl; simp only [List.map_cons, List.prod_cons, listFactor]
    rw [mul_assoc (f a ^ α a), ← mul_assoc _ (f a ^ β a),
      list_prod_mul_pow_comm f hf α a (β a) t hl.1, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      mul_assoc (f a ^ β a), ← mul_assoc (f a ^ α a), ← pow_add,
      list_prod_mul_list_prod f hf α β t hl.2, Algebra.mul_smul_comm, smul_smul]; rfl

private theorem listFactor_eq_prod (α β : Fin n → ℕ) : ∀ l : List (Fin n), l.Pairwise (· < ·) →
    listFactor q α β l = ∏ i ∈ l.toFinset, ∏ j ∈ l.toFinset.filter (i < ·), q i j ^ (α j * β i)
  | [], _ => by simp [listFactor]
  | a :: t, hl => by
    rw [List.pairwise_cons] at hl
    have hat : a ∉ t.toFinset := fun h ↦ absurd (hl.1 a (List.mem_toFinset.mp h)) (lt_irrefl a)
    rw [listFactor, listFactor_eq_prod α β t hl.2, List.toFinset_cons, Finset.prod_insert hat]
    congr 1
    · rw [show (insert a t.toFinset).filter (a < ·) = t.toFinset by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
        exact ⟨fun ⟨hm, hlt⟩ ↦ hm.resolve_left (ne_of_gt hlt), fun hj ↦ ⟨Or.inr hj, hl.1 j hj⟩⟩,
        List.prod_toFinset _ (hl.2.imp fun h ↦ ne_of_lt h)]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hai : a < i := hl.1 i (List.mem_toFinset.mp hi)
      rw [show (insert a t.toFinset).filter (i < ·) = t.toFinset.filter (i < ·) by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hm, hlt⟩ ↦ ⟨hm.resolve_left (fun h ↦ not_lt_of_gt hai (h ▸ hlt)), hlt⟩,
          fun ⟨hm, hlt⟩ ↦ ⟨Or.inr hm, hlt⟩⟩]

private theorem list_prod_single_one (f : Fin n → A) (i : Fin n) :
    ((List.finRange n).map fun j ↦ f j ^ (Pi.single i (1 : ℕ) j)).prod = f i := by
  let rec hgen : ∀ l : List (Fin n), l.Nodup →
      (l.map fun j ↦ f j ^ (Pi.single i (1 : ℕ) j)).prod = if i ∈ l then f i else 1
    | [], _ => by simp
    | a :: t, hl => by
      rw [List.nodup_cons] at hl; rw [List.map_cons, List.prod_cons, hgen t hl.2]
      by_cases hai : a = i
      · subst hai; simp [hl.1]
      · simp [Ne.symm hai]
  rw [hgen (List.finRange n) (List.nodup_finRange n)]; simp
section LiftMap
variable (f : Fin n → A) (hf : ∀ i j : Fin n, i < j → f j * f i = q i j • (f i * f j))
/-- Universal property of `QuantumAffineSpace q`: any family `f : Fin n → A` satisfying
`f j * f i = q i j • (f i * f j)` for `i < j` extends uniquely to `QuantumAffineSpace q →ₐ[R] A`
sending `gen i ↦ f i`. -/
noncomputable def lift : QuantumAffineSpace q →ₐ[R] A :=
  let φ := (basisMonomials q).constr R fun α ↦ ((List.finRange n).map fun i ↦ f i ^ α i).prod
  have hφ (α) : φ (basis α) = ((List.finRange n).map fun i ↦ f i ^ α i).prod := by
    simpa [φ] using (basisMonomials q).constr_basis R
      (fun α : Fin n → ℕ ↦ ((List.finRange n).map fun i ↦ f i ^ α i).prod) α
  AlgHom.ofLinearMap φ (by rw [one_def, hφ]; exact List.prod_eq_one fun _ hx ↦
    (by rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; simp)) fun u v ↦ by
    exact u.induction_on₂ v (by simp) (by simp)
      (fun _ _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, h₁, h₂])
      (fun _ _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, h₁, h₂]) fun α _ β _ ↦ by
        simp only [smul_mul_assoc, mul_smul_comm, basis_mul_basis, map_smul, hφ]
        rw [list_prod_mul_list_prod f hf α β _ (List.sortedLT_finRange n).pairwise,
          listFactor_eq_prod _ _ _ (List.sortedLT_finRange n).pairwise,
          show (List.finRange n).toFinset = Finset.univ by ext i; simp, mulFactor_def]

/-- `lift f hf` evaluates on a basis monomial `basis α` as `∏ i, f i ^ α i`. -/
@[simp, grind =] theorem lift_basis (α : Fin n → ℕ) :
    lift f hf (basis α) = ((List.finRange n).map fun i ↦ f i ^ α i).prod := by
  change (basisMonomials q).constr R (fun α ↦ _) (basis α) = _
  rw [← basisMonomials_apply q α]; exact (basisMonomials q).constr_basis R _ α

/-- `lift f hf` sends the generator `gen i` to `f i`. -/
@[simp, grind =] theorem lift_gen (i : Fin n) : lift f hf (gen i) = f i := by
  rw [gen_def, lift_basis, list_prod_single_one]
end LiftMap
/-- For multiplicatively antisymmetric `q`, upper-triangular skew-commutation relations on `f`
extend to all pairs `i, j : Fin n`. -/
theorem lift_comm_of_isMultAntisymmetric (hq : q.IsMultAntisymmetric) (f : Fin n → A)
    (hf : ∀ i j : Fin n, i < j → f j * f i = q i j • (f i * f j)) (i j : Fin n) :
    f j * f i = q i j • (f i * f j) := by
  simpa [lift_gen] using congrArg (lift f hf) (gen_mul_gen hq i j)

/-- Two `R`-algebra homomorphisms out of `QuantumAffineSpace q` agree when they agree on `gen`. -/
@[ext] theorem algHom_ext {φ ψ : QuantumAffineSpace q →ₐ[R] A}
    (h : ∀ i : Fin n, φ (gen i) = ψ (gen i)) : φ = ψ :=
  AlgHom.toLinearMap_injective <| (basisMonomials q).ext fun α ↦ by
    simp only [AlgHom.toLinearMap_apply, basisMonomials_apply, basis_eq_list_prod, map_list_prod,
      List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ ↦ by
      simp only [Function.comp_apply, map_pow, h i])
end Lift

/-! ### 6. Standard `ℕ`-grading (`GradedAlgebra`) -/
section Grading
variable {R : Type*} [CommSemiring R] {n : ℕ}
/-- Total degree `∑ i, α i` of an exponent vector `α : Fin n → ℕ`. -/
def totalDeg (α : Fin n → ℕ) : ℕ := ∑ i : Fin n, α i

theorem totalDeg_def (α : Fin n → ℕ) : totalDeg α = ∑ i : Fin n, α i := rfl

@[simp, grind =] theorem totalDeg_zero : totalDeg (0 : Fin n → ℕ) = 0 := by simp [totalDeg]

@[simp, grind =] theorem totalDeg_add (α β : Fin n → ℕ) :
    totalDeg (α + β) = totalDeg α + totalDeg β := by simp [totalDeg, Finset.sum_add_distrib]

@[simp, grind =] theorem totalDeg_single (i : Fin n) (k : ℕ) : totalDeg (Pi.single i k) = k := by
  simp [totalDeg]

@[simp, grind =] theorem totalDeg_eq_zero_iff (α : Fin n → ℕ) : totalDeg α = 0 ↔ α = 0 := by
  simp [totalDeg, funext_iff]

/-- An exponent vector has total degree `1` iff it is a standard basis vector `Pi.single i 1`. -/
theorem totalDeg_eq_one_iff (α : Fin n → ℕ) :
    totalDeg α = 1 ↔ ∃ i : Fin n, α = Pi.single i 1 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨i, rfl⟩; simp⟩
  have ⟨i, hi⟩ : ∃ i : Fin n, α i ≠ 0 := by
    by_contra hall; push Not at hall; have : totalDeg α = 0 := by simp [totalDeg, hall]
    omega
  have hai : α i = 1 := by
    have hle : α i ≤ 1 := h ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨i, funext fun j ↦ ?_⟩; by_cases hji : j = i
  · subst hji; simp [hai]
  · have hadd := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
    rw [← totalDeg_def, h, hai] at hadd
    have h0 : ∑ k ∈ Finset.univ.erase i, α k = 0 := by omega
    simp [Pi.single_eq_of_ne hji,
      Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
section GradeSubmodule
variable (q : Matrix (Fin n) (Fin n) R)
/-- Homogeneous degree-`d` `R`-submodule of `QuantumAffineSpace q`. -/
def grade (d : ℕ) : Submodule R (QuantumAffineSpace q) where
  carrier := {f | ∀ α, totalDeg α ≠ d → coeff α f = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hf hg α hα := by rw [map_add, hf α hα, hg α hα, add_zero]
  smul_mem' r _ hf α hα := by rw [map_smul, hf α hα, smul_zero]

@[simp, grind =] theorem mem_grade_iff (d : ℕ) (f : QuantumAffineSpace q) :
    f ∈ grade q d ↔ ∀ α, totalDeg α ≠ d → coeff α f = 0 := Iff.rfl

/-- Every basis monomial `basis α` belongs to `grade q (totalDeg α)`. -/
theorem basis_mem_grade (α : Fin n → ℕ) : (basis α : QuantumAffineSpace q) ∈ grade q (totalDeg α) :=
  fun _ hβ ↦ coeff_basis_of_ne fun h ↦ hβ (h ▸ rfl)

/-- Every canonical generator `gen i` has homogeneous degree `1`. -/
theorem gen_mem_grade_one (i : Fin n) : (gen i : QuantumAffineSpace q) ∈ grade q 1 := by
  simp [gen_def]

/-- The multiplicative identity `1` has homogeneous degree `0`. -/
theorem one_mem_grade_zero : (1 : QuantumAffineSpace q) ∈ grade q 0 := by
  simp

/-- Every scalar `algebraMap R _ r` has homogeneous degree `0`. -/
theorem algebraMap_mem_grade_zero (r : R) : algebraMap R (QuantumAffineSpace q) r ∈ grade q 0 :=
  Submodule.smul_mem _ r (one_mem_grade_zero q)

/-- An element has homogeneous degree `0` iff it is a scalar multiple of `1`. -/
theorem mem_grade_zero_iff (f : QuantumAffineSpace q) :
    f ∈ grade q 0 ↔ f = algebraMap R (QuantumAffineSpace q) (coeff 0 f) := by
  refine ⟨fun hf ↦ ?_, fun h ↦ h ▸ algebraMap_mem_grade_zero q (coeff 0 f)⟩
  ext α; by_cases hα : α = 0
  · subst hα; simp
  · rw [hf α (by simpa using hα), coeff_algebraMap, ite_eq_right_iff.mpr fun h ↦ absurd h hα]

/-- `R`-linear projection onto the homogeneous component of total degree `d`. -/
noncomputable def gradeProj (d : ℕ) : QuantumAffineSpace q →ₗ[R] QuantumAffineSpace q :=
  (basisMonomials q).constr R fun α ↦ if totalDeg α = d then basis α else 0

theorem gradeProj_def (d : ℕ) :
    gradeProj q d = (basisMonomials q).constr R fun α ↦ if totalDeg α = d then basis α else 0 := rfl

@[simp, grind =] theorem gradeProj_basis (d : ℕ) (α : Fin n → ℕ) :
    gradeProj q d (basis α) = if totalDeg α = d then basis α else 0 := by
  rw [gradeProj_def, ← basisMonomials_apply q α]; exact (basisMonomials q).constr_basis R _ α

@[simp, grind =] theorem coeff_gradeProj (d : ℕ) (α : Fin n → ℕ) (f : QuantumAffineSpace q) :
    coeff α (gradeProj q d f) = if totalDeg α = d then coeff α f else 0 :=
  f.induction_on (by simp) (fun β _ ↦ by
    simp only [map_smul, gradeProj_basis, coeff_basis, smul_eq_mul]
    by_cases hEq : β = α
    · subst hEq; by_cases hd : totalDeg β = d <;> simp [hd]
    · by_cases hd : totalDeg β = d <;> simp [hd, hEq])
    fun _ _ hu hv ↦ by simp only [map_add, hu, hv]; split_ifs <;> simp

/-- The output of `gradeProj q d` always lies in `grade q d`. -/
theorem gradeProj_mem_grade (d : ℕ) (f : QuantumAffineSpace q) : gradeProj q d f ∈ grade q d :=
  fun _ hα ↦ by simp [hα]

/-- `gradeProj q d` fixes elements of `grade q d`. -/
theorem gradeProj_eq_self_of_mem_grade {d : ℕ} {f : QuantumAffineSpace q} (hf : f ∈ grade q d) :
    gradeProj q d f = f := by
  ext α; rw [coeff_gradeProj]; exact ite_eq_left_iff.mpr fun h ↦ (hf α h).symm

/-- `gradeProj q d` annihilates elements of `grade q e` when `e ≠ d`. -/
theorem gradeProj_eq_zero_of_mem_grade_ne {d e : ℕ} {f : QuantumAffineSpace q}
    (hf : f ∈ grade q e) (h : e ≠ d) : gradeProj q d f = 0 := by
  ext α; rw [coeff_gradeProj, map_zero]; exact ite_eq_right_iff.mpr fun hα ↦ hf α (hα ▸ h.symm)

@[simp, grind =] theorem gradeProj_idem (d : ℕ) (f : QuantumAffineSpace q) :
    gradeProj q d (gradeProj q d f) = gradeProj q d f :=
  gradeProj_eq_self_of_mem_grade q (gradeProj_mem_grade q d f)

/-- Homogeneous projections onto distinct degrees are orthogonal. -/
theorem gradeProj_orthogonal {d e : ℕ} (h : d ≠ e) (f : QuantumAffineSpace q) :
    gradeProj q d (gradeProj q e f) = 0 :=
  gradeProj_eq_zero_of_mem_grade_ne q (gradeProj_mem_grade q e f) h.symm

/-- Every element of `QuantumAffineSpace q` equals the finite sum of its homogeneous projections. -/
theorem sum_gradeProj_eq (f : QuantumAffineSpace q) :
    (f.toFinsupp.support.image totalDeg).sum (fun d ↦ gradeProj q d f) = f := by
  ext α; rw [map_sum]; simp only [coeff_gradeProj]
  by_cases hm : α ∈ f.toFinsupp.support
  · rw [Finset.sum_eq_single (totalDeg α)
      (fun _ _ hd ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hd)
      (fun h ↦ absurd (Finset.mem_image_of_mem totalDeg hm) h)]; simp
  · have h0 : coeff α f = 0 := Finsupp.notMem_support_iff.mp hm
    rw [h0, Finset.sum_eq_zero]; intro _ _; split_ifs <;> rfl

/-- Multiplicative grading instance `SetLike.GradedMonoid (grade q)`. -/
instance instGradedMonoid : SetLike.GradedMonoid (grade q) where
  one_mem := one_mem_grade_zero q
  mul_mem d e u v hu hv := by
    rw [eq_sum_toFinsupp u, eq_sum_toFinsupp v, Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum]
    refine Submodule.sum_mem _ fun α hα ↦ Submodule.sum_mem _ fun β hβ ↦ ?_
    have hαd : totalDeg α = d := by by_contra h; exact (Finsupp.mem_support_iff.mp hα) (hu α h)
    have hβe : totalDeg β = e := by by_contra h; exact (Finsupp.mem_support_iff.mp hβ) (hv β h)
    rw [smul_mul_smul_comm, basis_mul_basis, smul_smul]
    exact Submodule.smul_mem _ _ (by simp [totalDeg_add, hαd, hβe])

private theorem coe_decomposeConstr_apply (f : QuantumAffineSpace q) (d : ℕ) :
    ((((basisMonomials q).constr R fun α ↦
      DirectSum.of (fun k ↦ ↥(grade q k)) (totalDeg α) ⟨basis α, basis_mem_grade q α⟩) f d :
        ↥(grade q d)) : QuantumAffineSpace q) = gradeProj q d f :=
  f.induction_on (by simp) (fun α _ ↦ by
    have hval := (basisMonomials q).constr_basis R
      (fun β ↦ DirectSum.of (fun k ↦ ↥(grade q k)) (totalDeg β) ⟨basis β, basis_mem_grade q β⟩) α
    rw [basisMonomials_apply] at hval
    rw [map_smul, map_smul, DirectSum.smul_apply, Submodule.coe_smul, hval, gradeProj_basis]
    by_cases hd : totalDeg α = d
    · subst hd; simp
    · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hd), hd])
    fun _ _ hu hv ↦ by simp only [map_add, DirectSum.add_apply, Submodule.coe_add, hu, hv]

/-- Standard `ℕ`-graded `R`-algebra structure on `QuantumAffineSpace q`. -/
noncomputable instance instGradedAlgebra : GradedAlgebra (grade q) where
  decompose' := (basisMonomials q).constr R fun α ↦
    DirectSum.of (fun d ↦ ↥(grade q d)) (totalDeg α) ⟨basis α, basis_mem_grade q α⟩
  left_inv f := f.induction_on (by simp)
    (fun α _ ↦ by
      have hval := (basisMonomials q).constr_basis R
        (fun β ↦ DirectSum.of (fun k ↦ ↥(grade q k)) (totalDeg β) ⟨basis β, basis_mem_grade q β⟩) α
      rw [basisMonomials_apply] at hval; change DirectSum.coeLinearMap (grade q) _ = _ • basis α
      rw [map_smul, hval, map_smul, DirectSum.coeLinearMap_of])
    (fun _ _ hu hv ↦ by simp only [map_add, hu, hv])
  right_inv x := DirectSum.induction_on x (by simp)
    (fun d y ↦ DFinsupp.ext fun k ↦ Subtype.ext <| by
      rw [DirectSum.coeAddMonoidHom_of, coe_decomposeConstr_apply]
      by_cases hdk : d = k
      · subst hdk; simp [gradeProj_eq_self_of_mem_grade q y.property]
      · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hdk),
          gradeProj_eq_zero_of_mem_grade_ne q y.property hdk])
    (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])

@[simp, grind =] theorem coe_decompose_eq_gradeProj (f : QuantumAffineSpace q) (d : ℕ) :
    ((DirectSum.decompose (grade q) f d : ↥(grade q d)) : QuantumAffineSpace q) =
      gradeProj q d f := coe_decomposeConstr_apply q f d

/-- Mathlib's `GradedAlgebra.proj (grade q) d` coincides with `gradeProj q d`. -/
theorem gradedAlgebra_proj_eq_gradeProj (d : ℕ) :
    GradedAlgebra.proj (grade q) d = gradeProj q d :=
  LinearMap.ext fun f ↦ coe_decompose_eq_gradeProj q f d

private theorem coeff_single_sum_smul_gen (v : Fin n → R) (j : Fin n) :
    coeff (Pi.single j 1) (∑ i : Fin n, v i • (gen i : QuantumAffineSpace q)) = v j := by
  simp only [map_sum, map_smul, coeff_gen, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun _ _ hij ↦ by simp [piSingle_one_ne hij])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp

/-- Canonical `R`-linear isomorphism `(Fin n → R) ≃ₗ[R] ↥(grade q 1)`. -/
noncomputable def gradeOneLinearEquiv : (Fin n → R) ≃ₗ[R] ↥(grade q 1) where
  toFun v := ⟨∑ i : Fin n, v i • (gen i : QuantumAffineSpace q),
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (gen_mem_grade_one q i)⟩
  map_add' _ _ := Subtype.ext <| by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Submodule.coe_add]
  map_smul' _ _ := Subtype.ext <| by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply,
      SetLike.val_smul]
  invFun x i := coeff (Pi.single i 1) x.val
  left_inv v := by exact funext (coeff_single_sum_smul_gen q v)
  right_inv x := Subtype.ext <| by
    ext α; by_cases hdeg : totalDeg α = 1
    · rcases (totalDeg_eq_one_iff α).mp hdeg with ⟨j, rfl⟩
      exact coeff_single_sum_smul_gen q (fun i ↦ coeff (Pi.single i 1) x.val) j
    · rw [x.property α hdeg, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
        have hne : (Pi.single i (1 : ℕ) : Fin n → ℕ) ≠ α := fun h ↦ hdeg (h ▸ totalDeg_single i 1)
        simp [hne]

@[simp, grind =] theorem coe_gradeOneLinearEquiv_apply (v : Fin n → R) :
    (gradeOneLinearEquiv q v : QuantumAffineSpace q) = ∑ i : Fin n, v i • gen i := rfl

@[simp, grind =] theorem gradeOneLinearEquiv_symm_apply (x : ↥(grade q 1)) (i : Fin n) :
    (gradeOneLinearEquiv q).symm x i = coeff (Pi.single i 1) x.val := rfl

/-- Canonical `R`-basis of `↥(grade q 1)` given by `⟨gen i, gen_mem_grade_one q i⟩`. -/
noncomputable def gradeOneBasis : Module.Basis (Fin n) R ↥(grade q 1) :=
  (Pi.basisFun R (Fin n)).map (gradeOneLinearEquiv q)

theorem gradeOneBasis_def :
    gradeOneBasis q = (Pi.basisFun R (Fin n)).map (gradeOneLinearEquiv q) := rfl

@[simp, grind =] theorem gradeOneBasis_apply (i : Fin n) :
    gradeOneBasis q i = ⟨gen i, gen_mem_grade_one q i⟩ := Subtype.ext <| by
  rw [gradeOneBasis_def, Module.Basis.map_apply, Pi.basisFun_apply, coe_gradeOneLinearEquiv_apply]
  change ∑ j : Fin n, (Pi.single i (1 : R) : Fin n → R) j • (gen j : QuantumAffineSpace q) = gen i
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
    (fun h ↦ absurd (Finset.mem_univ i) h)]; simp

@[simp, grind =] theorem gradeOneBasis_repr_apply (x : ↥(grade q 1)) (i : Fin n) :
    (gradeOneBasis q).repr x i = coeff (Pi.single i 1) x.val := by simp [gradeOneBasis_def]
end GradeSubmodule
section GradedLift
variable {q : Matrix (Fin n) (Fin n) R} {A : Type*} [Semiring A] [Algebra R A]
variable {ℬ : ℕ → Submodule R A} [GradedAlgebra ℬ]
section GradedLiftMap
variable (f : Fin n → A) (hf₁ : ∀ i : Fin n, f i ∈ ℬ 1)
variable (hf : ∀ i j : Fin n, i < j → f j * f i = q i j • (f i * f j))
/-- Graded universal property: degree-`1` elements `f : Fin n → A` in an `ℕ`-graded `R`-algebra
`ℬ` satisfying `f j * f i = q i j • (f i * f j)` for `i < j` induce `grade q →ₐᵍ[R] ℬ`. -/
noncomputable def liftGradedAlgHom : grade q →ₐᵍ[R] ℬ where
  toAlgHom := lift f hf
  map_mem {d x} hx := by
    change lift f hf x ∈ ℬ d; rw [eq_sum_toFinsupp x, map_finsuppSum, Finsupp.sum]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    have hdeg : totalDeg α = d := by by_contra h; exact (Finsupp.mem_support_iff.mp hα) (hx α h)
    rw [map_smul, lift_basis]; refine Submodule.smul_mem _ _ ?_
    have hsum : ((List.finRange n).map α).sum = d := by
      rw [← hdeg, totalDeg_def, ← List.sum_toFinset _ (List.nodup_finRange n),
        show (List.finRange n).toFinset = Finset.univ by ext i; simp]
    simpa [hsum] using SetLike.list_prod_map_mem_graded (A := ℬ) (List.finRange n) α
      (fun i ↦ f i ^ α i)
      (fun i _ ↦ by simpa [smul_eq_mul] using SetLike.pow_mem_graded (α i) (hf₁ i))

@[simp, grind =] theorem liftGradedAlgHom_toAlgHom :
    (liftGradedAlgHom (q := q) (ℬ := ℬ) f hf₁ hf).toAlgHom = lift f hf := rfl

@[simp, grind =] theorem liftGradedAlgHom_apply (x : QuantumAffineSpace q) :
    liftGradedAlgHom (q := q) (ℬ := ℬ) f hf₁ hf x = lift f hf x := rfl

@[grind =] theorem liftGradedAlgHom_gen (i : Fin n) :
    liftGradedAlgHom (q := q) (ℬ := ℬ) f hf₁ hf (gen i) = f i := by simp
end GradedLiftMap
/-- Two graded `R`-algebra homomorphisms out of `grade q` agree when they agree on `gen`. -/
@[ext] theorem gradedAlgHom_ext {φ ψ : grade q →ₐᵍ[R] ℬ}
    (h : ∀ i : Fin n, φ (gen i) = ψ (gen i)) : φ = ψ :=
  GradedAlgHom.coe_toAlgHom_injective (algHom_ext h)
end GradedLift
end Grading

/-! ### 7. Commutative specialization (`q = 1`) -/
section CommutativeSpecialization
variable {R : Type*} [CommSemiring R] {n : ℕ}
/-- At the all-ones parameter matrix, multiplication on `QuantumAffineSpace` is commutative. -/
theorem mul_comm_of_all_ones
    (u v : QuantumAffineSpace (Matrix.of fun _ _ : Fin n ↦ (1 : R))) : u * v = v * u :=
  u.induction_on₂ v (by simp) (by simp)
    (fun _ _ _ h₁ h₂ ↦ by simp only [add_mul, mul_add, h₁, h₂])
    (fun _ _ _ h₁ h₂ ↦ by simp only [mul_add, add_mul, h₁, h₂]) fun α r₁ β r₂ ↦ by
      simp only [smul_mul_assoc, mul_smul_comm, basis_mul_basis, mulFactor_of_all_ones, one_smul,
        smul_smul]; rw [mul_comm r₂ r₁, add_comm α β]

/-- At the all-ones parameter matrix, `QuantumAffineSpace` is a commutative semiring. -/
noncomputable instance instCommSemiringAllOnes :
    CommSemiring (QuantumAffineSpace (Matrix.of fun _ _ : Fin n ↦ (1 : R))) :=
  { instSemiring with mul_comm := mul_comm_of_all_ones }
end CommutativeSpecialization
section AllOnesEquiv
/-- Canonical `R`-algebra isomorphism `QuantumAffineSpace (Matrix.of fun _ _ ↦ 1) ≃ₐ[R]
MvPolynomial (Fin n) R`. -/
noncomputable def allOnesAlgEquivMvPolynomial (R : Type*) [CommSemiring R] (n : ℕ) :
    QuantumAffineSpace (Matrix.of fun _ _ : Fin n ↦ (1 : R)) ≃ₐ[R] MvPolynomial (Fin n) R :=
  AlgEquiv.ofAlgHom
    (lift (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) fun i j _ ↦ by simp [mul_comm])
    (MvPolynomial.aeval fun i : Fin n ↦
      (gen i : QuantumAffineSpace (Matrix.of fun _ _ : Fin n ↦ (1 : R))))
    (MvPolynomial.algHom_ext fun i ↦ by simp) (algHom_ext fun i ↦ by simp)

@[simp, grind =] theorem allOnesAlgEquivMvPolynomial_gen (R : Type*) [CommSemiring R] {n : ℕ}
    (i : Fin n) : allOnesAlgEquivMvPolynomial R n (gen i) = MvPolynomial.X i := by
  simp [allOnesAlgEquivMvPolynomial]

@[simp, grind =] theorem allOnesAlgEquivMvPolynomial_symm_X (R : Type*) [CommSemiring R] {n : ℕ}
    (i : Fin n) : (allOnesAlgEquivMvPolynomial R n).symm (MvPolynomial.X i) = gen i := by
  simp [allOnesAlgEquivMvPolynomial]
end AllOnesEquiv

/-! ### 8. Ring structure, free-algebra quotient presentation, and noncommutative witness -/
section Ring
variable {R : Type*} [CommRing R] {n : ℕ} {q : Matrix (Fin n) (Fin n) R}
/-- Pointwise negation on `QuantumAffineSpace q`. -/
noncomputable instance instNeg : Neg (QuantumAffineSpace q) := ⟨fun f ↦ ⟨-f.toFinsupp⟩⟩

/-- Pointwise subtraction on `QuantumAffineSpace q`. -/
noncomputable instance instSub : Sub (QuantumAffineSpace q) :=
  ⟨fun f g ↦ ⟨f.toFinsupp - g.toFinsupp⟩⟩

/-- Integer scalar multiplication on `QuantumAffineSpace q`. -/
noncomputable instance instSMulInt : SMul ℤ (QuantumAffineSpace q) := ⟨fun k f ↦ ⟨k • f.toFinsupp⟩⟩

@[simp, grind =] theorem toFinsupp_neg (f : QuantumAffineSpace q) :
    (-f).toFinsupp = -f.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_sub (f g : QuantumAffineSpace q) :
    (f - g).toFinsupp = f.toFinsupp - g.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_zsmul (k : ℤ) (f : QuantumAffineSpace q) :
    (k • f).toFinsupp = k • f.toFinsupp := rfl

/-- Additive commutative group structure on `QuantumAffineSpace q` over a commutative ring `R`. -/
noncomputable instance instAddCommGroup : AddCommGroup (QuantumAffineSpace q) :=
  Function.Injective.addCommGroup toFinsupp (fun _ _ ↦ QuantumAffineSpace.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Unital associative ring structure on `QuantumAffineSpace q` over a commutative ring `R`. -/
noncomputable instance instRing : Ring (QuantumAffineSpace q) :=
  { instSemiring, instAddCommGroup with }

/-- At the all-ones parameter matrix, `QuantumAffineSpace` is a commutative ring. -/
noncomputable instance instCommRingAllOnes :
    CommRing (QuantumAffineSpace (Matrix.of fun _ _ : Fin n ↦ (1 : R))) :=
  { instRing with mul_comm := mul_comm_of_all_ones }
section Rel
variable (q : Matrix (Fin n) (Fin n) R)
/-- Defining skew-commutation relators `x_j x_i - q i j • (x_i x_j)` in `FreeAlgebra R (Fin n)`. -/
def relSet : Set (FreeAlgebra R (Fin n)) := { r | ∃ i j : Fin n,
  r = FreeAlgebra.ι R j * FreeAlgebra.ι R i - q i j • (FreeAlgebra.ι R i * FreeAlgebra.ι R j) }

theorem relSet_def : relSet q = { r | ∃ i j : Fin n, r = FreeAlgebra.ι R j * FreeAlgebra.ι R i -
    q i j • (FreeAlgebra.ι R i * FreeAlgebra.ι R j) } := rfl

@[grind =] theorem mem_relSet_iff (r : FreeAlgebra R (Fin n)) : r ∈ relSet q ↔ ∃ i j : Fin n,
    r = FreeAlgebra.ι R j * FreeAlgebra.ι R i - q i j • (FreeAlgebra.ι R i * FreeAlgebra.ι R j) :=
  Iff.rfl

/-- Two-sided ideal of `FreeAlgebra R (Fin n)` generated by `relSet q`. -/
def relIdeal : TwoSidedIdeal (FreeAlgebra R (Fin n)) := TwoSidedIdeal.span (relSet q)

theorem relIdeal_def : relIdeal q = TwoSidedIdeal.span (relSet q) := rfl
end Rel
private theorem relIdeal_le_ker_freeLift (hq : q.IsMultAntisymmetric) :
    ∀ a : FreeAlgebra R (Fin n), a ∈ (relIdeal q).asIdeal →
      FreeAlgebra.lift R (fun i : Fin n ↦ (gen i : QuantumAffineSpace q)) a = 0 := fun _ ha ↦
  (TwoSidedIdeal.mem_ker _).mp <| (TwoSidedIdeal.span_le.mpr <| by
    rintro _ ⟨i, j, rfl⟩; rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    change FreeAlgebra.lift R (fun k : Fin n ↦ (gen k : QuantumAffineSpace q)) _ = 0
    simp [gen_mul_gen hq i j]) (TwoSidedIdeal.mem_asIdeal.mp ha)

private theorem quotient_mk_iota_comm (i j : Fin n) (_ : i < j) :
    Ideal.Quotient.mk (relIdeal q).asIdeal (FreeAlgebra.ι R j) *
        Ideal.Quotient.mk (relIdeal q).asIdeal (FreeAlgebra.ι R i) =
      q i j • (Ideal.Quotient.mk (relIdeal q).asIdeal (FreeAlgebra.ι R i) *
        Ideal.Quotient.mk (relIdeal q).asIdeal (FreeAlgebra.ι R j)) := sub_eq_zero.mp <| by
  have hmk : Ideal.Quotient.mkₐ R (relIdeal q).asIdeal (FreeAlgebra.ι R j * FreeAlgebra.ι R i -
      q i j • (FreeAlgebra.ι R i * FreeAlgebra.ι R j)) = 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
    exact TwoSidedIdeal.subset_span ⟨i, j, rfl⟩
  simpa [map_sub, map_mul, map_smul] using hmk

private theorem freeLift_quotient_mk_iota (hq : q.IsMultAntisymmetric) (i : Fin n) :
    Ideal.Quotient.liftₐ (relIdeal q).asIdeal
      (FreeAlgebra.lift R (fun k : Fin n ↦ (gen k : QuantumAffineSpace q)))
      (relIdeal_le_ker_freeLift hq)
      (Ideal.Quotient.mk (relIdeal q).asIdeal (FreeAlgebra.ι R i)) = gen i := by
  simpa [Ideal.Quotient.mkₐ_eq_mk] using AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp _
    (FreeAlgebra.lift R (fun k : Fin n ↦ (gen k : QuantumAffineSpace q)))
    (relIdeal_le_ker_freeLift hq)) (FreeAlgebra.ι R i)

/-- Free-algebra quotient presentation: for multiplicatively antisymmetric `q` over a commutative
ring `R`, `FreeAlgebra R (Fin n) ⧸ (relIdeal q).asIdeal ≃ₐ[R] QuantumAffineSpace q`. -/
noncomputable def presentedAlgEquiv (hq : q.IsMultAntisymmetric) :
    (FreeAlgebra R (Fin n) ⧸ (relIdeal q).asIdeal) ≃ₐ[R] QuantumAffineSpace q :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (relIdeal q).asIdeal
      (FreeAlgebra.lift R (fun i : Fin n ↦ (gen i : QuantumAffineSpace q)))
      (by exact relIdeal_le_ker_freeLift hq))
    (lift (fun i : Fin n ↦ Ideal.Quotient.mk (relIdeal q).asIdeal (FreeAlgebra.ι R i))
      (by exact quotient_mk_iota_comm))
    (algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, lift_gen]
      exact freeLift_quotient_mk_iota hq i)
    (Ideal.Quotient.algHom_ext R <| FreeAlgebra.hom_ext <| funext fun i ↦ by
      simp only [Function.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply]
      rw [freeLift_quotient_mk_iota hq i, lift_gen])

@[simp, grind =] theorem presentedAlgEquiv_mk_ι (hq : q.IsMultAntisymmetric) (i : Fin n) :
    presentedAlgEquiv hq (Ideal.Quotient.mk (relIdeal q).asIdeal (FreeAlgebra.ι R i)) = gen i :=
  freeLift_quotient_mk_iota hq i

@[simp, grind =] theorem presentedAlgEquiv_symm_gen (hq : q.IsMultAntisymmetric) (i : Fin n) :
    (presentedAlgEquiv hq).symm (gen i) =
      Ideal.Quotient.mk (relIdeal q).asIdeal (FreeAlgebra.ι R i) := by simp [presentedAlgEquiv]

/-- The `2 × 2` skew-symmetric matrix over `ℤ` with `1` on the diagonal and `-1` off it. -/
def intNegOneMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℤ) else -1

theorem intNegOneMatrix_def :
    intNegOneMatrix = Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℤ) else -1 := rfl

@[simp, grind =] theorem intNegOneMatrix_apply (i j : Fin 2) :
    intNegOneMatrix i j = if i = j then (1 : ℤ) else -1 := rfl

/-- `intNegOneMatrix` is multiplicatively antisymmetric. -/
theorem isMultAntisymmetric_intNegOneMatrix : intNegOneMatrix.IsMultAntisymmetric := by
  refine ⟨fun i ↦ by simp, fun i j ↦ ?_⟩; by_cases h : i = j <;> simp [h, eq_comm]

/-- Noncommutative witness on the quantum plane over `ℤ`: `gen 1 * gen 0 ≠ gen 0 * gen 1`. -/
theorem intNegOne_gen_mul_ne :
    (gen (q := intNegOneMatrix) (1 : Fin 2)) * gen 0 ≠ gen 0 * gen 1 := by
  intro h; have hc := congrArg (coeff (Pi.single 0 1 + Pi.single 1 1)) h
  rw [gen_mul_gen_of_lt (show (0 : Fin 2) < 1 by decide), gen_mul_gen_of_le (show (0 : Fin 2) ≤ 1 by
    decide), map_smul, coeff_basis_self, smul_eq_mul, mul_one, intNegOneMatrix_apply] at hc
  norm_num at hc
end Ring
end QuantumAffineSpace
