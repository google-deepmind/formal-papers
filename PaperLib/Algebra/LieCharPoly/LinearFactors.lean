module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Linear Factors, Weight Polynomials, and the Resolution Monoid

This module develops multivariate polynomials splitting into linear factors over an auxiliary
variable `none : Option ι`, weight polynomials indexed by finitely supported multisets of weights
`AddMonoidAlgebra ℕ (ι → R)`, the commutative resolution monoid, and the quadratic irreducibility
obstruction arising from `sl₂`.

1. **Monic linear forms and weight polynomials**: For `[CommSemiring R]` and `[Fintype ι]`,
   `MvPolynomial.monicLinearPoly w` is the monic degree-one homogeneous polynomial
   `X none + ∑ i : ι, C (w i) * X (some i)` in `MvPolynomial (Option ι) R`, and
   `MvPolynomial.weightPoly μ` is `∏ w ∈ μ.coeff.support, monicLinearPoly w ^ μ.coeff w` for
   `μ : AddMonoidAlgebra ℕ (ι → R)`. Pointwise addition in `AddMonoidAlgebra ℕ (ι → R)` maps to
   polynomial multiplication (`weightPoly_add`), and over any integral domain `[CommRing R]`
   `[IsDomain R]`, each `monicLinearPoly w` is prime and `weightPoly` is injective
   (`weightPoly_injective`).
2. **Linear splitting and invariance**: `MvPolynomial.SplitsLinear f` asserts that `f` is a
   multiset product of `totalDegree = 1` polynomials. It is closed under products, unit scaling
   away from `1`, injective scalar extensions, injective variable renamings, and degree-preserving
   algebra automorphisms (including invertible linear coordinate changes). Over an integral domain,
   homogeneous polynomials normalized to `1` at `Option.elim' 1 0` split linearly if and only if
   they lie in the range of `weightPoly` (`splitsLinear_iff_exists_weightPoly`), and no prime or
   irreducible factor of total degree at least `2` can divide `f` or any nonvanishing
   degree-at-most-one specialization `aeval g f`.
3. **Resolution multiplication**: `MvPolynomial.resolutionMul` transports the convolution product
   on `AddMonoidAlgebra ℕ (ι → K)` to `MvPolynomial.weightPolySet ι K`, giving a `CommMonoid`
   structure on `weightPolySet ι K` with identity `X none` and a multiplicative isomorphism
   `MvPolynomial.weightPolyMulEquiv : AddMonoidAlgebra ℕ (ι → K) ≃* weightPolySet ι K`.
4. **The `sl₂` quadratic obstruction**: `MvPolynomial.sl2QuadPoly a` is the homogeneous
   degree-`2` polynomial `X none ^ 2 - C a * (X (some 0) ^ 2 + X (some 1) * X (some 2))`. Over
   any integral domain, for `a ≠ 0` it is irreducible and prime in every characteristic, hence does
   not split linearly and divides no linearly splitting polynomial or nonvanishing linear
   specialization.

## Main declarations

* `MvPolynomial.monicLinearPoly`, `MvPolynomial.monicLinearPoly_def`,
  `MvPolynomial.eval_monicLinearPoly`, `MvPolynomial.monicLinearPoly_ne_zero`,
  `MvPolynomial.isHomogeneous_monicLinearPoly`, `MvPolynomial.totalDegree_monicLinearPoly`,
  `MvPolynomial.monicLinearPoly_injective`, `MvPolynomial.optionEquivLeft_monicLinearPoly`,
  `MvPolynomial.monicLinearPoly_dvd_monicLinearPoly_iff`, `MvPolynomial.prime_monicLinearPoly`,
  `MvPolynomial.irreducible_monicLinearPoly`.
* `MvPolynomial.weightPoly`, `MvPolynomial.weightPoly_def`, `MvPolynomial.weightPoly_zero`,
  `MvPolynomial.weightPoly_one`, `MvPolynomial.weightPoly_single`, `MvPolynomial.weightPoly_add`,
  `MvPolynomial.weightPoly_sum`, `MvPolynomial.weightPoly_eq_prod_monicLinearPoly`,
  `MvPolynomial.eval_weightPoly_optionElim_zero`, `MvPolynomial.isHomogeneous_weightPoly`,
  `MvPolynomial.weightPoly_ne_zero`, `MvPolynomial.totalDegree_weightPoly`,
  `MvPolynomial.monicLinearPoly_dvd_weightPoly_iff`, `MvPolynomial.weightPoly_injective`.
* `MvPolynomial.SplitsLinear`, `MvPolynomial.splitsLinear_def`, `MvPolynomial.splitsLinear_one`,
  `MvPolynomial.SplitsLinear.mul`, `MvPolynomial.splitsLinear_finsetProd`,
  `MvPolynomial.SplitsLinear.C_unit_mul`, `MvPolynomial.SplitsLinear.map`,
  `MvPolynomial.SplitsLinear.rename`, `MvPolynomial.splitsLinear_algEquiv_iff`,
  `MvPolynomial.splitsLinear_linearSubst_iff`, `MvPolynomial.splitsLinear_iff_exists_weightPoly`,
  `MvPolynomial.SplitsLinear.not_dvd_of_prime_of_two_le_totalDegree`,
  `MvPolynomial.SplitsLinear.not_dvd_aeval_of_prime_of_two_le_totalDegree`,
  `MvPolynomial.SplitsLinear.not_dvd_of_irreducible_of_two_le_totalDegree`,
  `MvPolynomial.SplitsLinear.not_dvd_aeval_of_irreducible_of_two_le_totalDegree`.
* `MvPolynomial.weightPolySet`, `MvPolynomial.resolutionMul`,
  `MvPolynomial.resolutionMul_weightPoly`, `MvPolynomial.resolutionMul_eq_prod_of_weightPoly`,
  `MvPolynomial.resolutionMul_assoc`, `MvPolynomial.resolutionMul_comm`,
  `MvPolynomial.resolutionMul_X_none`, `MvPolynomial.X_none_resolutionMul`,
  `MvPolynomial.instCommMonoidWeightPolySet`, `MvPolynomial.weightPolyMulEquiv`.
* `MvPolynomial.sl2QuadPoly`, `MvPolynomial.totalDegree_sl2QuadPoly`,
  `MvPolynomial.irreducible_sl2QuadPoly`, `MvPolynomial.prime_sl2QuadPoly`,
  `MvPolynomial.not_splitsLinear_sl2QuadPoly`, `MvPolynomial.not_sl2QuadPoly_dvd_of_splitsLinear`,
  `MvPolynomial.not_sl2QuadPoly_dvd_aeval_of_splitsLinear`.

## References

* Amin Geng, Shoumin Liu, Xumin Wang, *Characteristic polynomials and finitely dimensional
  representations of simple Lie Algebras*, arXiv:2211.00979 (2022) (source licensed under CC0
  1.0).
-/

public section

namespace MvPolynomial

/-! ### 1. Monic linear forms and weight polynomials -/

section LinearFormCommSemiring

variable {ι R : Type*} [CommSemiring R] [Fintype ι]

/-- The monic degree-one homogeneous linear polynomial
`X none + ∑ i : ι, C (w i) * X (some i)` in `MvPolynomial (Option ι) R`. -/
noncomputable def monicLinearPoly (w : ι → R) : MvPolynomial (Option ι) R :=
  X none + ∑ i : ι, C (w i) * X (some i)

/-- Definitional unfolding of `MvPolynomial.monicLinearPoly`. -/
theorem monicLinearPoly_def (w : ι → R) :
    monicLinearPoly w = X none + ∑ i : ι, C (w i) * X (some i) := by
  rfl

@[simp, grind =]
theorem eval_monicLinearPoly (z : Option ι → R) (w : ι → R) :
    eval z (monicLinearPoly w) = z none + ∑ i : ι, w i * z (some i) := by
  simp [monicLinearPoly_def, eval_X, eval_C]

/-- Evaluating `monicLinearPoly w` at `(z₀, v)` yields `z₀ + ∑ i, w i * v i`. -/
theorem eval_optionElim'_monicLinearPoly (z₀ : R) (v w : ι → R) :
    eval (Option.elim' z₀ v) (monicLinearPoly w) = z₀ + ∑ i : ι, w i * v i := by
  simp

/-- Evaluating `monicLinearPoly w` at `(z₀, 0)` yields `z₀`. -/
theorem eval_optionElim'_zero_monicLinearPoly (z₀ : R) (w : ι → R) :
    eval (Option.elim' z₀ 0) (monicLinearPoly w) = z₀ := by
  simp

@[simp]
theorem coeff_single_none_monicLinearPoly (w : ι → R) :
    (monicLinearPoly w).coeff (Finsupp.single none 1) = 1 := by
  classical
  rw [monicLinearPoly_def, AddMonoidAlgebra.coeff_add, add_apply, coeff_X, coeff_sum]
  have hnone : ∀ x : ι, Finsupp.single none (1 : ℕ) ≠ Finsupp.single (some x) 1 := by
    intro x h
    have h' := DFunLike.congr_fun h none
    simp at h'
  simp [coeff_C_mul, coeff_X, hnone]

@[simp]
theorem coeff_single_some_monicLinearPoly (w : ι → R) (i : ι) :
    (monicLinearPoly w).coeff (Finsupp.single (some i) 1) = w i := by
  classical
  rw [monicLinearPoly_def, AddMonoidAlgebra.coeff_add, add_apply, coeff_X, coeff_sum]
  have hnone : Finsupp.single (some i) (1 : ℕ) ≠ Finsupp.single none 1 := by
    intro h
    have h' := DFunLike.congr_fun h none
    simp at h'
  rw [ite_eq_right hnone, zero_add]
  simp only [coeff_C_mul, coeff_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : Finsupp.single (some i) (1 : ℕ) ≠ Finsupp.single (some j) 1 :=
      fun h ↦ hji (Option.some.inj (Finsupp.single_left_injective one_ne_zero h)).symm
    simp [hne]
  · simp

@[simp]
theorem monicLinearPoly_zero : monicLinearPoly (0 : ι → R) = X none := by
  simp [monicLinearPoly_def]

/-- Over a nontrivial ring, `monicLinearPoly w` is nonzero. -/
theorem monicLinearPoly_ne_zero [Nontrivial R] (w : ι → R) : monicLinearPoly w ≠ 0 := by
  intro h
  have hc := congrArg (fun p : MvPolynomial (Option ι) R ↦ p.coeff (Finsupp.single none 1)) h
  simp at hc

/-- `monicLinearPoly w` is homogeneous of degree `1`. -/
theorem isHomogeneous_monicLinearPoly (w : ι → R) : (monicLinearPoly w).IsHomogeneous 1 := by
  rw [monicLinearPoly_def]
  exact (isHomogeneous_X R none).add
    (IsHomogeneous.sum Finset.univ _ 1 fun i _ ↦ isHomogeneous_C_mul_X (w i) (some i))

@[simp]
theorem totalDegree_monicLinearPoly [Nontrivial R] (w : ι → R) :
    (monicLinearPoly w).totalDegree = 1 :=
  (isHomogeneous_monicLinearPoly w).totalDegree (monicLinearPoly_ne_zero w)

/-- `monicLinearPoly` is injective in the weight `w : ι → R`. -/
theorem monicLinearPoly_injective : Function.Injective (monicLinearPoly (ι := ι) (R := R)) := by
  intro w₁ w₂ h
  ext i
  have hc :=
    congrArg (fun p : MvPolynomial (Option ι) R ↦ p.coeff (Finsupp.single (some i) 1)) h
  simpa using hc

/-- Under `optionEquivLeft`, `monicLinearPoly w` becomes `X + C (∑ i, C (w i) * X i)`. -/
theorem optionEquivLeft_monicLinearPoly (w : ι → R) :
    optionEquivLeft R ι (monicLinearPoly w) =
      Polynomial.X + Polynomial.C (∑ i : ι, C (w i) * X i) := by
  simp [monicLinearPoly_def]

/-- Mapping coefficients along a ring homomorphism commutes with `monicLinearPoly`. -/
theorem map_monicLinearPoly {S : Type*} [CommSemiring S] (φ : R →+* S) (w : ι → R) :
    MvPolynomial.map φ (monicLinearPoly w) = monicLinearPoly (φ ∘ w) := by
  simp [monicLinearPoly_def, map_sum]

/-- Applying a linear substitution to the `some` variables pulls `monicLinearPoly w` back to
`monicLinearPoly (Matrix.vecMul w M)`. -/
theorem aeval_matrix_monicLinearPoly (M : Matrix ι ι R) (w : ι → R) :
    aeval (Option.elim' (X none) fun i ↦ ∑ j : ι, C (M i j) * X (some j))
        (monicLinearPoly w) =
      monicLinearPoly (Matrix.vecMul w M) := by
  let g : Option ι → MvPolynomial (Option ι) R :=
    Option.elim' (X none) fun i ↦ ∑ j : ι, C (M i j) * X (some j)
  have hstep : ∀ i : ι, aeval g (C (w i) * X (some i)) =
      ∑ j : ι, C (w i * M i j) * X (some j) := by
    intro i
    rw [map_mul, algHom_C, algebraMap_eq, aeval_X]
    change C (w i) * (∑ j : ι, C (M i j) * X (some j)) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ← C_mul]
  calc
    aeval g (monicLinearPoly w) = X none + ∑ i : ι, aeval g (C (w i) * X (some i)) := by
      rw [monicLinearPoly_def, map_add, aeval_X, map_sum]
      rfl
    _ = X none + ∑ i : ι, ∑ j : ι, C (w i * M i j) * X (some j) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hstep i]
    _ = X none + ∑ j : ι, ∑ i : ι, C (w i * M i j) * X (some j) := by
      rw [Finset.sum_comm]
    _ = monicLinearPoly (Matrix.vecMul w M) := by
      rw [monicLinearPoly_def]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, ← map_sum C]
      simp [Matrix.vecMul, dotProduct]

/-- The weight polynomial associated to a finitely supported multiset of weights
`μ : AddMonoidAlgebra ℕ (ι → R)`, defined as the product `∏ w ∈ μ.coeff.support,
monicLinearPoly w ^ μ.coeff w`. -/
noncomputable def weightPoly (μ : AddMonoidAlgebra ℕ (ι → R)) : MvPolynomial (Option ι) R :=
  ∏ w ∈ μ.coeff.support, monicLinearPoly w ^ μ.coeff w

/-- Definitional unfolding of `MvPolynomial.weightPoly`. -/
theorem weightPoly_def (μ : AddMonoidAlgebra ℕ (ι → R)) :
    weightPoly μ = ∏ w ∈ μ.coeff.support, monicLinearPoly w ^ μ.coeff w := by
  rfl

@[simp]
theorem weightPoly_zero : weightPoly (0 : AddMonoidAlgebra ℕ (ι → R)) = 1 := by
  simp [weightPoly_def]

@[simp]
theorem weightPoly_one : weightPoly (1 : AddMonoidAlgebra ℕ (ι → R)) = X none := by
  rw [weightPoly_def, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    Finsupp.support_single _ one_ne_zero, Finset.prod_singleton, Finsupp.single_eq_same, pow_one,
    monicLinearPoly_zero]

@[simp]
theorem weightPoly_single (w : ι → R) (n : ℕ) :
    weightPoly (AddMonoidAlgebra.single w n) = monicLinearPoly w ^ n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [weightPoly_def, AddMonoidAlgebra.coeff_single, Finsupp.support_single _ hn,
      Finset.prod_singleton, Finsupp.single_eq_same]

/-- `weightPoly` converts pointwise addition in `AddMonoidAlgebra ℕ (ι → R)` into polynomial
multiplication. -/
theorem weightPoly_add (μ ν : AddMonoidAlgebra ℕ (ι → R)) :
    weightPoly (μ + ν) = weightPoly μ * weightPoly ν := by
  simpa only [weightPoly_def, AddMonoidAlgebra.coeff_add, Finsupp.prod] using
    Finsupp.prod_add_index' (f := μ.coeff) (g := ν.coeff) (h := fun w n ↦ monicLinearPoly w ^ n)
      (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

/-- `weightPoly` converts finite sums in `AddMonoidAlgebra ℕ (ι → R)` into finite products. -/
theorem weightPoly_sum {κ : Type*} (s : Finset κ) (μ : κ → AddMonoidAlgebra ℕ (ι → R)) :
    weightPoly (∑ k ∈ s, μ k) = ∏ k ∈ s, weightPoly (μ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, weightPoly_add, ih]

/-- A finite product of `monicLinearPoly (f k)` equals `weightPoly` of the corresponding sum of
singleton weights. -/
theorem finset_prod_monicLinearPoly_eq_weightPoly {κ : Type*} (s : Finset κ) (f : κ → ι → R) :
    (∏ k ∈ s, monicLinearPoly (f k)) =
      weightPoly (∑ k ∈ s, AddMonoidAlgebra.single (f k) 1) := by
  rw [weightPoly_sum]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [weightPoly_single, pow_one]

/-- A `Fintype`-indexed product of `monicLinearPoly (f k)` equals `weightPoly` of the sum of
singleton weights. -/
theorem weightPoly_eq_prod_monicLinearPoly {κ : Type*} [Fintype κ] (f : κ → ι → R) :
    (∏ k : κ, monicLinearPoly (f k)) =
      weightPoly (∑ k : κ, AddMonoidAlgebra.single (f k) 1) :=
  finset_prod_monicLinearPoly_eq_weightPoly Finset.univ f

/-- Evaluating `weightPoly μ` at `(z₀, 0)` gives `z₀ ^ (μ.coeff.sum fun _ n ↦ n)`. -/
theorem eval_weightPoly_optionElim_zero (z₀ : R) (μ : AddMonoidAlgebra ℕ (ι → R)) :
    eval (Option.elim' z₀ 0) (weightPoly μ) = z₀ ^ (μ.coeff.sum fun _ n ↦ n) := by
  rw [weightPoly_def, map_prod, Finsupp.sum]
  simp only [map_pow, eval_optionElim'_zero_monicLinearPoly, Finset.prod_pow_eq_pow_sum]

@[simp]
theorem eval_one_optionElim_zero_weightPoly (μ : AddMonoidAlgebra ℕ (ι → R)) :
    eval (Option.elim' (1 : R) 0) (weightPoly μ) = 1 := by
  rw [eval_weightPoly_optionElim_zero, one_pow]

/-- `weightPoly μ` is homogeneous of degree equal to the total multiplicity of `μ`. -/
theorem isHomogeneous_weightPoly (μ : AddMonoidAlgebra ℕ (ι → R)) :
    (weightPoly μ).IsHomogeneous (μ.coeff.sum fun _ n ↦ n) := by
  rw [weightPoly_def, Finsupp.sum]
  exact IsHomogeneous.prod μ.coeff.support _ _ fun w _ ↦ by
    simpa only [one_mul] using (isHomogeneous_monicLinearPoly w).pow (μ.coeff w)

/-- Over a nontrivial semiring without zero divisors, every `weightPoly μ` is nonzero. -/
theorem weightPoly_ne_zero [Nontrivial R] [NoZeroDivisors R]
    (μ : AddMonoidAlgebra ℕ (ι → R)) : weightPoly μ ≠ 0 := by
  rw [weightPoly_def]
  exact Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero _ (monicLinearPoly_ne_zero w)

/-- Over a nontrivial semiring without zero divisors, `(weightPoly μ).totalDegree` equals the
total multiplicity of `μ`. -/
theorem totalDegree_weightPoly [Nontrivial R] [NoZeroDivisors R]
    (μ : AddMonoidAlgebra ℕ (ι → R)) :
    (weightPoly μ).totalDegree = μ.coeff.sum fun _ n ↦ n :=
  (isHomogeneous_weightPoly μ).totalDegree (weightPoly_ne_zero μ)

/-- Mapping coefficients along a ring homomorphism commutes with `weightPoly` up to pushforward of
weight vectors. -/
theorem map_weightPoly {S : Type*} [CommSemiring S] (φ : R →+* S)
    (μ : AddMonoidAlgebra ℕ (ι → R)) :
    MvPolynomial.map φ (weightPoly μ) =
      weightPoly (μ.coeff.sum fun w n ↦ AddMonoidAlgebra.single (φ ∘ w) n) := by
  rw [weightPoly_def, map_prod, Finsupp.sum, weightPoly_sum]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [map_pow, map_monicLinearPoly, weightPoly_single]

/-- Applying a linear substitution to the `some` variables pulls `weightPoly μ` back to the
weight polynomial of the pushed-forward weights `Matrix.vecMul w M`. -/
theorem aeval_matrix_weightPoly (M : Matrix ι ι R) (μ : AddMonoidAlgebra ℕ (ι → R)) :
    aeval (Option.elim' (X none) fun i ↦ ∑ j : ι, C (M i j) * X (some j)) (weightPoly μ) =
      weightPoly (μ.coeff.sum fun w n ↦ AddMonoidAlgebra.single (Matrix.vecMul w M) n) := by
  rw [weightPoly_def, map_prod, Finsupp.sum, weightPoly_sum]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [map_pow, aeval_matrix_monicLinearPoly, weightPoly_single]

end LinearFormCommSemiring

section LinearFormCommRing

variable {ι R : Type*} [CommRing R] [Fintype ι]

/-- Over a commutative ring, `optionEquivLeft` sends `monicLinearPoly w` to
`X - C (-∑ i, C (w i) * X i)`. -/
theorem optionEquivLeft_monicLinearPoly_sub (w : ι → R) :
    optionEquivLeft R ι (monicLinearPoly w) =
      Polynomial.X - Polynomial.C (-∑ i : ι, C (w i) * X i) := by
  rw [optionEquivLeft_monicLinearPoly, Polynomial.C_neg, sub_neg_eq_add]

/-- Two linear forms `monicLinearPoly w₁` and `monicLinearPoly w₂` divide one another if and only
if `w₁ = w₂`. -/
theorem monicLinearPoly_dvd_monicLinearPoly_iff (w₁ w₂ : ι → R) :
    monicLinearPoly w₁ ∣ monicLinearPoly w₂ ↔ w₁ = w₂ := by
  constructor
  · intro hdvd
    have hdvd' :
        optionEquivLeft R ι (monicLinearPoly w₁) ∣ optionEquivLeft R ι (monicLinearPoly w₂) :=
      map_dvd (optionEquivLeft R ι).toRingEquiv hdvd
    rw [optionEquivLeft_monicLinearPoly_sub, optionEquivLeft_monicLinearPoly_sub,
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, neg_sub_neg, sub_eq_zero] at hdvd'
    ext i
    classical
    have hev := congrArg (eval (Pi.single i (1 : R))) hdvd'
    simpa [Pi.single_apply] using hev.symm
  · rintro rfl
    exact dvd_rfl

section IsDomain

variable [IsDomain R]

/-- Over an integral domain, `monicLinearPoly w` is prime in `MvPolynomial (Option ι) R`. -/
theorem prime_monicLinearPoly (w : ι → R) : Prime (monicLinearPoly w) := by
  have hp : Prime (optionEquivLeft R ι (monicLinearPoly w)) := by
    rw [optionEquivLeft_monicLinearPoly_sub]
    exact Polynomial.prime_X_sub_C _
  exact (MulEquiv.prime_iff (optionEquivLeft R ι).toMulEquiv).mp hp

/-- Over an integral domain, `monicLinearPoly w` is irreducible in `MvPolynomial (Option ι) R`. -/
theorem irreducible_monicLinearPoly (w : ι → R) : Irreducible (monicLinearPoly w) :=
  (prime_monicLinearPoly w).irreducible

/-- Over an integral domain, `monicLinearPoly w` divides `weightPoly μ` if and only if `w` lies
in the support of `μ`. -/
theorem monicLinearPoly_dvd_weightPoly_iff (w : ι → R) (μ : AddMonoidAlgebra ℕ (ι → R)) :
    monicLinearPoly w ∣ weightPoly μ ↔ w ∈ μ.coeff.support := by
  rw [weightPoly_def, (prime_monicLinearPoly w).dvd_finsetProd_iff]
  constructor
  · rintro ⟨w', hw', hdvd⟩
    have hn : μ.coeff w' ≠ 0 := Finsupp.mem_support_iff.mp hw'
    rw [(prime_monicLinearPoly w).dvd_pow_iff_dvd hn,
      monicLinearPoly_dvd_monicLinearPoly_iff] at hdvd
    rwa [hdvd]
  · intro hw
    refine ⟨w, hw, ?_⟩
    rw [(prime_monicLinearPoly w).dvd_pow_iff_dvd (Finsupp.mem_support_iff.mp hw)]

/-- Over an integral domain, `weightPoly` is injective on `AddMonoidAlgebra ℕ (ι → R)`. -/
theorem weightPoly_injective : Function.Injective (weightPoly (ι := ι) (R := R)) := by
  have aux : ∀ n : ℕ, ∀ μ₁ μ₂ : AddMonoidAlgebra ℕ (ι → R),
      (μ₁.coeff.sum fun _ k ↦ k) = n → weightPoly μ₁ = weightPoly μ₂ → μ₁ = μ₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro μ₁ μ₂ hn heq
      by_cases h1 : μ₁ = 0
      · subst h1
        rw [weightPoly_zero] at heq
        by_contra h2
        have hsupp : μ₂.coeff.support.Nonempty :=
          Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp (Ne.symm h2))
        obtain ⟨w, hw⟩ := hsupp
        have hdvd : monicLinearPoly w ∣ 1 := by
          rw [heq]
          exact (monicLinearPoly_dvd_weightPoly_iff w μ₂).mpr hw
        exact (prime_monicLinearPoly w).not_dvd_one hdvd
      · have hsupp₁ : μ₁.coeff.support.Nonempty :=
          Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp h1)
        obtain ⟨w, hw₁⟩ := hsupp₁
        have hw₂ : w ∈ μ₂.coeff.support := by
          rw [← monicLinearPoly_dvd_weightPoly_iff, ← heq, monicLinearPoly_dvd_weightPoly_iff]
          exact hw₁
        classical
        let μ₁' : AddMonoidAlgebra ℕ (ι → R) :=
          AddMonoidAlgebra.ofCoeff (μ₁.coeff.update w (μ₁.coeff w - 1))
        let μ₂' : AddMonoidAlgebra ℕ (ι → R) :=
          AddMonoidAlgebra.ofCoeff (μ₂.coeff.update w (μ₂.coeff w - 1))
        have hc₁ : 1 ≤ μ₁.coeff w := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hw₁)
        have hc₂ : 1 ≤ μ₂.coeff w := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hw₂)
        have hdecomp₁ : μ₁ = AddMonoidAlgebra.single w 1 + μ₁' := by
          ext v
          by_cases hv : v = w
          · subst hv
            simp only [μ₁', AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
              FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.coe_update,
              Function.update_self]
            omega
          · simp [μ₁', hv]
        have hdecomp₂ : μ₂ = AddMonoidAlgebra.single w 1 + μ₂' := by
          ext v
          by_cases hv : v = w
          · subst hv
            simp only [μ₂', AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
              FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.coe_update,
              Function.update_self]
            omega
          · simp [μ₂', hv]
        have heq' : weightPoly μ₁' = weightPoly μ₂' := by
          apply mul_left_cancel₀ (monicLinearPoly_ne_zero w)
          calc
            monicLinearPoly w * weightPoly μ₁' =
                weightPoly (AddMonoidAlgebra.single w 1 + μ₁') := by
              rw [weightPoly_add, weightPoly_single, pow_one]
            _ = weightPoly μ₁ := by rw [← hdecomp₁]
            _ = weightPoly μ₂ := heq
            _ = weightPoly (AddMonoidAlgebra.single w 1 + μ₂') := by rw [← hdecomp₂]
            _ = monicLinearPoly w * weightPoly μ₂' := by
              rw [weightPoly_add, weightPoly_single, pow_one]
        have hsum_lt : (μ₁'.coeff.sum fun _ k ↦ k) < n := by
          have hsum_add : (μ₁.coeff.sum fun _ k ↦ k) =
              1 + (μ₁'.coeff.sum fun _ k ↦ k) := by
            conv_lhs => rw [hdecomp₁]
            rw [AddMonoidAlgebra.coeff_add,
              Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
          omega
        have h' : μ₁' = μ₂' := ih _ hsum_lt μ₁' μ₂' rfl heq'
        rw [hdecomp₁, hdecomp₂, h']
  intro μ₁ μ₂ heq
  exact aux _ μ₁ μ₂ rfl heq

end IsDomain

end LinearFormCommRing

/-! ### 2. Linear splitting and invariance -/

section SplitsLinear

variable {σ τ K F : Type*} [CommRing K]

/-- A multivariate polynomial `f : MvPolynomial σ K` splits linearly if it is a multiset product
of polynomials of total degree `1`. -/
def SplitsLinear (f : MvPolynomial σ K) : Prop :=
  ∃ s : Multiset (MvPolynomial σ K), (∀ p ∈ s, p.totalDegree = 1) ∧ f = s.prod

/-- Unfolding characterization of `MvPolynomial.SplitsLinear`. -/
theorem splitsLinear_def (f : MvPolynomial σ K) :
    SplitsLinear f ↔ ∃ s : Multiset (MvPolynomial σ K), (∀ p ∈ s, p.totalDegree = 1) ∧ f = s.prod :=
  by rfl

/-- `1` splits linearly (as the empty product). -/
@[simp]
theorem splitsLinear_one : SplitsLinear (1 : MvPolynomial σ K) :=
  ⟨0, by simp, rfl⟩

/-- Any polynomial of total degree `1` splits linearly. -/
theorem splitsLinear_of_totalDegree_eq_one {p : MvPolynomial σ K} (hp : p.totalDegree = 1) :
    SplitsLinear p :=
  ⟨{p}, by simpa using hp, by simp⟩

/-- A product of linearly splitting polynomials splits linearly. -/
theorem SplitsLinear.mul {f g : MvPolynomial σ K} (hf : SplitsLinear f) (hg : SplitsLinear g) :
    SplitsLinear (f * g) := by
  obtain ⟨s, hs, rfl⟩ := hf
  obtain ⟨t, ht, rfl⟩ := hg
  refine ⟨s + t, fun p hp ↦ ?_, by simp⟩
  rcases Multiset.mem_add.mp hp with hp | hp
  · exact hs p hp
  · exact ht p hp

/-- Any finite product of linearly splitting polynomials splits linearly. -/
theorem splitsLinear_finsetProd {κ : Type*} (t : Finset κ) (f : κ → MvPolynomial σ K)
    (hf : ∀ k ∈ t, SplitsLinear (f k)) : SplitsLinear (∏ k ∈ t, f k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Any power of a linearly splitting polynomial splits linearly. -/
theorem SplitsLinear.pow {f : MvPolynomial σ K} (hf : SplitsLinear f) (n : ℕ) :
    SplitsLinear (f ^ n) := by
  simpa using splitsLinear_finsetProd (Finset.range n) (fun _ ↦ f) (fun _ _ ↦ hf)

private theorem totalDegree_C_unit_mul {p : MvPolynomial σ K} (u : Kˣ) :
    (C (u : K) * p).totalDegree = p.totalDegree := by
  have hsupp : (C (u : K) * p).support = p.support := by
    ext d
    simp only [mem_support_iff, coeff_C_mul]
    refine ⟨fun h hd ↦ h (by simp [hd]), fun h hc ↦ h ?_⟩
    calc
      p.coeff d = ((u⁻¹ : Kˣ) : K) * ((u : K) * p.coeff d) := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = 0 := by rw [hc, mul_zero]
  simp [totalDegree, hsupp]

/-- Scaling a linearly splitting polynomial different from `1` by a unit scalar preserves linear
splitting. -/
theorem SplitsLinear.C_unit_mul {f : MvPolynomial σ K} (hf : SplitsLinear f) (hf1 : f ≠ 1)
    (u : Kˣ) : SplitsLinear (C (u : K) * f) := by
  obtain ⟨s, hs, rfl⟩ := hf
  induction s using Multiset.induction_on with
  | empty => exact False.elim (hf1 rfl)
  | cons p t _ =>
    refine ⟨(C (u : K) * p) ::ₘ t, fun q hq ↦ ?_, by simp [mul_assoc]⟩
    rcases Multiset.mem_cons.mp hq with rfl | hqt
    · rw [totalDegree_C_unit_mul, hs p (Multiset.mem_cons_self p t)]
    · exact hs q (Multiset.mem_cons_of_mem hqt)

/-- Scaling a linearly splitting polynomial of positive total degree by a unit scalar preserves
linear splitting. -/
theorem SplitsLinear.C_unit_mul_of_pos_totalDegree {f : MvPolynomial σ K} (hf : SplitsLinear f)
    (hdeg : 0 < f.totalDegree) (u : Kˣ) : SplitsLinear (C (u : K) * f) :=
  hf.C_unit_mul (by rintro rfl; simp at hdeg) u

@[simp]
theorem splitsLinear_X (i : σ) : SplitsLinear (X i : MvPolynomial σ K) := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · rw [Subsingleton.elim (X i) (1 : MvPolynomial σ K)]
    exact splitsLinear_one
  · exact splitsLinear_of_totalDegree_eq_one (by simp)

@[simp]
theorem splitsLinear_monicLinearPoly {ι : Type*} [Fintype ι] (w : ι → K) :
    SplitsLinear (monicLinearPoly w) := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · rw [Subsingleton.elim (monicLinearPoly w) (1 : MvPolynomial (Option ι) K)]
    exact splitsLinear_one
  · exact splitsLinear_of_totalDegree_eq_one (totalDegree_monicLinearPoly w)

@[simp]
theorem splitsLinear_weightPoly {ι : Type*} [Fintype ι] (μ : AddMonoidAlgebra ℕ (ι → K)) :
    SplitsLinear (weightPoly μ) := by
  rw [weightPoly_def]
  exact splitsLinear_finsetProd _ _ fun w _ ↦ (splitsLinear_monicLinearPoly w).pow _

/-- Over an integral domain, a linearly splitting polynomial is nonzero. -/
theorem SplitsLinear.ne_zero [IsDomain K] {f : MvPolynomial σ K} (hf : SplitsLinear f) :
    f ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := hf
  exact Multiset.prod_ne_zero fun h0 ↦ by
    have hdeg := hs 0 h0
    simp at hdeg

/-- An injective ring homomorphism on coefficients preserves `SplitsLinear`. -/
theorem SplitsLinear.map [CommRing F] {φ : K →+* F} (hφ : Function.Injective φ)
    {f : MvPolynomial σ K} (hf : SplitsLinear f) : SplitsLinear (MvPolynomial.map φ f) := by
  obtain ⟨s, hs, rfl⟩ := hf
  refine ⟨s.map (MvPolynomial.map φ), ?_, by rw [map_multiset_prod]⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hq
  have hsupp : (MvPolynomial.map φ p).support = p.support := by
    ext d
    simp [mem_support_iff, coeff_map, map_eq_zero_iff φ hφ]
  have hdeg : (MvPolynomial.map φ p).totalDegree = p.totalDegree := by
    simp [totalDegree, hsupp]
  rw [hdeg, hs p hp]

/-- A ring isomorphism of coefficient rings preserves and reflects `SplitsLinear`. -/
theorem splitsLinear_mapEquiv_iff [CommRing F] (e : K ≃+* F) (f : MvPolynomial σ K) :
    SplitsLinear (MvPolynomial.map (e : K →+* F) f) ↔ SplitsLinear f := by
  constructor
  · intro hf
    have hinv := SplitsLinear.map (φ := (e.symm : F →+* K)) (EquivLike.injective e.symm) hf
    have hcomp : (e.symm : F →+* K).comp (e : K →+* F) = RingHom.id K :=
      RingHom.ext fun x ↦ e.symm_apply_apply x
    rwa [MvPolynomial.map_map, hcomp, MvPolynomial.map_id] at hinv
  · exact SplitsLinear.map (φ := (e : K →+* F)) (EquivLike.injective e)

private theorem totalDegree_rename_of_injective {e : σ → τ} (he : Function.Injective e)
    (p : MvPolynomial σ K) : (rename e p).totalDegree = p.totalDegree := by
  rw [← weightedTotalDegree_one, weightedTotalDegree_rename_of_injective he,
    show (1 : τ → ℕ) ∘ e = (1 : σ → ℕ) from rfl, weightedTotalDegree_one]

/-- An injective renaming of variables preserves `SplitsLinear`. -/
theorem SplitsLinear.rename {e : σ → τ} (he : Function.Injective e) {f : MvPolynomial σ K}
    (hf : SplitsLinear f) : SplitsLinear (MvPolynomial.rename e f) := by
  obtain ⟨s, hs, rfl⟩ := hf
  refine ⟨s.map (MvPolynomial.rename e), ?_, by rw [map_multiset_prod]⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hq
  rw [totalDegree_rename_of_injective he, hs p hp]

/-- A bijection of variables preserves and reflects `SplitsLinear`. -/
theorem splitsLinear_renameEquiv_iff (e : σ ≃ τ) (f : MvPolynomial σ K) :
    SplitsLinear (renameEquiv K e f) ↔ SplitsLinear f := by
  constructor
  · intro hf
    have hinv := hf.rename e.symm.injective
    simpa [renameEquiv_apply, rename_rename] using hinv
  · exact SplitsLinear.rename e.injective

private theorem totalDegree_aeval_le_of_le_one (g : σ → MvPolynomial τ K)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial σ K) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ i ∈ d.support, (g i ^ d i).totalDegree
        ≤ ∑ i ∈ d.support, d i * (g i).totalDegree :=
          Finset.sum_le_sum fun i _ ↦ totalDegree_pow _ _
    _ ≤ ∑ i ∈ d.support, d i * 1 :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hg i)
    _ ≤ p.totalDegree := by
          simpa [Finsupp.sum] using le_totalDegree hd

/-- A `K`-algebra equivalence whose forward and inverse images of every variable have total degree
at most `1` preserves `totalDegree`. -/
theorem totalDegree_algEquiv_eq_of_le_one (Φ : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (hΦ : ∀ i, (Φ (X i)).totalDegree ≤ 1) (hΦ' : ∀ j, (Φ.symm (X j)).totalDegree ≤ 1)
    (p : MvPolynomial σ K) : (Φ p).totalDegree = p.totalDegree := by
  have hΦeq : (Φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) = aeval fun i ↦ Φ (X i) :=
    algHom_ext fun i ↦ by simp
  have hΦ'eq : (Φ.symm : MvPolynomial τ K →ₐ[K] MvPolynomial σ K) =
      aeval fun j ↦ Φ.symm (X j) :=
    algHom_ext fun j ↦ by simp
  have hle₁ : (Φ p).totalDegree ≤ p.totalDegree := by
    change ((Φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) p).totalDegree ≤ p.totalDegree
    rw [hΦeq]
    exact totalDegree_aeval_le_of_le_one _ hΦ p
  have hle₂ : p.totalDegree ≤ (Φ p).totalDegree := by
    calc
      p.totalDegree =
          ((Φ.symm : MvPolynomial τ K →ₐ[K] MvPolynomial σ K) (Φ p)).totalDegree := by simp
      _ ≤ (Φ p).totalDegree := by
        rw [hΦ'eq]
        exact totalDegree_aeval_le_of_le_one _ hΦ' (Φ p)
  exact le_antisymm hle₁ hle₂

private theorem splitsLinear_algEquiv_mp (Φ : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (hΦ : ∀ i, (Φ (X i)).totalDegree ≤ 1) (hΦ' : ∀ j, (Φ.symm (X j)).totalDegree ≤ 1)
    {g : MvPolynomial σ K} (hg : SplitsLinear g) : SplitsLinear (Φ g) := by
  obtain ⟨s, hs, rfl⟩ := hg
  refine ⟨s.map Φ, fun q hq ↦ ?_, by rw [map_multiset_prod]⟩
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hq
  rw [totalDegree_algEquiv_eq_of_le_one Φ hΦ hΦ' p, hs p hp]

/-- A `K`-algebra equivalence whose forward and inverse images of variables have total degree at
most `1` preserves and reflects `SplitsLinear`. -/
theorem splitsLinear_algEquiv_iff (Φ : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (hΦ : ∀ i, (Φ (X i)).totalDegree ≤ 1) (hΦ' : ∀ j, (Φ.symm (X j)).totalDegree ≤ 1)
    (f : MvPolynomial σ K) : SplitsLinear (Φ f) ↔ SplitsLinear f := by
  refine ⟨fun h ↦ ?_, splitsLinear_algEquiv_mp Φ hΦ hΦ'⟩
  simpa using splitsLinear_algEquiv_mp Φ.symm hΦ' hΦ h

/-- Invertible linear coordinate changes on finitely many variables preserve and reflect
`SplitsLinear`. -/
theorem splitsLinear_linearSubst_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι K} (hMN : M * N = 1) (hNM : N * M = 1) (f : MvPolynomial ι K) :
    SplitsLinear (aeval (fun i ↦ ∑ j : ι, C (M i j) * X j) f) ↔ SplitsLinear f := by
  let fwd : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
    aeval fun i ↦ ∑ j : ι, C (M i j) * X j
  let bwd : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
    aeval fun i ↦ ∑ j : ι, C (N i j) * X j
  have hcomp_aux : ∀ (A B : Matrix ι ι K) (_ : A * B = 1) (i : ι),
      aeval (fun j ↦ ∑ k : ι, C (B j k) * X k) (∑ j : ι, C (A i j) * X j) = X i := by
    intro A B hAB i
    let gB : ι → MvPolynomial ι K := fun j ↦ ∑ k : ι, C (B j k) * X k
    have hterm : ∀ j : ι, aeval gB (C (A i j) * X j) = ∑ k : ι, C (A i j * B j k) * X k := by
      intro j
      rw [map_mul, algHom_C, algebraMap_eq, aeval_X]
      change C (A i j) * (∑ k : ι, C (B j k) * X k) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, ← C_mul]
    have hsum : ∀ k : ι, (∑ j : ι, C (A i j * B j k)) * X k =
        if i = k then X i else 0 := by
      intro k
      have hij : ∑ j : ι, A i j * B j k = (A * B) i k := by simp [Matrix.mul_apply]
      rw [← map_sum C, hij, hAB]
      by_cases hik : i = k
      · subst hik
        simp
      · simp [hik]
    calc
      aeval gB (∑ j : ι, C (A i j) * X j) = ∑ j : ι, aeval gB (C (A i j) * X j) := map_sum _ _ _
      _ = ∑ j : ι, ∑ k : ι, C (A i j * B j k) * X k := Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = ∑ k : ι, ∑ j : ι, C (A i j * B j k) * X k := Finset.sum_comm
      _ = ∑ k : ι, (∑ j : ι, C (A i j * B j k)) * X k :=
        Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ k : ι, (if i = k then X i else 0) := Finset.sum_congr rfl fun k _ ↦ hsum k
      _ = X i := by simp
  let Φ : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
    AlgEquiv.ofAlgHom fwd bwd
      (algHom_ext fun i ↦ by simpa [fwd, bwd] using hcomp_aux N M hNM i)
      (algHom_ext fun i ↦ by simpa [fwd, bwd] using hcomp_aux M N hMN i)
  have hdeg : ∀ (A : Matrix ι ι K) (i : ι),
      (∑ j : ι, C (A i j) * X j : MvPolynomial ι K).totalDegree ≤ 1 := by
    intro A i
    refine totalDegree_finsetSum_le fun j _ ↦ ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_monomial_le (Finsupp.single j 1) 1).trans (by simp)
  exact splitsLinear_algEquiv_iff Φ
    (fun i ↦ by simpa [Φ, fwd] using hdeg M i)
    (fun i ↦ by simpa [Φ, bwd] using hdeg N i) f

private theorem isHomogeneous_of_mem_multiset_prod {R : Type*} [CommSemiring R]
    [NoZeroDivisors R] {s : Multiset (MvPolynomial σ R)} {d : ℕ}
    (hs : s.prod.IsHomogeneous d) (hs0 : s.prod ≠ 0) {p : MvPolynomial σ R} (hp : p ∈ s) :
    p.IsHomogeneous p.totalDegree := by
  induction s using Multiset.induction_on generalizing d with
  | empty => exact False.elim (Multiset.notMem_zero p hp)
  | cons a t ih =>
    rw [Multiset.prod_cons] at hs hs0
    rcases Multiset.mem_cons.mp hp with rfl | hpt
    · exact hs.of_mul_left (right_ne_zero_of_mul hs0)
    · exact ih (hs.of_mul_right (left_ne_zero_of_mul hs0)) (right_ne_zero_of_mul hs0) hpt

section IsDomain

variable [IsDomain K]

/-- Over an integral domain, a homogeneous polynomial normalized to `1` at `Option.elim' 1 0`
splits linearly if and only if it is `weightPoly μ` for some `μ : AddMonoidAlgebra ℕ (ι → K)`. -/
theorem splitsLinear_iff_exists_weightPoly {ι : Type*} [Fintype ι]
    {f : MvPolynomial (Option ι) K} {d : ℕ} (hf_hom : f.IsHomogeneous d)
    (hf_eval : eval (Option.elim' (1 : K) 0) f = 1) :
    SplitsLinear f ↔ ∃ μ : AddMonoidAlgebra ℕ (ι → K), f = weightPoly μ := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    let e₀ : Option ι → K := Option.elim' (1 : K) 0
    have hs0 : s.prod ≠ 0 := by
      intro h
      rw [h, map_zero] at hf_eval
      exact zero_ne_one hf_eval
    have hunit : ∀ p ∈ s, IsUnit (eval e₀ p) := by
      intro p hp
      have hdvd : eval e₀ p ∣ 1 := by
        rw [← hf_eval, map_multiset_prod]
        exact Multiset.dvd_prod (Multiset.mem_map.mpr ⟨p, hp, rfl⟩)
      exact isUnit_of_dvd_one hdvd
    classical
    let invEval : MvPolynomial (Option ι) K → K := fun p ↦
      if h : IsUnit (eval e₀ p) then ((h.unit⁻¹ : Kˣ) : K) else 0
    let wOf : MvPolynomial (Option ι) K → ι → K := fun p i ↦
      invEval p * p.coeff (Finsupp.single (some i) 1)
    have hfactor : ∀ p ∈ s, p = C (eval e₀ p) * monicLinearPoly (wOf p) := by
      intro p hp
      have hhom : p.IsHomogeneous 1 := by
        simpa [hs p hp] using isHomogeneous_of_mem_multiset_prod hf_hom hs0 hp
      have hp_eq : p = p.coeff (Finsupp.single none 1) • X none +
          ∑ i : ι, p.coeff (Finsupp.single (some i) 1) • X (some i) := by
        calc
          p = homogeneousComponent 1 p := (homogeneousComponent_eq_self hhom).symm
          _ = ∑ o : Option ι, p.coeff (Finsupp.single o 1) • X o :=
            homogeneousComponent_one_eq_sum p
          _ = p.coeff (Finsupp.single none 1) • X none +
              ∑ i : ι, p.coeff (Finsupp.single (some i) 1) • X (some i) :=
            Fintype.sum_option _
      have hev_p : eval e₀ p = p.coeff (Finsupp.single none 1) := by
        conv_lhs => rw [hp_eq]
        simp [e₀]
      have hu := hunit p hp
      have hmul_inv : eval e₀ p * invEval p = 1 := by
        simp only [invEval]
        split_ifs
        exact hu.mul_val_inv
      calc
        p = C (eval e₀ p) * X none +
            ∑ i : ι, C (p.coeff (Finsupp.single (some i) 1)) * X (some i) := by
          conv_lhs => rw [hp_eq, ← hev_p]
          simp [Algebra.smul_def, algebraMap_eq]
        _ = C (eval e₀ p) * X none +
            ∑ i : ι, C (eval e₀ p) * (C (wOf p i) * X (some i)) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc, ← map_mul]
          congr 2
          calc
            p.coeff (Finsupp.single (some i) 1) =
                1 * p.coeff (Finsupp.single (some i) 1) := (one_mul _).symm
            _ = (eval e₀ p * invEval p) * p.coeff (Finsupp.single (some i) 1) := by
              rw [hmul_inv]
            _ = eval e₀ p * wOf p i := by simp [wOf, mul_assoc]
        _ = C (eval e₀ p) * monicLinearPoly (wOf p) := by
          rw [monicLinearPoly_def, mul_add, Finset.mul_sum]
    refine ⟨(s.map fun p ↦ AddMonoidAlgebra.single (wOf p) 1).sum, ?_⟩
    have hprod_eq : s.prod =
        (s.map fun p ↦ C (eval e₀ p) * monicLinearPoly (wOf p)).prod := by
      congr 1
      calc
        s = s.map id := (Multiset.map_id s).symm
        _ = s.map fun p ↦ C (eval e₀ p) * monicLinearPoly (wOf p) :=
          Multiset.map_congr rfl fun p hp ↦ by
            change p = _
            exact hfactor p (by simpa using hp)
    have hweight_map : ∀ t : Multiset (MvPolynomial (Option ι) K),
        (t.map fun p ↦ monicLinearPoly (wOf p)).prod =
          weightPoly (t.map fun p ↦ AddMonoidAlgebra.single (wOf p) 1).sum := by
      intro t
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
          weightPoly_add, weightPoly_single, pow_one, ih]
    rw [hprod_eq, Multiset.prod_map_mul, hweight_map]
    have hC_prod :
        (s.map fun p ↦ (C (eval e₀ p) : MvPolynomial (Option ι) K)).prod = 1 := by
      have hC_eq :
          (s.map fun p ↦ (C (eval e₀ p) : MvPolynomial (Option ι) K)).prod =
            C (eval e₀ s.prod) := by
        rw [map_multiset_prod, map_multiset_prod, Multiset.map_map]
        rfl
      rw [hC_eq, hf_eval, map_one]
    rw [hC_prod, one_mul]
  · rintro ⟨μ, rfl⟩
    exact splitsLinear_weightPoly μ

/-- Unique-weight version of `splitsLinear_iff_exists_weightPoly` over an integral domain. -/
theorem existsUnique_weightPoly_of_splitsLinear {ι : Type*} [Fintype ι]
    {f : MvPolynomial (Option ι) K} {d : ℕ} (hf_hom : f.IsHomogeneous d)
    (hf_eval : eval (Option.elim' (1 : K) 0) f = 1) (hf_split : SplitsLinear f) :
    ∃! μ : AddMonoidAlgebra ℕ (ι → K), f = weightPoly μ := by
  obtain ⟨μ, hμ⟩ := (splitsLinear_iff_exists_weightPoly hf_hom hf_eval).mp hf_split
  exact ⟨μ, hμ, fun ν hν ↦ weightPoly_injective (hμ.symm.trans hν).symm⟩

/-- Over an integral domain, any prime divisor of a linearly splitting polynomial has total degree
at most `1`. -/
theorem SplitsLinear.totalDegree_le_one_of_prime_dvd {f q : MvPolynomial σ K}
    (hf : SplitsLinear f) (hq : Prime q) (hdvd : q ∣ f) : q.totalDegree ≤ 1 := by
  obtain ⟨s, hs, rfl⟩ := hf
  obtain ⟨p, hp, hqp⟩ := hq.exists_mem_multiset_dvd hdvd
  have hp0 : p ≠ 0 := by
    intro h0
    have hdeg := hs p hp
    simp [h0] at hdeg
  exact (totalDegree_le_of_dvd_of_isDomain hqp hp0).trans (hs p hp).le

/-- Prime obstruction: over an integral domain, no prime polynomial of total degree at least `2`
can divide a linearly splitting polynomial. -/
theorem SplitsLinear.not_dvd_of_prime_of_two_le_totalDegree {f q : MvPolynomial σ K}
    (hf : SplitsLinear f) (hq : Prime q) (hdeg : 2 ≤ q.totalDegree) : ¬ (q ∣ f) := by
  intro hdvd
  have hle := hf.totalDegree_le_one_of_prime_dvd hq hdvd
  omega

/-- Over an integral domain, any prime divisor of a nonzero degree-at-most-one specialization of a
linearly splitting polynomial has total degree at most `1`. -/
theorem SplitsLinear.totalDegree_le_one_of_prime_dvd_aeval {f : MvPolynomial σ K}
    (hf : SplitsLinear f) (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (hne : aeval g f ≠ 0) {q : MvPolynomial τ K} (hq : Prime q) (hdvd : q ∣ aeval g f) :
    q.totalDegree ≤ 1 := by
  obtain ⟨s, hs, rfl⟩ := hf
  rw [map_multiset_prod] at hne hdvd
  obtain ⟨r, hr, hqr⟩ := hq.exists_mem_multiset_dvd hdvd
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hr
  have hgp0 : aeval g p ≠ 0 := by
    intro h0
    apply hne
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨p, hp, h0⟩)
  exact (totalDegree_le_of_dvd_of_isDomain hqr hgp0).trans
    ((totalDegree_aeval_le_of_le_one g hg p).trans (hs p hp).le)

/-- Prime specialization obstruction: over an integral domain, no prime polynomial of total degree
at least `2` can divide a nonzero degree-at-most-one specialization `aeval g f` of a linearly
splitting polynomial `f`. -/
theorem SplitsLinear.not_dvd_aeval_of_prime_of_two_le_totalDegree {f : MvPolynomial σ K}
    (hf : SplitsLinear f) (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (hne : aeval g f ≠ 0) {q : MvPolynomial τ K} (hq : Prime q) (hdeg : 2 ≤ q.totalDegree) :
    ¬ (q ∣ aeval g f) := by
  intro hdvd
  have hle := hf.totalDegree_le_one_of_prime_dvd_aeval g hg hne hq hdvd
  omega

section UFD

variable [UniqueFactorizationMonoid K]

/-- Over a unique factorization domain, any irreducible divisor of a linearly splitting polynomial
has total degree at most `1`. -/
theorem SplitsLinear.totalDegree_le_one_of_irreducible_dvd {f q : MvPolynomial σ K}
    (hf : SplitsLinear f) (hq : Irreducible q) (hdvd : q ∣ f) : q.totalDegree ≤ 1 :=
  hf.totalDegree_le_one_of_prime_dvd hq.prime hdvd

/-- Irreducible obstruction: over a unique factorization domain, no irreducible polynomial of total
degree at least `2` can divide a linearly splitting polynomial. -/
theorem SplitsLinear.not_dvd_of_irreducible_of_two_le_totalDegree {f q : MvPolynomial σ K}
    (hf : SplitsLinear f) (hq : Irreducible q) (hdeg : 2 ≤ q.totalDegree) : ¬ (q ∣ f) :=
  hf.not_dvd_of_prime_of_two_le_totalDegree hq.prime hdeg

/-- Over a unique factorization domain, any irreducible divisor of a nonzero degree-at-most-one
specialization of a linearly splitting polynomial has total degree at most `1`. -/
theorem SplitsLinear.totalDegree_le_one_of_irreducible_dvd_aeval {f : MvPolynomial σ K}
    (hf : SplitsLinear f) (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (hne : aeval g f ≠ 0) {q : MvPolynomial τ K} (hq : Irreducible q) (hdvd : q ∣ aeval g f) :
    q.totalDegree ≤ 1 :=
  hf.totalDegree_le_one_of_prime_dvd_aeval g hg hne hq.prime hdvd

/-- Irreducible specialization obstruction: over a unique factorization domain, no irreducible
polynomial of total degree at least `2` can divide a nonzero degree-at-most-one specialization
`aeval g f` of a linearly splitting polynomial `f`. -/
theorem SplitsLinear.not_dvd_aeval_of_irreducible_of_two_le_totalDegree {f : MvPolynomial σ K}
    (hf : SplitsLinear f) (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (hne : aeval g f ≠ 0) {q : MvPolynomial τ K} (hq : Irreducible q) (hdeg : 2 ≤ q.totalDegree) :
    ¬ (q ∣ aeval g f) :=
  hf.not_dvd_aeval_of_prime_of_two_le_totalDegree g hg hne hq.prime hdeg

end UFD

end IsDomain

end SplitsLinear

/-! ### 3. Resolution product and commutative monoid structure -/

section WeightPolySet

/-- The set of weight polynomials in `MvPolynomial (Option ι) K`. -/
noncomputable def weightPolySet (ι K : Type*) [CommRing K] [Fintype ι] :
    Set (MvPolynomial (Option ι) K) :=
  Set.range (weightPoly (ι := ι) (R := K))

variable {ι K : Type*} [CommRing K] [Fintype ι]

/-- Membership characterization for `MvPolynomial.weightPolySet`. -/
theorem mem_weightPolySet {p : MvPolynomial (Option ι) K} :
    p ∈ weightPolySet ι K ↔ ∃ μ : AddMonoidAlgebra ℕ (ι → K), weightPoly μ = p := by
  rfl

@[simp]
theorem weightPoly_mem_weightPolySet (μ : AddMonoidAlgebra ℕ (ι → K)) :
    weightPoly μ ∈ weightPolySet ι K :=
  ⟨μ, rfl⟩

@[simp]
theorem one_mem_weightPolySet : (1 : MvPolynomial (Option ι) K) ∈ weightPolySet ι K :=
  ⟨0, weightPoly_zero⟩

@[simp]
theorem X_none_mem_weightPolySet : (X none : MvPolynomial (Option ι) K) ∈ weightPolySet ι K :=
  ⟨1, weightPoly_one⟩

@[simp]
theorem monicLinearPoly_mem_weightPolySet (w : ι → K) :
    monicLinearPoly w ∈ weightPolySet ι K :=
  ⟨AddMonoidAlgebra.single w 1, by simp⟩

/-- `weightPolySet` is closed under polynomial multiplication. -/
theorem mul_mem_weightPolySet {p q : MvPolynomial (Option ι) K}
    (hp : p ∈ weightPolySet ι K) (hq : q ∈ weightPolySet ι K) :
    p * q ∈ weightPolySet ι K := by
  obtain ⟨μ, rfl⟩ := hp
  obtain ⟨ν, rfl⟩ := hq
  exact ⟨μ + ν, weightPoly_add μ ν⟩

/-- The resolution product on `MvPolynomial (Option ι) K`, transporting convolution multiplication
in `AddMonoidAlgebra ℕ (ι → K)` across `weightPoly`, and returning `0` off `weightPolySet ι K`. -/
noncomputable def resolutionMul (p q : MvPolynomial (Option ι) K) :
    MvPolynomial (Option ι) K :=
  let _ := Classical.propDecidable (p ∈ weightPolySet ι K ∧ q ∈ weightPolySet ι K)
  if h : p ∈ weightPolySet ι K ∧ q ∈ weightPolySet ι K then
    weightPoly (Exists.choose (mem_weightPolySet.mp h.1) *
      Exists.choose (mem_weightPolySet.mp h.2))
  else 0

/-- Definitional unfolding of `MvPolynomial.resolutionMul`. -/
theorem resolutionMul_def (p q : MvPolynomial (Option ι) K) :
    resolutionMul p q =
      let _ := Classical.propDecidable (p ∈ weightPolySet ι K ∧ q ∈ weightPolySet ι K)
      if h : p ∈ weightPolySet ι K ∧ q ∈ weightPolySet ι K then
        weightPoly (Exists.choose (mem_weightPolySet.mp h.1) *
          Exists.choose (mem_weightPolySet.mp h.2))
      else 0 := by
  rfl

/-- Outside `weightPolySet ι K × weightPolySet ι K`, `resolutionMul` vanishes. -/
theorem resolutionMul_eq_zero_of_not_mem {p q : MvPolynomial (Option ι) K}
    (h : ¬ (p ∈ weightPolySet ι K ∧ q ∈ weightPolySet ι K)) :
    resolutionMul p q = 0 := by
  classical
  rw [resolutionMul_def]
  split_ifs
  rfl

end WeightPolySet

section ResolutionMul

variable {ι K : Type*} [CommRing K] [IsDomain K] [Fintype ι]

@[simp]
theorem resolutionMul_weightPoly (μ ν : AddMonoidAlgebra ℕ (ι → K)) :
    resolutionMul (weightPoly μ) (weightPoly ν) = weightPoly (μ * ν) := by
  classical
  have hp : weightPoly μ ∈ weightPolySet ι K := weightPoly_mem_weightPolySet μ
  have hq : weightPoly ν ∈ weightPolySet ι K := weightPoly_mem_weightPolySet ν
  rw [resolutionMul_def]
  split_ifs with h
  · rw [weightPoly_injective (Exists.choose_spec (mem_weightPolySet.mp h.1)),
      weightPoly_injective (Exists.choose_spec (mem_weightPolySet.mp h.2))]
  · exact False.elim (h ⟨hp, hq⟩)

/-- Explicit bilinear-factor expansion of the resolution product of two weight polynomials. -/
theorem resolutionMul_eq_prod_of_weightPoly (μ ν : AddMonoidAlgebra ℕ (ι → K)) :
    resolutionMul (weightPoly μ) (weightPoly ν) =
      ∏ a ∈ μ.coeff.support, ∏ b ∈ ν.coeff.support,
        monicLinearPoly (a + b) ^ (μ.coeff a * ν.coeff b) := by
  rw [resolutionMul_weightPoly, AddMonoidAlgebra.mul_def, Finsupp.sum, weightPoly_sum]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Finsupp.sum, weightPoly_sum]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [weightPoly_single]

/-- `weightPolySet ι K` is closed under `resolutionMul`. -/
theorem resolutionMul_mem_weightPolySet {p q : MvPolynomial (Option ι) K}
    (hp : p ∈ weightPolySet ι K) (hq : q ∈ weightPolySet ι K) :
    resolutionMul p q ∈ weightPolySet ι K := by
  obtain ⟨μ, rfl⟩ := hp
  obtain ⟨ν, rfl⟩ := hq
  rw [resolutionMul_weightPoly]
  exact weightPoly_mem_weightPolySet _

/-- `0` is not a weight polynomial over an integral domain. -/
theorem zero_notMem_weightPolySet : (0 : MvPolynomial (Option ι) K) ∉ weightPolySet ι K := by
  rintro ⟨μ, hμ⟩
  exact weightPoly_ne_zero μ hμ

@[simp]
theorem resolutionMul_zero (p : MvPolynomial (Option ι) K) : resolutionMul p 0 = 0 :=
  resolutionMul_eq_zero_of_not_mem fun h ↦ zero_notMem_weightPolySet h.2

@[simp]
theorem zero_resolutionMul (p : MvPolynomial (Option ι) K) : resolutionMul 0 p = 0 :=
  resolutionMul_eq_zero_of_not_mem fun h ↦ zero_notMem_weightPolySet h.1

/-- `resolutionMul` is associative on all of `MvPolynomial (Option ι) K`. -/
theorem resolutionMul_assoc (p q r : MvPolynomial (Option ι) K) :
    resolutionMul (resolutionMul p q) r = resolutionMul p (resolutionMul q r) := by
  by_cases hp : p ∈ weightPolySet ι K
  · by_cases hq : q ∈ weightPolySet ι K
    · by_cases hr : r ∈ weightPolySet ι K
      · obtain ⟨μ, rfl⟩ := hp
        obtain ⟨ν, rfl⟩ := hq
        obtain ⟨ξ, rfl⟩ := hr
        simp [mul_assoc]
      · simp [resolutionMul_eq_zero_of_not_mem (fun h ↦ hr h.2)]
    · simp [resolutionMul_eq_zero_of_not_mem (fun h ↦ hq h.2),
        resolutionMul_eq_zero_of_not_mem (fun h ↦ hq h.1)]
  · simp [resolutionMul_eq_zero_of_not_mem (fun h ↦ hp h.1)]

/-- `resolutionMul` is commutative on all of `MvPolynomial (Option ι) K`. -/
theorem resolutionMul_comm (p q : MvPolynomial (Option ι) K) :
    resolutionMul p q = resolutionMul q p := by
  by_cases hp : p ∈ weightPolySet ι K
  · by_cases hq : q ∈ weightPolySet ι K
    · obtain ⟨μ, rfl⟩ := hp
      obtain ⟨ν, rfl⟩ := hq
      simp [mul_comm]
    · rw [resolutionMul_eq_zero_of_not_mem (fun h ↦ hq h.2),
        resolutionMul_eq_zero_of_not_mem (fun h ↦ hq h.1)]
  · rw [resolutionMul_eq_zero_of_not_mem (fun h ↦ hp h.1),
      resolutionMul_eq_zero_of_not_mem (fun h ↦ hp h.2)]

/-- `X none` is a right identity for `resolutionMul` on `weightPolySet ι K`. -/
theorem resolutionMul_X_none {p : MvPolynomial (Option ι) K} (hp : p ∈ weightPolySet ι K) :
    resolutionMul p (X none) = p := by
  obtain ⟨μ, rfl⟩ := hp
  rw [← weightPoly_one, resolutionMul_weightPoly, mul_one]

/-- `X none` is a left identity for `resolutionMul` on `weightPolySet ι K`. -/
theorem X_none_resolutionMul {p : MvPolynomial (Option ι) K} (hp : p ∈ weightPolySet ι K) :
    resolutionMul (X none) p = p := by
  rw [resolutionMul_comm, resolutionMul_X_none hp]

/-- Right distributivity of `resolutionMul` over polynomial multiplication on
`weightPolySet ι K`. -/
theorem resolutionMul_mul_right {p q r : MvPolynomial (Option ι) K}
    (hp : p ∈ weightPolySet ι K) (hq : q ∈ weightPolySet ι K) (hr : r ∈ weightPolySet ι K) :
    resolutionMul p (q * r) = resolutionMul p q * resolutionMul p r := by
  obtain ⟨μ, rfl⟩ := hp
  obtain ⟨ν, rfl⟩ := hq
  obtain ⟨ξ, rfl⟩ := hr
  rw [← weightPoly_add, resolutionMul_weightPoly, mul_add, weightPoly_add,
    resolutionMul_weightPoly, resolutionMul_weightPoly]

/-- Left distributivity of `resolutionMul` over polynomial multiplication on
`weightPolySet ι K`. -/
theorem resolutionMul_mul_left {p q r : MvPolynomial (Option ι) K}
    (hp : p ∈ weightPolySet ι K) (hq : q ∈ weightPolySet ι K) (hr : r ∈ weightPolySet ι K) :
    resolutionMul (p * q) r = resolutionMul p r * resolutionMul q r := by
  rw [resolutionMul_comm (p * q) r, resolutionMul_mul_right hr hp hq,
    resolutionMul_comm r p, resolutionMul_comm r q]

/-- Polynomial `1` is a right absorbing element for `resolutionMul` on `weightPolySet ι K`. -/
theorem resolutionMul_one_right {p : MvPolynomial (Option ι) K} (hp : p ∈ weightPolySet ι K) :
    resolutionMul p 1 = 1 := by
  obtain ⟨μ, rfl⟩ := hp
  rw [← weightPoly_zero, resolutionMul_weightPoly, mul_zero, weightPoly_zero]

/-- Polynomial `1` is a left absorbing element for `resolutionMul` on `weightPolySet ι K`. -/
theorem resolutionMul_one_left {p : MvPolynomial (Option ι) K} (hp : p ∈ weightPolySet ι K) :
    resolutionMul 1 p = 1 := by
  rw [resolutionMul_comm, resolutionMul_one_right hp]

/-- Commutative monoid structure on `weightPolySet ι K` under `resolutionMul` with identity
`X none`. -/
noncomputable instance instCommMonoidWeightPolySet : CommMonoid (weightPolySet ι K) where
  one := ⟨X none, X_none_mem_weightPolySet⟩
  mul p q := ⟨resolutionMul p.val q.val, resolutionMul_mem_weightPolySet p.property q.property⟩
  mul_assoc _ _ _ := Subtype.ext (resolutionMul_assoc _ _ _)
  one_mul p := Subtype.ext (X_none_resolutionMul p.property)
  mul_one p := Subtype.ext (resolutionMul_X_none p.property)
  mul_comm _ _ := Subtype.ext (resolutionMul_comm _ _)

@[simp]
theorem coe_one_weightPolySet :
    ((1 : weightPolySet ι K) : MvPolynomial (Option ι) K) = X none := by
  rfl

@[simp]
theorem coe_mul_weightPolySet (p q : weightPolySet ι K) :
    ((p * q : weightPolySet ι K) : MvPolynomial (Option ι) K) = resolutionMul p.val q.val := by
  rfl

variable (ι K) in
/-- Multiplicative isomorphism between the convolution monoid `AddMonoidAlgebra ℕ (ι → K)` and
`weightPolySet ι K` equipped with `resolutionMul`. -/
noncomputable def weightPolyMulEquiv : AddMonoidAlgebra ℕ (ι → K) ≃* weightPolySet ι K where
  toFun μ := ⟨weightPoly μ, weightPoly_mem_weightPolySet μ⟩
  invFun p := Exists.choose (mem_weightPolySet.mp p.property)
  left_inv μ := weightPoly_injective
    (Exists.choose_spec (mem_weightPolySet.mp (weightPoly_mem_weightPolySet μ)))
  right_inv p := Subtype.ext (Exists.choose_spec (mem_weightPolySet.mp p.property))
  map_mul' μ ν := Subtype.ext (resolutionMul_weightPoly μ ν).symm

@[simp]
theorem coe_weightPolyMulEquiv_apply (μ : AddMonoidAlgebra ℕ (ι → K)) :
    ((weightPolyMulEquiv ι K μ : weightPolySet ι K) : MvPolynomial (Option ι) K) =
      weightPoly μ := by
  rfl

@[simp]
theorem weightPolyMulEquiv_symm_weightPoly (μ : AddMonoidAlgebra ℕ (ι → K))
    (h : weightPoly μ ∈ weightPolySet ι K) :
    (weightPolyMulEquiv ι K).symm ⟨weightPoly μ, h⟩ = μ :=
  weightPoly_injective (Exists.choose_spec (mem_weightPolySet.mp h))

@[simp]
theorem weightPoly_weightPolyMulEquiv_symm (p : weightPolySet ι K) :
    weightPoly ((weightPolyMulEquiv ι K).symm p) = p.val :=
  Exists.choose_spec (mem_weightPolySet.mp p.property)

end ResolutionMul

/-! ### 4. Irreducibility of the `sl₂` quadratic factor -/

section Sl2QuadPoly

variable {σ τ K : Type*}

section CommRing

variable [CommRing K]

/-- The quadratic `sl₂` characteristic factor
`X none ^ 2 - C a * (X (some 0) ^ 2 + X (some 1) * X (some 2))` in
`MvPolynomial (Option (Fin 3)) K`. -/
noncomputable def sl2QuadPoly (a : K) : MvPolynomial (Option (Fin 3)) K :=
  X none ^ 2 - C a * (X (some 0) ^ 2 + X (some 1) * X (some 2))

/-- Definitional unfolding of `MvPolynomial.sl2QuadPoly`. -/
theorem sl2QuadPoly_def (a : K) :
    sl2QuadPoly a = X none ^ 2 - C a * (X (some 0) ^ 2 + X (some 1) * X (some 2)) := by
  rfl

/-- `sl2QuadPoly a` is homogeneous of degree `2`. -/
theorem isHomogeneous_sl2QuadPoly (a : K) : (sl2QuadPoly a).IsHomogeneous 2 := by
  rw [sl2QuadPoly_def]
  have h1 : (X (none : Option (Fin 3)) ^ 2 : MvPolynomial (Option (Fin 3)) K).IsHomogeneous 2 :=
    isHomogeneous_X_pow none 2
  have h2 : (X (some 0) ^ 2 : MvPolynomial (Option (Fin 3)) K).IsHomogeneous 2 :=
    isHomogeneous_X_pow (some 0) 2
  have h3 : (X (some 1) * X (some 2) : MvPolynomial (Option (Fin 3)) K).IsHomogeneous 2 :=
    (isHomogeneous_X K (some 1)).mul (isHomogeneous_X K (some 2))
  exact h1.sub ((h2.add h3).C_mul a)

@[simp]
theorem eval_optionElim'_zero_sl2QuadPoly (z₀ a : K) :
    eval (Option.elim' z₀ 0) (sl2QuadPoly a) = z₀ ^ 2 := by
  simp [sl2QuadPoly_def]

/-- Over a nontrivial commutative ring, `sl2QuadPoly a` is nonzero. -/
theorem sl2QuadPoly_ne_zero [Nontrivial K] (a : K) : sl2QuadPoly a ≠ 0 := by
  intro h
  have hev := congrArg (eval (Option.elim' (1 : K) 0)) h
  simp at hev

@[simp]
theorem totalDegree_sl2QuadPoly [Nontrivial K] (a : K) : (sl2QuadPoly a).totalDegree = 2 :=
  (isHomogeneous_sl2QuadPoly a).totalDegree (sl2QuadPoly_ne_zero a)

/-- Under `optionEquivLeft`, `sl2QuadPoly a` becomes the monic quadratic univariate polynomial
`X ^ 2 - C (C a * (X 0 ^ 2 + X 1 * X 2))` over `MvPolynomial (Fin 3) K`. -/
theorem optionEquivLeft_sl2QuadPoly (a : K) :
    optionEquivLeft K (Fin 3) (sl2QuadPoly a) =
      Polynomial.X ^ 2 - Polynomial.C (C a * (X 0 ^ 2 + X 1 * X 2)) := by
  simp [sl2QuadPoly_def]

/-- When `a = 0`, `sl2QuadPoly 0 = X none ^ 2`, which splits linearly. -/
theorem splitsLinear_sl2QuadPoly_zero : SplitsLinear (sl2QuadPoly (0 : K)) := by
  rw [sl2QuadPoly_def, map_zero, zero_mul, sub_zero]
  exact (splitsLinear_X none).pow 2

end CommRing

section IsDomain

variable [CommRing K] [IsDomain K]

/-- Over any integral domain (in any characteristic), `sl2QuadPoly a` is irreducible whenever
`a ≠ 0`. -/
theorem irreducible_sl2QuadPoly {a : K} (ha : a ≠ 0) : Irreducible (sl2QuadPoly a) := by
  have hirr : Irreducible (optionEquivLeft K (Fin 3) (sl2QuadPoly a)) := by
    rw [optionEquivLeft_sl2QuadPoly]
    set q : MvPolynomial (Fin 3) K := C a * (X 0 ^ 2 + X 1 * X 2)
    have hmonic :
        (Polynomial.X ^ 2 - Polynomial.C q : Polynomial (MvPolynomial (Fin 3) K)).Monic :=
      Polynomial.monic_X_pow_sub (Polynomial.degree_C_le.trans_lt (by norm_num))
    have hdeg2 :
        (Polynomial.X ^ 2 - Polynomial.C q :
          Polynomial (MvPolynomial (Fin 3) K)).natDegree = 2 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
    refine ⟨?_, ?_⟩
    · intro hunit
      have hdeg0 :
          (Polynomial.X ^ 2 - Polynomial.C q :
            Polynomial (MvPolynomial (Fin 3) K)).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hunit
      omega
    · intro f g hfg
      have hf0 : f ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hfg
        exact hmonic.ne_zero hfg
      have hg0 : g ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hfg
        exact hmonic.ne_zero hfg
      have hlead : f.leadingCoeff * g.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hfg]
        exact hmonic.leadingCoeff
      have huf : IsUnit f.leadingCoeff := isUnit_of_dvd_one ⟨g.leadingCoeff, hlead.symm⟩
      have hug : IsUnit g.leadingCoeff :=
        isUnit_of_dvd_one ⟨f.leadingCoeff, (mul_comm f.leadingCoeff g.leadingCoeff ▸ hlead).symm⟩
      have hdeg_sum : f.natDegree + g.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg2]
      by_cases hf_deg : f.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero hf_deg]
        exact Polynomial.isUnit_C.mpr (by simpa [Polynomial.leadingCoeff, hf_deg] using huf)
      · by_cases hg_deg : g.natDegree = 0
        · right
          rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg]
          exact Polynomial.isUnit_C.mpr (by simpa [Polynomial.leadingCoeff, hg_deg] using hug)
        · have hf1 : f.natDegree = 1 := by omega
          have hg1 : g.natDegree = 1 := by omega
          obtain ⟨u₀, hu₀⟩ := huf
          let f₁ : Polynomial (MvPolynomial (Fin 3) K) :=
            Polynomial.C ((u₀⁻¹ : (MvPolynomial (Fin 3) K)ˣ) : MvPolynomial (Fin 3) K) * f
          let g₁ : Polynomial (MvPolynomial (Fin 3) K) :=
            Polynomial.C ((u₀ : (MvPolynomial (Fin 3) K)ˣ) : MvPolynomial (Fin 3) K) * g
          have hf₁_eq : f₁ = Polynomial.X + Polynomial.C (f₁.coeff 0) := by
            have hlead1 : f₁.leadingCoeff = 1 := by
              rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hu₀,
                ← Units.val_mul, inv_mul_cancel, Units.val_one]
            have hdeg1 : f₁.natDegree = 1 := by
              rw [Polynomial.natDegree_C_mul u₀⁻¹.ne_zero, hf1]
            have hf₁_ne : f₁ ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr u₀⁻¹.ne_zero) hf0
            have hlin := Polynomial.eq_X_add_C_of_degree_eq_one (by
              rw [Polynomial.degree_eq_natDegree hf₁_ne, hdeg1]; rfl)
            simpa [hlead1] using hlin
          have hg₁_eq : g₁ = Polynomial.X + Polynomial.C (g₁.coeff 0) := by
            have hlead1 : g₁.leadingCoeff = 1 := by
              rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hu₀, hlead]
            have hdeg1 : g₁.natDegree = 1 := by
              rw [Polynomial.natDegree_C_mul u₀.ne_zero, hg1]
            have hg₁_ne : g₁ ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr u₀.ne_zero) hg0
            have hlin := Polynomial.eq_X_add_C_of_degree_eq_one (by
              rw [Polynomial.degree_eq_natDegree hg₁_ne, hdeg1]; rfl)
            simpa [hlead1] using hlin
          have hprod₁ : f₁ * g₁ = Polynomial.X ^ 2 - Polynomial.C q := by
            calc f₁ * g₁ = (Polynomial.C ((u₀⁻¹ : (MvPolynomial (Fin 3) K)ˣ) :
                    MvPolynomial (Fin 3) K) *
                  Polynomial.C ((u₀ : (MvPolynomial (Fin 3) K)ˣ) : MvPolynomial (Fin 3) K)) *
                    (f * g) := by simp only [f₁, g₁]; exact mul_mul_mul_comm _ f _ g
              _ = Polynomial.X ^ 2 - Polynomial.C q := by
                rw [← Polynomial.C_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
                  Polynomial.C_1, one_mul, ← hfg]
          let u : MvPolynomial (Fin 3) K := f₁.coeff 0
          let v : MvPolynomial (Fin 3) K := g₁.coeff 0
          have huv_prod : (Polynomial.X + Polynomial.C u) * (Polynomial.X + Polynomial.C v) =
              Polynomial.X ^ 2 - Polynomial.C q := by
            simpa [u, v, ← hf₁_eq, ← hg₁_eq] using hprod₁
          have hcoeff1 : u + v = 0 := by
            have hc := congrArg (fun p : Polynomial (MvPolynomial (Fin 3) K) ↦ p.coeff 1)
              huv_prod
            simpa [add_mul, mul_add, pow_two, Polynomial.coeff_X, Polynomial.coeff_C] using hc
          have hv_eq : v = -u := eq_neg_of_add_eq_zero_right hcoeff1
          have hcoeff0 : u * (-u) = -q := by
            have hc := congrArg (fun p : Polynomial (MvPolynomial (Fin 3) K) ↦ p.coeff 0)
              huv_prod
            simpa [hv_eq, add_mul, mul_add, pow_two, Polynomial.coeff_X,
              Polynomial.coeff_C] using hc
          have hq_sq : q = u ^ 2 := neg_inj.mp (by simpa [pow_two, mul_neg] using hcoeff0.symm)
          let ev : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K := aeval ![0, 1, Polynomial.X]
          have hev_sq : Polynomial.C a * Polynomial.X = (ev u) ^ 2 := by
            rw [← show ev q = Polynomial.C a * Polynomial.X by simp [ev, q, Fin.isValue],
              hq_sq, map_pow]
          have hca_ne : Polynomial.C a * Polynomial.X ≠ 0 := fun h0 ↦ by
            have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0
            simp [ha] at hc1
          have hev_u_ne : ev u ≠ 0 := fun h0 ↦
            hca_ne (by simpa [h0] using hev_sq)
          have hdeg_lhs : (Polynomial.C a * Polynomial.X).natDegree = 1 := by
            rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X]
          have hdeg_rhs : ((ev u) ^ 2).natDegree = 2 * (ev u).natDegree := by
            rw [pow_two, Polynomial.natDegree_mul hev_u_ne hev_u_ne, two_mul]
          rw [hev_sq, hdeg_rhs] at hdeg_lhs
          omega
  exact (MulEquiv.irreducible_iff (optionEquivLeft K (Fin 3)).toMulEquiv).mp hirr

/-- Over an integral domain (in any characteristic), `sl2QuadPoly a` is prime whenever `a ≠ 0`. -/
theorem prime_sl2QuadPoly {a : K} (ha : a ≠ 0) : Prime (sl2QuadPoly a) := by
  let F := FractionRing K
  let φ : MvPolynomial (Option (Fin 3)) K →+* MvPolynomial (Option (Fin 3)) F :=
    MvPolynomial.map (algebraMap K F)
  let ψ : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) F := MvPolynomial.map (algebraMap K F)
  have hψ_inj : Function.Injective ψ :=
    MvPolynomial.map_injective _ (IsFractionRing.injective K F)
  have haF : algebraMap K F a ≠ 0 :=
    fun h0 ↦ ha (IsFractionRing.injective K F (by simpa using h0))
  have hprimeF : Prime (φ (sl2QuadPoly a)) := by
    simpa [φ, sl2QuadPoly_def] using (irreducible_sl2QuadPoly haF).prime
  have hcomm (f : MvPolynomial (Option (Fin 3)) K) :
      Polynomial.map ψ (optionEquivLeft K (Fin 3) f) = optionEquivLeft F (Fin 3) (φ f) := by
    change (Polynomial.mapRingHom ψ).comp (optionEquivLeft K (Fin 3)).toRingHom f =
      (optionEquivLeft F (Fin 3)).toRingHom.comp φ f
    congr 1
    exact MvPolynomial.ringHom_ext (fun _ ↦ by simp [ψ, φ]) (by rintro (_ | _) <;> simp [ψ, φ])
  have hmonic : (optionEquivLeft K (Fin 3) (sl2QuadPoly a)).Monic := by
    rw [optionEquivLeft_sl2QuadPoly]
    exact Polynomial.monic_X_pow_sub (Polynomial.degree_C_le.trans_lt (by norm_num))
  have hdvd_iff (f : MvPolynomial (Option (Fin 3)) K) :
      sl2QuadPoly a ∣ f ↔ φ (sl2QuadPoly a) ∣ φ f := by
    refine ⟨map_dvd φ, fun hf ↦ ?_⟩
    have hf' : Polynomial.map ψ (optionEquivLeft K (Fin 3) (sl2QuadPoly a)) ∣
        Polynomial.map ψ (optionEquivLeft K (Fin 3) f) := by
      rw [hcomm, hcomm]; exact map_dvd (optionEquivLeft F (Fin 3)).toRingHom hf
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd (hmonic.map ψ),
      ← Polynomial.map_modByMonic ψ hmonic] at hf'
    have hmod := Polynomial.map_injective ψ hψ_inj (hf'.trans (Polynomial.map_zero ψ).symm)
    rw [Polynomial.modByMonic_eq_zero_iff_dvd hmonic] at hmod
    simpa using map_dvd (optionEquivLeft K (Fin 3)).symm.toRingHom hmod
  refine ⟨sl2QuadPoly_ne_zero a, fun hu ↦ hprimeF.not_isUnit (hu.map φ), fun f g hfg ↦ ?_⟩
  rcases hprimeF.dvd_or_dvd (by simpa [φ, map_mul] using map_dvd φ hfg) with hf | hg
  · exact Or.inl ((hdvd_iff f).mpr hf)
  · exact Or.inr ((hdvd_iff g).mpr hg)

/-- Over an integral domain (in any characteristic), `sl2QuadPoly a` does not split linearly
whenever `a ≠ 0`. -/
theorem not_splitsLinear_sl2QuadPoly {a : K} (ha : a ≠ 0) : ¬ SplitsLinear (sl2QuadPoly a) :=
  fun hsplit ↦ hsplit.not_dvd_of_prime_of_two_le_totalDegree (prime_sl2QuadPoly ha)
    (by rw [totalDegree_sl2QuadPoly]) dvd_rfl

/-- Over an integral domain (in any characteristic), `sl2QuadPoly a` divides no linearly splitting
polynomial whenever `a ≠ 0`. -/
theorem not_sl2QuadPoly_dvd_of_splitsLinear {a : K} (ha : a ≠ 0)
    {f : MvPolynomial (Option (Fin 3)) K} (hf : SplitsLinear f) :
    ¬ (sl2QuadPoly a ∣ f) :=
  hf.not_dvd_of_prime_of_two_le_totalDegree (prime_sl2QuadPoly ha)
    (by rw [totalDegree_sl2QuadPoly])

/-- Over an integral domain (in any characteristic), `sl2QuadPoly a` divides no nonzero
degree-at-most-one specialization `aeval g f` of a linearly splitting polynomial `f` whenever
`a ≠ 0`. -/
theorem not_sl2QuadPoly_dvd_aeval_of_splitsLinear {a : K} (ha : a ≠ 0)
    {f : MvPolynomial σ K} (hf : SplitsLinear f) (g : σ → MvPolynomial (Option (Fin 3)) K)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (hne : aeval g f ≠ 0) :
    ¬ (sl2QuadPoly a ∣ aeval g f) :=
  hf.not_dvd_aeval_of_prime_of_two_le_totalDegree g hg hne (prime_sl2QuadPoly ha)
    (by rw [totalDegree_sl2QuadPoly])

end IsDomain

end Sl2QuadPoly

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `resolutionMul` computation over `ℚ` on two `Fin 1` weight polynomials:
`(t + 2 x) * (t + 3 x) = (t + 5 x)` in the resolution monoid. -/
theorem resolutionMul_fin_one_rat_witness :
    resolutionMul (weightPoly (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (2 : ℚ)) 1))
      (weightPoly (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (3 : ℚ)) 1)) =
        monicLinearPoly (fun _ : Fin 1 ↦ (5 : ℚ)) := by
  rw [resolutionMul_weightPoly, AddMonoidAlgebra.single_mul_single, one_mul]
  have h5 : (fun _ : Fin 1 ↦ (2 : ℚ)) + (fun _ : Fin 1 ↦ (3 : ℚ)) = fun _ ↦ (5 : ℚ) := by
    ext i
    norm_num
  rw [h5, weightPoly_single, pow_one]

/-- Over `ℚ`, `sl2QuadPoly 4` is irreducible and does not split linearly. -/
theorem irreducible_and_not_splitsLinear_sl2QuadPoly_rat_witness :
    Irreducible (sl2QuadPoly (4 : ℚ)) ∧ ¬ SplitsLinear (sl2QuadPoly (4 : ℚ)) :=
  ⟨irreducible_sl2QuadPoly (by norm_num), not_splitsLinear_sl2QuadPoly (by norm_num)⟩

/-- Over `ZMod 2`, `sl2QuadPoly (4 : ZMod 2) = X none ^ 2` splits linearly, witnessing the sharpness
of `a ≠ 0` in `irreducible_sl2QuadPoly` and `not_splitsLinear_sl2QuadPoly`. -/
theorem splitsLinear_sl2QuadPoly_four_zmod_two_witness :
    SplitsLinear (sl2QuadPoly (4 : ZMod 2)) := by
  have h4 : (4 : ZMod 2) = 0 := by decide
  rw [h4]
  exact splitsLinear_sl2QuadPoly_zero

end Witnesses

end MvPolynomial
